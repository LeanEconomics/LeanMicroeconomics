import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Continuous
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# There is no C¹ retraction of the closed ball onto its boundary sphere

Foundation for the Brouwer fixed-point theorem of SLP §17.3 (Theorem 17.3, p. 517), which the
book quotes without proof. Mathlib has no Brouwer theorem; this module proves the analytic core of
the argument of Milnor in the form given by C. A. Rogers, *A less strange version of Milnor's proof
of Brouwer's fixed-point theorem*, Amer. Math. Monthly 87 (1980).

`E` is a finite-dimensional real normed space and `B` its closed unit ball.

* `exists_polynomial_det_id_add_smul`: `s ↦ det (id + s • A)` is a polynomial of degree at most
  `dim E`.
* `integral_eq_of_polynomial_of_eq_on_Ioc`: if `φ x s` is a polynomial in `s` of bounded degree
  and `∫ φ x s dμ(x) = c` for all `s ∈ (0, δ]`, then `∫ φ x r dμ(x) = c` for every `r`
  (Lagrange interpolation).
* `no_C1_retraction` (Rogers' lemma): there is no map `g`, C¹ on an open neighbourhood of `B`,
  with `‖g x‖ = 1` on `B` and `g x = x` on the unit sphere.

Proof of `no_C1_retraction`. Put `f_t x = x + t (g x − x)` and `V(t) = ∫_{B°} det D f_t`.
For small `t > 0`, `f_t` is injective on the open ball `B°` (since `g − id` is Lipschitz there),
`det D f_t > 0`, and `f_t(B°) = B°`: the image lies in `B°`, is open (inverse function theorem),
and is relatively closed in `B°` because `f_t` fixes the sphere. By the change of variables formula
`V(t) = vol(B°)`. `V` is a polynomial, so `V(1) = vol(B°) > 0`; but `D f_1 = D g` is singular on
`B°` (otherwise `g` would map a neighbourhood onto a neighbourhood of a point of the sphere), so
`V(1) = 0`.
-/

namespace Kreps.GeneralEquilibrium.FixedPoint

open Polynomial MeasureTheory Metric Set Filter Topology Module

/-- For a continuous linear endomorphism `A` of a finite-dimensional real normed space `E`, the
function `s ↦ det (id + s • A)` is a polynomial of degree at most `dim E`. -/
theorem exists_polynomial_det_id_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    ∃ p : ℝ[X], p.natDegree ≤ finrank ℝ E ∧
      ∀ s : ℝ, p.eval s = (ContinuousLinearMap.id ℝ E + s • A).det := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C +
    (1 : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ).map C), ?_, fun s => ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · rw [← coe_evalRingHom, RingHom.map_det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [M, hij] <;> ring

/-- Lagrange interpolation under the integral. Let `φ x s` be, for every `x`, a polynomial in `s`
of degree at most `N`, integrable in `x` for every `s`. If `∫ φ x s dμ(x) = c` for all
`s ∈ (0, δ]`, then `∫ φ x r dμ(x) = c` for every `r`. -/
theorem integral_eq_of_polynomial_of_eq_on_Ioc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ → ℝ} {N : ℕ} (hpoly : ∀ x, ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ s, p.eval s = φ x s)
    (hint : ∀ s, Integrable (fun x => φ x s) μ) {δ c : ℝ} (hδ : 0 < δ)
    (hc : ∀ s ∈ Ioc 0 δ, ∫ x, φ x s ∂μ = c) (r : ℝ) : ∫ x, φ x r ∂μ = c := by
  let v : ℕ → ℝ := fun j => δ / (j + 1)
  let S : Finset ℕ := Finset.range (N + 1)
  have hinj : Set.InjOn v S := by
    intro i _ j _ h
    have hi : (0 : ℝ) < i + 1 := by positivity
    have hj : (0 : ℝ) < j + 1 := by positivity
    simp only [v] at h
    rw [div_eq_div_iff hi.ne' hj.ne'] at h
    have : (j : ℝ) + 1 = i + 1 := mul_left_cancel₀ hδ.ne' h
    exact_mod_cast (by linarith : (i : ℝ) = j)
  have hv : ∀ j, v j ∈ Ioc 0 δ := by
    intro j
    have hj : (1 : ℝ) ≤ j + 1 := by have := j.cast_nonneg (α := ℝ); linarith
    exact ⟨by positivity, div_le_self hδ.le hj⟩
  have key : ∀ x, φ x r = ∑ j ∈ S, φ x (v j) * (Lagrange.basis S v j).eval r := by
    intro x
    obtain ⟨p, hpN, hp⟩ := hpoly x
    have hdeg : p.degree < S.card := by
      refine (degree_le_natDegree).trans_lt ?_
      simp only [S, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hpN
    rw [← hp r]
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp [Lagrange.interpolate_apply, eval_finsetSum, hp]
  calc ∫ x, φ x r ∂μ = ∫ x, ∑ j ∈ S, φ x (v j) * (Lagrange.basis S v j).eval r ∂μ := by
        simp_rw [← key]
    _ = ∑ j ∈ S, (∫ x, φ x (v j) ∂μ) * (Lagrange.basis S v j).eval r := by
        rw [integral_finsetSum _ fun j _ => (hint (v j)).mul_const _]
        exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
    _ = c * (∑ j ∈ S, Lagrange.basis S v j).eval r := by
        simp [hc _ (hv _), eval_finsetSum, Finset.mul_sum]
    _ = c := by
        rw [Lagrange.sum_basis hinj ⟨0, by simp [S]⟩]
        simp

/-- A linear map `id + s • A` with `s ‖A‖ < 1` is injective, hence (in finite dimensions) has
nonzero determinant and full range. -/
theorem isUnit_id_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {s : ℝ} (hs : 0 ≤ s) (hA : s * ‖A‖ < 1) :
    IsUnit ((ContinuousLinearMap.id ℝ E + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hv' : v = -(s • A v) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa using hv
  have h1 : ‖v‖ ≤ s * ‖A‖ * ‖v‖ := by
    calc ‖v‖ = ‖-(s • A v)‖ := by rw [← hv']
      _ = s * ‖A v‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hs]
      _ ≤ s * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) hs
      _ = s * ‖A‖ * ‖v‖ := by ring
  have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.1 h2

/-- **Rogers' lemma** (no C¹ retraction of the ball onto the sphere). Let `E` be a
finite-dimensional real normed space. There is no map `g : E → E` that is C¹ on an open set
`U ⊇ closedBall 0 1`, takes values of norm `1` on the closed unit ball, and fixes every point of
the unit sphere. -/
theorem no_C1_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hsph : ∀ x ∈ closedBall (0 : E) 1, ‖g x‖ = 1) (hid : ∀ x : E, ‖x‖ = 1 → g x = x) :
    False := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set B := closedBall (0 : E) 1 with hB
  set Bo := ball (0 : E) 1 with hBo
  have hBoB : Bo ⊆ B := ball_subset_closedBall
  set g' := fderiv ℝ g
  have hstrict : ∀ x ∈ U, HasStrictFDerivAt g (g' x) x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt one_ne_zero
  have hg'c : ContinuousOn g' U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  set A : E → E →L[ℝ] E := fun x => g' x - ContinuousLinearMap.id ℝ E with hAdef
  have hAc : ContinuousOn A U := hg'c.sub continuousOn_const
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn (hAc.mono hBU)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self zero_le_one))
  -- `g − id` is `L`-Lipschitz on the open ball
  have hlip : ∀ x ∈ Bo, ∀ y ∈ Bo, ‖(g y - y) - (g x - x)‖ ≤ L * ‖y - x‖ := by
    intro x hx y hy
    refine (convex_ball (0 : E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => g z - z) (f' := A) (fun z hz => ?_) (fun z hz => hL z (hBoB hz)) hx hy
    exact ((hstrict z (hBU (hBoB hz))).hasFDerivAt.sub (hasFDerivAt_id z)).hasFDerivWithinAt
  have hgc : ContinuousOn g B := hg.continuousOn.mono hBU
  set δ : ℝ := 1 / (L + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the volume integral of the Jacobian of `x ↦ x + t (g x − x)`
  have hc : ∀ t ∈ Ioc 0 δ, ∫ x in Bo, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ
      = μ.real Bo := by
    rintro t ⟨ht0, htδ⟩
    have htL : t * L < 1 := by
      calc t * L ≤ δ * L := mul_le_mul_of_nonneg_right htδ hL0
        _ < 1 := by rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
    have ht1 : t < 1 := by
      calc t ≤ δ := htδ
        _ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
    set F : E → E := fun x => x + t • (g x - x) with hFdef
    have hF' : ∀ x ∈ U, HasStrictFDerivAt F (ContinuousLinearMap.id ℝ E + t • A x) x :=
      fun x hx => (hasStrictFDerivAt_id x).add
        (((hstrict x hx).sub (hasStrictFDerivAt_id x)).const_smul t)
    have hunit : ∀ x ∈ B, ∀ s ∈ Icc 0 t,
        IsUnit ((ContinuousLinearMap.id ℝ E + s • A x : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      rintro x hx s ⟨hs0, hst⟩
      refine isUnit_id_add_smul hs0 ?_
      calc s * ‖A x‖ ≤ t * L := mul_le_mul hst (hL x hx) (norm_nonneg _) ht0.le
        _ < 1 := htL
    have hdetpos : ∀ x ∈ B, 0 < (ContinuousLinearMap.id ℝ E + t • A x).det := by
      intro x hx
      by_contra hneg
      rw [not_lt] at hneg
      set φ : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ E + s • A x).det
      have hφc : ContinuousOn φ (Icc 0 t) :=
        (ContinuousLinearMap.continuous_det.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      have hφ0 : φ 0 = 1 := by
        simp only [φ, zero_smul, add_zero, ContinuousLinearMap.det, ContinuousLinearMap.coe_id]
        exact LinearMap.det_id
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht0.le hφc
        ⟨hneg, by rw [hφ0]; exact zero_le_one⟩
      exact ((LinearMap.isUnit_iff_isUnit_det _).1 (hunit x hx s hs)).ne_zero hs0
    have hFB : ∀ x ∈ Bo, F x ∈ Bo := by
      intro x hx
      rw [hBo, mem_ball_zero_iff] at hx ⊢
      have hFx : F x = (1 - t) • x + t • g x := by
        simp only [hFdef, smul_sub, sub_smul, one_smul]
        abel
      rw [hFx]
      calc ‖(1 - t) • x + t • g x‖ ≤ ‖(1 - t) • x‖ + ‖t • g x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖g x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht0.le]
        _ < 1 := by
          rw [hsph x (hBoB (mem_ball_zero_iff.2 hx))]
          nlinarith
    have hFS : ∀ x ∈ B, x ∉ Bo → F x = x := by
      intro x hx hxo
      have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
        (not_lt.1 fun h => hxo (mem_ball_zero_iff.2 h))
      simp [hFdef, hid x hx1]
    have hFcont : ContinuousOn F B := continuousOn_id.add (continuousOn_const.smul (hgc.sub
      continuousOn_id))
    have hopen : IsOpen (F '' Bo) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hsurj : (ContinuousLinearMap.id ℝ E + t • A x).range = ⊤ :=
        (LinearMap.isUnit_iff_range_eq_top _).1 (hunit x (hBoB hx) t ⟨ht0.le, le_rfl⟩)
      rw [← (hF' x (hBU (hBoB hx))).map_nhds_eq_of_surj hsurj]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    have hcpt : IsCompact (F '' B) := (isCompact_closedBall (0 : E) 1).image_of_continuousOn hFcont
    have himage : F '' Bo = Bo := by
      refine Subset.antisymm (image_subset_iff.2 hFB) ?_
      refine (convex_ball (0 : E) 1).isPreconnected.subset_left_of_subset_union hopen
        hcpt.isClosed.isOpen_compl
        (Set.disjoint_compl_right_iff_subset.2 (image_mono hBoB)) ?_ ?_
      · intro y hy
        by_cases h : y ∈ F '' B
        · left
          obtain ⟨x, hxB, rfl⟩ := h
          by_cases hxo : x ∈ Bo
          · exact ⟨x, hxo, rfl⟩
          · rw [hFS x hxB hxo] at hy
            exact absurd hy hxo
        · exact Or.inr h
      · exact ⟨F 0, hFB 0 (mem_ball_self one_pos), 0, mem_ball_self one_pos, rfl⟩
    have hinjF : InjOn F Bo := by
      intro x hx y hy hxy
      have h1 := hlip y hy x hx
      have h2 : x - y = t • ((g y - y) - (g x - x)) := by
        simp only [hFdef] at hxy
        rw [smul_sub]
        linear_combination (norm := module) hxy
      have h3 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
        calc ‖x - y‖ = t * ‖(g y - y) - (g x - x)‖ := by
              rw [h2, norm_smul, Real.norm_of_nonneg ht0.le]
          _ ≤ t * (L * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact h1) ht0.le
          _ = t * L * ‖x - y‖ := by ring
      have h4 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball
      (fun x hx => (hF' x (hBU (hBoB hx))).hasFDerivAt.hasFDerivWithinAt) hinjF
      (fun _ => (1 : ℝ))
    rw [himage] at hcov
    simp only [smul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    exact (abs_of_pos (hdetpos x (hBoB hx))).symm
  have hint : ∀ s : ℝ,
      Integrable (fun x => (ContinuousLinearMap.id ℝ E + s • A x).det) (μ.restrict Bo) := by
    intro s
    refine IntegrableOn.mono_set ?_ hBoB
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add ((hAc.mono hBU).const_smul s))).integrableOn_compact
      (isCompact_closedBall 0 1)
  have h1 := integral_eq_of_polynomial_of_eq_on_Ioc (μ := μ.restrict Bo)
    (fun x => exists_polynomial_det_id_add_smul (A x)) hint hδ0 hc 1
  have hzero : ∀ x ∈ Bo, (ContinuousLinearMap.id ℝ E + (1 : ℝ) • A x).det = 0 := by
    intro x hx
    have hxU : x ∈ U := hBU (hBoB hx)
    have hA1 : ContinuousLinearMap.id ℝ E + (1 : ℝ) • A x = g' x := by
      simp [hAdef]
    rw [hA1]
    by_contra hdet
    have hsurj : (g' x).range = ⊤ :=
      (LinearMap.isUnit_iff_range_eq_top _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet))
    have hmap := (hstrict x hxU).map_nhds_eq_of_surj hsurj
    have hmem : sphere (0 : E) 1 ∈ 𝓝 (g x) := by
      rw [← hmap, mem_map]
      refine mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => ?_
      simp [hsph y (hBoB hy)]
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hmem
    have hgx : ‖g x‖ = 1 := hsph x (hBoB hx)
    have hy : g x + (r / 2) • g x ∈ ball (g x) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hgx, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hy1 := hrs hy
    rw [mem_sphere_zero_iff_norm] at hy1
    have : ‖g x + (r / 2) • g x‖ = 1 + r / 2 := by
      rw [← one_smul ℝ (g x), smul_smul, mul_one, ← add_smul, norm_smul, hgx, mul_one,
        Real.norm_of_nonneg (by positivity)]
    linarith
  rw [setIntegral_congr_fun measurableSet_ball hzero, integral_zero] at h1
  have hpos : 0 < μ.real Bo :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

end Kreps.GeneralEquilibrium.FixedPoint

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Brouwer fixed-point theorem for the closed unit ball

SLP §17.3 (Theorem 17.3, p. 517) quotes the Brouwer fixed-point theorem without proof. This
module proves it for the closed unit ball of a finite-dimensional real inner product space, on top
of Rogers' lemma `no_C1_retraction` (no C¹ retraction of the ball onto the sphere).

* `C1Restrictions K`: the subalgebra of `C(K, ℝ)` of restrictions of C¹ functions `E → ℝ`.
* `exists_C1_approx_real` (Stone–Weierstrass): a real function continuous on a compact `K` is a
  uniform limit on `K` of C¹ functions.
* `exists_C1_approx`: the same for maps `K → E` with `E` finite-dimensional (approximate each
  coordinate in a basis).
* `brouwer_closedBall`: a map continuous on the closed unit ball of a finite-dimensional real inner
  product space and mapping it into itself has a fixed point.
* `brouwer_ball`: the special case `E = ℝⁿ = EuclideanSpace ℝ (Fin n)`.

Proof of `brouwer_closedBall`. If `f` had no fixed point on the ball `B`, then
`ε = min_B ‖f x − x‖ > 0`. A C¹ approximation `q₀` of `f` to within `η = ε/4`, rescaled to
`q = q₀/(1 + η)`, maps `B` into `B` and has no fixed point on `B`. With `u = x − q x`, the point
`g x = x + λ(x) u` where `λ(x) = (−⟨x, u⟩ + √D(x))/‖u‖²` and
`D(x) = ⟨x, u⟩² − ‖u‖²(‖x‖² − 1)` solves `‖g x‖ = 1`. On `B`, `‖u‖ > 0` and `D > 0` (in the
interior because `‖x‖ < 1`; on the sphere because `2⟨x, u⟩ = 1 − ‖q x‖² + ‖u‖² > 0`), so `g` is
C¹ on the open set `{‖u‖² > 0, D > 0} ⊇ B`; on the sphere `λ = 0` and `g x = x`. This contradicts
`no_C1_retraction`.
-/

namespace Kreps.GeneralEquilibrium.FixedPoint

open Metric Set Filter Topology Module
open scoped RealInnerProductSpace

/-- The subalgebra of `C(K, ℝ)` consisting of the restrictions to `K` of C¹ functions `E → ℝ`. -/
def C1Restrictions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    Subalgebra ℝ C(K, ℝ) where
  carrier := {φ | ∃ F : E → ℝ, ContDiff ℝ 1 F ∧ ∀ x : K, φ x = F x}
  mul_mem' := by
    rintro φ ψ ⟨F, hF, hφ⟩ ⟨G, hG, hψ⟩
    exact ⟨fun x => F x * G x, hF.mul hG, fun x => by simp [hφ, hψ]⟩
  add_mem' := by
    rintro φ ψ ⟨F, hF, hφ⟩ ⟨G, hG, hψ⟩
    exact ⟨fun x => F x + G x, hF.add hG, fun x => by simp [hφ, hψ]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun x => by simp⟩

/-- **Stone–Weierstrass approximation by C¹ functions.** A real function continuous on a compact
subset `K` of a real normed space is uniformly approximable on `K` by C¹ functions. -/
theorem exists_C1_approx_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) {f : E → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ K, |F x - f x| < ε := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let φ : C(K, ℝ) := ⟨K.domRestrict f, hf.domRestrict⟩
  have hsep : (C1Restrictions K).SeparatesPoints := by
    intro x y hxy
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ)
      (Subtype.coe_injective.ne hxy)
    exact ⟨_, ⟨⟨fun z => ℓ z, ℓ.continuous.comp continuous_subtype_val⟩,
      ⟨ℓ, ℓ.contDiff, fun z => rfl⟩, rfl⟩, hℓ⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  have hmem : φ ∈ closure (C1Restrictions K : Set C(K, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, hdense]
    trivial
  obtain ⟨ψ, ⟨F, hF, hψ⟩, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  refine ⟨F, hF, fun x hx => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := φ) (g := ψ) ⟨x, hx⟩).trans_lt hdist
  rw [hψ] at h
  have h' : dist (f x) (F x) < ε := h
  rw [Real.dist_eq, abs_sub_comm] at h'
  exact h'

/-- **C¹ approximation of maps into a finite-dimensional space.** A map `f : E → E`, continuous on
a compact `K ⊆ E` with `E` finite-dimensional, is uniformly approximable on `K` by C¹ maps. -/
theorem exists_C1_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) : ∃ F : E → E, ContDiff ℝ 1 F ∧ ∀ x ∈ K, ‖F x - f x‖ < ε := by
  let b := Module.finBasis ℝ E
  set Cb := ∑ i, ‖b i‖ with hCb
  have hCb0 : 0 ≤ Cb := Finset.sum_nonneg fun i _ => norm_nonneg _
  set η := ε / (Cb + 1) with hη
  have hη0 : 0 < η := by positivity
  have hcoord : ∀ i, ContinuousOn (fun x => b.repr (f x) i) K := fun i =>
    (b.coord i).continuous_of_finiteDimensional.comp_continuousOn hf
  choose F hF happrox using fun i => exists_C1_approx_real hK (hcoord i) hη0
  refine ⟨fun x => ∑ i, F i x • b i, ContDiff.sum fun i _ => (hF i).smul contDiff_const, ?_⟩
  intro x hx
  calc ‖∑ i, F i x • b i - f x‖ = ‖∑ i, (F i x - b.repr (f x) i) • b i‖ := by
        conv_lhs => rw [← b.sum_repr (f x)]
        rw [← Finset.sum_sub_distrib]
        simp only [sub_smul]
    _ ≤ ∑ i, |F i x - b.repr (f x) i| * ‖b i‖ :=
        norm_sum_le_of_le _ fun i _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, η * ‖b i‖ :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (happrox i x hx).le (norm_nonneg _)
    _ = η * Cb := by rw [hCb, Finset.mul_sum]
    _ < ε := by
        rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- **Brouwer fixed-point theorem for the closed unit ball** of a finite-dimensional real inner
product space: a map continuous on the closed unit ball and mapping it into itself has a fixed
point there. -/
theorem brouwer_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : ContinuousOn f (closedBall 0 1))
    (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hcon
  have hne : ∀ x ∈ closedBall (0 : E) 1, f x ≠ x := fun x hx h => hcon ⟨x, hx, h⟩
  set B := closedBall (0 : E) 1 with hB
  have hBc : IsCompact B := isCompact_closedBall 0 1
  obtain ⟨x0, hx0B, hx0min⟩ := hBc.exists_isMinOn (nonempty_closedBall.2 zero_le_one)
    ((hf.sub continuousOn_id).norm)
  set ε := ‖f x0 - x0‖ with hεdef
  have hε : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 (hne x0 hx0B))
  have hεle : ∀ x ∈ B, ε ≤ ‖f x - x‖ := fun x hx => hx0min hx
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨q0, hq0, hq0approx⟩ := exists_C1_approx hBc hf hη0
  set q : E → E := fun x => (1 + η)⁻¹ • q0 x with hqdef
  have hqC : ContDiff ℝ 1 q := contDiff_const.smul hq0
  have hfB : ∀ x ∈ B, ‖f x‖ ≤ 1 := fun x hx => mem_closedBall_zero_iff.1 (hmaps hx)
  have hq0B : ∀ x ∈ B, ‖q0 x‖ ≤ 1 + η := by
    intro x hx
    calc ‖q0 x‖ = ‖(q0 x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖q0 x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ η + 1 := add_le_add (hq0approx x hx).le (hfB x hx)
      _ = 1 + η := add_comm _ _
  have hqB : ∀ x ∈ B, ‖q x‖ ≤ 1 := by
    intro x hx
    rw [hqdef, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
      mul_one]
    exact hq0B x hx
  have hqne : ∀ x ∈ B, q x ≠ x := by
    intro x hx hqx
    have h1 : q x - q0 x = (-(η / (1 + η))) • q0 x := by
      have h1η : (1 : ℝ) + η ≠ 0 := by positivity
      have hcoef : (-(η / (1 + η))) = (1 + η)⁻¹ - 1 := by field_simp; ring
      simp only [hqdef]
      rw [hcoef, sub_smul, one_smul]
    have h2 : ‖q x - q0 x‖ ≤ η := by
      rw [h1, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      calc η / (1 + η) * ‖q0 x‖ ≤ η / (1 + η) * (1 + η) :=
            mul_le_mul_of_nonneg_left (hq0B x hx) (by positivity)
        _ = η := by field_simp
    have h3 : ‖f x - x‖ < ε := by
      calc ‖f x - x‖ = ‖-((q x - q0 x) + (q0 x - f x))‖ := by
            rw [hqx]
            congr 1
            abel
        _ ≤ ‖q x - q0 x‖ + ‖q0 x - f x‖ := by rw [norm_neg]; exact norm_add_le _ _
        _ < η + η := add_lt_add_of_le_of_lt h2 (hq0approx x hx)
        _ < ε := by linarith
    exact absurd (hεle x hx) (not_le.2 h3)
  -- the retraction
  set u : E → E := fun x => x - q x with hudef
  set a : E → ℝ := fun x => ⟪u x, u x⟫ with hadef
  set bb : E → ℝ := fun x => ⟪x, u x⟫ with hbbdef
  set c : E → ℝ := fun x => ⟪x, x⟫ - 1 with hcdef
  set D : E → ℝ := fun x => bb x ^ 2 - a x * c x with hDdef
  set lam : E → ℝ := fun x => (-bb x + Real.sqrt (D x)) / a x with hlamdef
  set g : E → E := fun x => x + lam x • u x with hgdef
  set U : Set E := {x | 0 < a x} ∩ {x | 0 < D x} with hUdef
  have huC : ContDiff ℝ 1 u := contDiff_id.sub hqC
  have haC : ContDiff ℝ 1 a := huC.inner ℝ huC
  have hbbC : ContDiff ℝ 1 bb := contDiff_id.inner ℝ huC
  have hcC : ContDiff ℝ 1 c := (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  have hDC : ContDiff ℝ 1 D := (hbbC.pow 2).sub (haC.mul hcC)
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const haC.continuous).inter (isOpen_lt continuous_const hDC.continuous)
  -- the identity `2 ⟨x, u⟩ = ‖x‖² − ‖q x‖² + ‖u‖²`
  have hrel : ∀ x, 2 * bb x = ‖x‖ ^ 2 - ‖q x‖ ^ 2 + a x := by
    intro x
    simp only [hbbdef, hadef, hudef, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm x (q x)]
    ring
  have haB : ∀ x ∈ B, 0 < a x := by
    intro x hx
    simp only [hadef, real_inner_self_eq_norm_sq]
    have : u x ≠ 0 := sub_ne_zero.2 (hqne x hx).symm
    positivity
  have hBU : B ⊆ U := by
    intro x hx
    refine ⟨haB x hx, ?_⟩
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have hq1 := hqB x hx
    have ha := haB x hx
    have hr := hrel x
    have hcx : c x = ‖x‖ ^ 2 - 1 := by simp [hcdef]
    change 0 < bb x ^ 2 - a x * c x
    rw [hcx]
    rcases hx1.lt_or_eq with hlt | heq
    · have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg (bb x)]
    · rw [heq] at hr ⊢
      have : 0 < bb x := by nlinarith [norm_nonneg (q x)]
      nlinarith
  have hgC : ContDiffOn ℝ 1 g U := by
    intro x hx
    have hsq : ContDiffAt ℝ 1 (fun y => Real.sqrt (D y)) x := hDC.contDiffAt.sqrt hx.2.ne'
    have hlam : ContDiffAt ℝ 1 lam x :=
      (hbbC.contDiffAt.neg.add hsq).div haC.contDiffAt hx.1.ne'
    exact (contDiffAt_id.add (hlam.smul huC.contDiffAt)).contDiffWithinAt
  have hsph : ∀ x ∈ B, ‖g x‖ = 1 := by
    intro x hx
    have ha := haB x hx
    have hD := (hBU hx).2
    set s := Real.sqrt (D x) with hs
    have hs2 : s ^ 2 = bb x ^ 2 - a x * c x := Real.sq_sqrt hD.le
    have h1 : lam x * a x = s - bb x := by
      simp only [hlamdef]
      field_simp
      ring
    have hinner : ⟪g x, g x⟫ = ⟪x, x⟫ + 2 * lam x * bb x + lam x ^ 2 * a x := by
      simp only [hgdef, hbbdef, hadef, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, real_inner_comm x (u x)]
      simp only [RCLike.conj_to_real]
      ring
    have hkey : a x * (2 * lam x * bb x + lam x ^ 2 * a x + c x) = 0 := by
      linear_combination (lam x * a x + s + bb x) * h1 + hs2
    have hkey' : 2 * lam x * bb x + lam x ^ 2 * a x + c x = 0 :=
      (mul_eq_zero.1 hkey).resolve_left ha.ne'
    have hgg : ⟪g x, g x⟫ = 1 := by
      rw [hinner]
      simp only [hcdef] at hkey'
      linarith
    rw [real_inner_self_eq_norm_sq] at hgg
    have := norm_nonneg (g x)
    nlinarith
  have hid : ∀ x : E, ‖x‖ = 1 → g x = x := by
    intro x hx1
    have hx : x ∈ B := mem_closedBall_zero_iff.2 hx1.le
    have hc0 : c x = 0 := by simp [hcdef, hx1]
    have hbb0 : 0 ≤ bb x := by
      have hr := hrel x
      have hq1 := hqB x hx
      rw [hx1] at hr
      nlinarith [norm_nonneg (q x), haB x hx]
    have hlam0 : lam x = 0 := by
      simp only [hlamdef, hDdef, hc0, mul_zero, sub_zero, Real.sqrt_sq hbb0, neg_add_cancel,
        zero_div]
    simp [hgdef, hlam0]
  exact no_C1_retraction hUo hBU hgC hsph hid

/-- **Brouwer fixed-point theorem for the closed unit ball of `ℝⁿ`.** Every map
`f : ℝⁿ → ℝⁿ` continuous on the closed unit ball and mapping it into itself has a fixed point in
the ball. -/
theorem brouwer_ball (n : ℕ) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f (closedBall 0 1)) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x = x :=
  brouwer_closedBall hf hmaps

end Kreps.GeneralEquilibrium.FixedPoint

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Brouwer fixed-point theorem

SLP §17.3, Theorem 17.3 (p. 517), quoted in the book without proof: a continuous self-map of a
nonempty, closed, bounded, convex subset of a finite-dimensional normed space has a fixed point.
The ball case is `brouwer_closedBall`; this module reduces the general case to it.

* `exists_lipschitz_retraction`: a nonempty complete convex subset `K` of a real inner product
  space is a 1-Lipschitz retract of the whole space (nearest-point projection).
* `brouwer_inner`: Brouwer for compact convex `K` in a finite-dimensional real inner product space
  (extend `f` by `f ∘ P_K` and rescale `K` into the unit ball).
* `brouwer`: Brouwer for a nonempty compact convex `K` in any finite-dimensional
  real normed space (transport to Euclidean space along `toEuclidean`).
* `brouwer_subtype`: the same for a continuous self-map `f : K → K` of the subtype.
* `theorem_17_3` (**Theorem 17.3**, p. 517): the book's form, for `F` nonempty, closed, bounded
  and convex (compact by Heine–Borel in finite dimensions) and `T : F → F` continuous.
-/

namespace Kreps.GeneralEquilibrium.FixedPoint

open Metric Set Filter Topology Module
open scoped RealInnerProductSpace

/-- **Nearest-point retraction.** A nonempty complete convex subset `K` of a real inner product
space is a retract of the whole space by a 1-Lipschitz (in particular continuous) map. -/
theorem exists_lipschitz_retraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) (hcpl : IsComplete K) (hconv : Convex ℝ K) :
    ∃ P : E → E, LipschitzWith 1 P ∧ (∀ x, P x ∈ K) ∧ ∀ x ∈ K, P x = x := by
  choose P hPK hPmin using exists_norm_eq_iInf_of_complete_convex hne hcpl hconv
  have hvar : ∀ x, ∀ w ∈ K, ⟪x - P x, w - P x⟫ ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hPK x)).1 (hPmin x)
  refine ⟨P, LipschitzWith.of_dist_le_mul fun x y => ?_, hPK, fun x hx => ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := hvar x (P y) (hPK y)
    have h2 := hvar y (P x) (hPK x)
    have h3 : ‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have e1 : ⟪x - P x, P y - P x⟫ = ⟪x - y, P y - P x⟫ + ⟪y - P y, P y - P x⟫ +
          ⟪P y - P x, P y - P x⟫ := by
        rw [← inner_add_left, ← inner_add_left]
        congr 1
        abel
      have e2 : ⟪y - P y, P x - P y⟫ = -⟪y - P y, P y - P x⟫ := by
        rw [← inner_neg_right, neg_sub]
      have e3 : ⟪x - y, P x - P y⟫ = -⟪x - y, P y - P x⟫ := by
        rw [← inner_neg_right, neg_sub]
      have e4 : ⟪P x - P y, P x - P y⟫ = ⟪P y - P x, P y - P x⟫ := by
        rw [← inner_neg_neg, neg_sub]
      linarith
    have h4 : ⟪x - y, P x - P y⟫ ≤ ‖x - y‖ * ‖P x - P y‖ := real_inner_le_norm _ _
    nlinarith [norm_nonneg (P x - P y), norm_nonneg (x - y)]
  · have h := hvar x x hx
    rw [real_inner_self_eq_norm_sq] at h
    have : ‖x - P x‖ = 0 := by nlinarith [norm_nonneg (x - P x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- **Brouwer fixed-point theorem in a finite-dimensional real inner product space.** A map
continuous on a nonempty compact convex set `K` and mapping `K` into itself has a fixed point
in `K`. -/
theorem brouwer_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨P, hPlip, hPK, hPid⟩ := exists_lipschitz_retraction hne hK.isComplete hconv
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R := max R0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0' : 0 < R := by linarith
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx =>
    (mem_closedBall_zero_iff.1 (hR0 hx)).trans (le_max_left _ _)
  set h : E → E := fun y => R⁻¹ • f (P (R • y)) with hhdef
  have hcont : ContinuousOn h (closedBall 0 1) := by
    refine continuousOn_const.smul (hf.comp ?_ fun y _ => hPK _)
    exact (hPlip.continuous.comp (continuous_const.smul continuous_id)).continuousOn
  have hmapsB : MapsTo h (closedBall 0 1) (closedBall 0 1) := by
    intro y _
    rw [mem_closedBall_zero_iff, hhdef, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hR0', mul_one]
    exact hKR _ (hmaps (hPK _))
  obtain ⟨y, -, hy⟩ := brouwer_closedBall hcont hmapsB
  have hfx : f (P (R • y)) = R • y := by
    have h1 := congrArg (fun z => R • z) hy
    simp only [hhdef, smul_smul, mul_inv_cancel₀ hR0'.ne', one_smul] at h1
    exact h1
  have hxK : R • y ∈ K := hfx ▸ hmaps (hPK _)
  refine ⟨R • y, hxK, ?_⟩
  calc f (R • y) = f (P (R • y)) := by rw [hPid _ hxK]
    _ = R • y := hfx

/-- **Brouwer fixed-point theorem.** Let `K` be a nonempty compact convex
subset of a finite-dimensional real normed space `E`, and `f` a map continuous on `K` with
`f(K) ⊆ K`. Then `f` has a fixed point in `K`. -/
theorem brouwer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {f : E → E}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  set e := (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) with he
  set K' := e '' K with hK'
  set f' := fun y => e (f (e.symm y)) with hf'
  have hmapsK' : MapsTo e.symm K' K := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hK'c : IsCompact K' := hK.image e.continuous
  have hK'conv : Convex ℝ K' := by
    simpa [hK'] using hconv.linear_image e.toLinearEquiv.toLinearMap
  have hf'c : ContinuousOn f' K' :=
    e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn hmapsK')
  have hf'm : MapsTo f' K' K' := fun y hy => ⟨_, hmaps (hmapsK' hy), rfl⟩
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := brouwer_inner hK'c hK'conv (hne.image e) hf'c hf'm
  refine ⟨x, hx, e.injective ?_⟩
  simpa [hf'] using hy

/-- **Brouwer fixed-point theorem, subtype form.** A continuous self-map of a nonempty compact
convex subset `K` of a finite-dimensional real normed space has a fixed point. -/
theorem brouwer_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {f : K → K} (hf : Continuous f) : ∃ x : K, f x = x := by
  classical
  set F : E → E := fun x => if h : x ∈ K then (f ⟨x, h⟩ : E) else x with hFdef
  have hFK : ∀ x : K, F x = f x := fun x => by simp [hFdef, x.2]
  have hFc : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict F = fun x : K => (f x : E) := funext hFK
    rw [this]
    exact continuous_subtype_val.comp hf
  have hFm : MapsTo F K K := fun x hx => by
    rw [hFK ⟨x, hx⟩]
    exact (f _).2
  obtain ⟨x, hx, hFx⟩ := brouwer hK hconv hne hFc hFm
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  rw [← hFK ⟨x, hx⟩]
  exact hFx

/-- **Theorem 17.3 (Brouwer fixed-point theorem)**, p. 517. Let `F` be a nonempty, closed,
bounded, convex subset of a finite-dimensional real normed space. Every continuous `T : F → F`
has a fixed point. -/
theorem theorem_17_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Set E} (hne : F.Nonempty) (hcl : IsClosed F)
    (hbdd : Bornology.IsBounded F) (hconv : Convex ℝ F) {T : F → F} (hT : Continuous T) :
    ∃ f : F, T f = f :=
  brouwer_subtype (Metric.isCompact_of_isClosed_isBounded hcl hbdd) hconv hne hT

end Kreps.GeneralEquilibrium.FixedPoint

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Schauder fixed-point theorem

SLP §17.4 (Theorem 17.4, p. 520) quotes a version of Schauder's theorem for spaces of bounded
continuous functions without proof. This module proves the general theorem for real normed
spaces, from the Brouwer theorem `brouwer`; the book's form is `theorem_17_4` in
`FixedPointArguments.SchauderBoundedContinuous`.

* `exists_approx_fixed_point`: a continuous self-map `f` of a compact convex set `K` has
  `ε`-approximate fixed points for every `ε > 0`. Take a finite `ε`-net `{y_i} ⊆ K`, the Schauder
  projection `P x = Σ μ_i(x) y_i / Σ μ_i(x)` with `μ_i(x) = max(0, ε − ‖x − y_i‖)` (continuous on
  `K`, into `conv{y_i}`, with `‖P x − x‖ ≤ ε`), and a Brouwer fixed point of `P ∘ f` on the compact
  convex set `conv{y_i}` inside the finite-dimensional span of the `y_i`.
* `schauder`: a continuous self-map of a nonempty compact convex subset of a real normed space has
  a fixed point (approximate fixed points plus compactness).
* `schauder_subtype`: the same for `f : K → K`.
* `schauder_closed`: in a real Banach space, a map `T` continuous on a nonempty closed convex set
  `F`, with `T(F) ⊆ F` and `T(F)` relatively compact, has a fixed point (apply `schauder` to the
  closed convex hull of `T(F)`, compact by Mazur's theorem `TotallyBounded.convexHull`).
* `schauder_closed_subtype`: the same for `T : F → F`.
-/

namespace Kreps.GeneralEquilibrium.FixedPoint

open Metric Set Filter Topology Module

/-- **Approximate fixed points.** A map `f` continuous on a compact convex set `K` of a real
normed space, with `f(K) ⊆ K`, has for every `ε > 0` a point `x ∈ K` with `‖f x − x‖ ≤ ε`. -/
theorem exists_approx_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {f : E → E}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, ‖f x - x‖ ≤ ε := by
  classical
  obtain ⟨t, htK, htfin, hcov⟩ := finite_approx_of_totallyBounded hK.totallyBounded ε hε
  set s : Finset E := htfin.toFinset with hs
  have hsK : (s : Set E) ⊆ K := by simpa [hs] using htK
  have hcov' : ∀ x ∈ K, ∃ y ∈ s, ‖x - y‖ < ε := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, by simpa [hs] using hy, by rwa [mem_ball, dist_eq_norm] at hxy⟩
  -- the Schauder projection
  set μ : E → E → ℝ := fun y x => max 0 (ε - ‖x - y‖) with hμ
  have hμ0 : ∀ y x, 0 ≤ μ y x := fun y x => le_max_left _ _
  have hμc : ∀ y, Continuous (μ y) := fun y =>
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  set P : E → E := fun x => (∑ y ∈ s, μ y x)⁻¹ • ∑ y ∈ s, μ y x • y with hP
  have hsum : ∀ x ∈ K, 0 < ∑ y ∈ s, μ y x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov' x hx
    refine Finset.sum_pos' (fun z _ => hμ0 z x) ⟨y, hy, ?_⟩
    exact lt_max_of_lt_right (by linarith)
  have hPc : ContinuousOn P K := by
    refine ContinuousOn.smul ?_ ?_
    · exact (continuous_finsetSum _ fun y _ => hμc y).continuousOn.inv₀
        fun x hx => (hsum x hx).ne'
    · exact (continuous_finsetSum _ fun y _ => (hμc y).smul continuous_const).continuousOn
  set C : Set E := convexHull ℝ (s : Set E) with hC
  have hPC : ∀ x ∈ K, P x ∈ C := fun x hx =>
    s.centerMass_mem_convexHull (fun y _ => hμ0 y x) (hsum x hx) fun y hy => hy
  have hPclose : ∀ x ∈ K, ‖P x - x‖ ≤ ε := by
    intro x hx
    have hS := hsum x hx
    have hPx : P x - x = (∑ y ∈ s, μ y x)⁻¹ • ∑ y ∈ s, μ y x • (y - x) := by
      simp only [hP, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    rw [hPx, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS.le), inv_mul_le_iff₀ hS]
    calc ‖∑ y ∈ s, μ y x • (y - x)‖ ≤ ∑ y ∈ s, μ y x * ε := by
          refine norm_sum_le_of_le _ fun y _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hμ0 y x)]
          by_cases hxy : ‖x - y‖ ≤ ε
          · rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left hxy (hμ0 y x)
          · have : μ y x = 0 := max_eq_left (by linarith)
            simp [this]
      _ = (∑ y ∈ s, μ y x) * ε := by rw [Finset.sum_mul]
  -- Brouwer inside the span of the net
  set V : Submodule ℝ E := Submodule.span ℝ (s : Set E) with hV
  have hCV : C ⊆ V := convexHull_min Submodule.subset_span V.convex
  have hPV : ∀ x, P x ∈ V := fun x =>
    V.smul_mem _ (V.sum_mem fun y hy => V.smul_mem _ (Submodule.subset_span hy))
  set C' : Set V := (Subtype.val : V → E) ⁻¹' C with hC'
  have hC'img : (Subtype.val : V → E) '' C' = C := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, hCV hx⟩, hx, rfl⟩
  have hCK : C ⊆ K := convexHull_min hsK hconv
  have hC'c : IsCompact C' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hC'img]
    exact s.finite_toSet.isCompact_convexHull ℝ
  have hC'conv : Convex ℝ C' :=
    Convex.linear_preimage (𝕜 := ℝ) (convex_convexHull ℝ (s : Set E)) V.subtype
  have hsne : (s : Set E).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := hcov' x hx
    exact ⟨y, hy⟩
  have hC'ne : C'.Nonempty := by
    obtain ⟨y, hy⟩ := hsne
    exact ⟨⟨y, Submodule.subset_span hy⟩, subset_convexHull ℝ _ hy⟩
  set h : V → V := fun v => ⟨P (f v), hPV _⟩ with hh
  have hhc : ContinuousOn h C' := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine hPc.comp (hf.comp continuous_subtype_val.continuousOn fun v hv => hCK hv) ?_
    exact fun v hv => hmaps (hCK hv)
  have hhm : MapsTo h C' C' := fun v hv => hPC _ (hmaps (hCK hv))
  obtain ⟨v, hvC, hv⟩ := brouwer hC'c hC'conv hC'ne hhc hhm
  have hvK : (v : E) ∈ K := hCK hvC
  refine ⟨v, hvK, ?_⟩
  have hPv : P (f v) = v := congrArg Subtype.val hv
  calc ‖f v - v‖ = ‖P (f v) - f v‖ := by rw [hPv, norm_sub_rev]
    _ ≤ ε := hPclose _ (hmaps hvK)

/-- **Schauder fixed-point theorem.** A map continuous on a nonempty compact convex subset `K`
of a real normed space and mapping `K` into itself has a fixed point in `K`. -/
theorem schauder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {f : E → E}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  by_contra hcon
  have hne' : ∀ x ∈ K, f x ≠ x := fun x hx h => hcon ⟨x, hx, h⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne ((hf.sub continuousOn_id).norm)
  have hδ : 0 < ‖f x0 - x0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne' x0 hx0))
  obtain ⟨x, hx, hxε⟩ := exists_approx_fixed_point hK hconv hne hf hmaps (half_pos hδ)
  have : ‖f x0 - x0‖ ≤ ‖f x - x‖ := hmin hx
  linarith

/-- **Schauder fixed-point theorem, subtype form.** A continuous self-map of a nonempty compact
convex subset `K` of a real normed space has a fixed point. -/
theorem schauder_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {f : K → K} (hf : Continuous f) :
    ∃ x : K, f x = x := by
  classical
  set F : E → E := fun x => if h : x ∈ K then (f ⟨x, h⟩ : E) else x with hFdef
  have hFK : ∀ x : K, F x = f x := fun x => by simp [hFdef, x.2]
  have hFc : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict F = fun x : K => (f x : E) := funext hFK
    rw [this]
    exact continuous_subtype_val.comp hf
  have hFm : MapsTo F K K := fun x hx => by
    rw [hFK ⟨x, hx⟩]
    exact (f _).2
  obtain ⟨x, hx, hFx⟩ := schauder hK hconv hne hFc hFm
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  rw [← hFK ⟨x, hx⟩]
  exact hFx

/-- **Schauder fixed-point theorem, closed convex form.** In a real Banach space, let `F` be
nonempty, closed and convex, and `T` continuous on `F` with `T(F) ⊆ F` and `T(F)` relatively
compact. Then `T` has a fixed point in `F`. -/
theorem schauder_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Set E} (hcl : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty) {T : E → E}
    (hT : ContinuousOn T F) (hmaps : MapsTo T F F) (hcpt : IsCompact (closure (T '' F))) :
    ∃ x ∈ F, T x = x := by
  set K := closure (convexHull ℝ (T '' F)) with hKdef
  have hTB : TotallyBounded (T '' F) := hcpt.totallyBounded.subset subset_closure
  have hKc : IsCompact K := hTB.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hKF : K ⊆ F := closure_minimal (convexHull_min (image_subset_iff.2 hmaps) hconv) hcl
  have hKconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hKne : K.Nonempty := ((hne.image T).convexHull).closure
  have hKm : MapsTo T K K := fun x hx =>
    subset_closure (subset_convexHull ℝ _ (mem_image_of_mem T (hKF hx)))
  obtain ⟨x, hx, hTx⟩ := schauder hKc hKconv hKne (hT.mono hKF) hKm
  exact ⟨x, hKF hx, hTx⟩

/-- **Schauder fixed-point theorem, closed convex subtype form.** In a real Banach space, a
continuous self-map `T` of a nonempty closed convex set `F` whose range has compact closure has a
fixed point. -/
theorem schauder_closed_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Set E} (hcl : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    {T : F → F} (hT : Continuous T) (hcpt : IsCompact (closure (range fun x => (T x : E)))) :
    ∃ x : F, T x = x := by
  classical
  set G : E → E := fun x => if h : x ∈ F then (T ⟨x, h⟩ : E) else x with hGdef
  have hGF : ∀ x : F, G x = T x := fun x => by simp [hGdef, x.2]
  have hGc : ContinuousOn G F := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : F.domRestrict G = fun x : F => (T x : E) := funext hGF
    rw [this]
    exact continuous_subtype_val.comp hT
  have hGm : MapsTo G F F := fun x hx => by
    rw [hGF ⟨x, hx⟩]
    exact (T _).2
  have himg : G '' F = range fun x => (T x : E) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hGF ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, hGF x⟩
  obtain ⟨x, hx, hGx⟩ := schauder_closed hcl hconv hne hGc hGm (himg ▸ hcpt)
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  rw [← hGF ⟨x, hx⟩]
  exact hGx

end Kreps.GeneralEquilibrium.FixedPoint

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Kakutani's fixed-point theorem in normed spaces

Kakutani (1941) proved that an upper hemicontinuous correspondence with nonempty convex values
from a simplex into itself has a fixed point; Bohnenblust and Karlin (1950) and Glicksberg (1952)
extended it beyond finite dimensions. This module proves the theorem for a nonempty compact convex
subset `K` of any real normed space, with the hypothesis in its closed-graph form: `F x` nonempty
and convex and inside `K` for `x ∈ K`, and the graph of `F` over `K` closed. It includes the
finite-dimensional theorem as the case `FiniteDimensional ℝ E`.

The proof reduces to Schauder's theorem `schauder` by approximate continuous selections (Cellina):

* `exists_approx_fixedPoint`: for every `ε > 0` there is `x ∈ K` lying in the convex hull of the
  values of `F` at points of `K` within `ε` of `x`. Take a finite `ε`-net `{cᵢ} ⊆ K`, a point
  `yᵢ ∈ F cᵢ`, the tent weights `wᵢ(x) = max(0, ε − ‖x − cᵢ‖)`, and the continuous map
  `g x = Σ wᵢ(x) yᵢ / Σ wᵢ(x)` of `K` into itself; a Schauder fixed point of `g` is the point.
* `exists_uhc`: a closed graph into a compact set makes `F` upper hemicontinuous, in the form
  `F x' ⊆ thickening δ (F a)` for `x'` near `a`.
* `kakutani`: approximate fixed points at `ε = 1/(n+1)` have a limit `a ∈ K`; for each `δ > 0`
  they eventually lie in the convex set `thickening δ (F a)`, so `a` lies in every
  `cthickening δ (F a)`, hence in the closed set `F a`.
-/

namespace Kreps.GeneralEquilibrium.FixedPoint

open Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of a correspondence `F` over a set `K`. -/
def graphOn {α : Type*} (K : Set α) (F : α → Set α) : Set (α × α) := {p | p.1 ∈ K ∧ p.2 ∈ F p.1}

/-- The tent weight of the point `x` at the centre `c` with radius `ε`. -/
noncomputable def tent (ε : ℝ) (c x : E) : ℝ := max 0 (ε - ‖x - c‖)

omit [NormedSpace ℝ E] in
/-- Tent weights are nonnegative. -/
theorem tent_nonneg (ε : ℝ) (c x : E) : 0 ≤ tent ε c x := le_max_left _ _

omit [NormedSpace ℝ E] in
/-- A tent weight is positive exactly inside its defining metric ball. -/
theorem tent_pos_iff {ε : ℝ} {c x : E} : 0 < tent ε c x ↔ dist x c < ε := by
  rw [tent, lt_max_iff, dist_eq_norm, sub_pos]
  exact ⟨fun h => h.resolve_left (lt_irrefl 0), Or.inr⟩

omit [NormedSpace ℝ E] in
/-- Each tent weight is continuous as a function of its evaluation point. -/
theorem continuous_tent (ε : ℝ) (c : E) : Continuous (tent ε c) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

omit [NormedSpace ℝ E] in
/-- The values of a correspondence with a closed graph over `K` are closed at points of `K`. -/
theorem isClosed_apply_of_isClosed_graphOn {K : Set E} {F : E → Set E}
    (hgraph : IsClosed (graphOn K F)) {a : E} (ha : a ∈ K) : IsClosed (F a) := by
  have h : F a = (fun y => (a, y)) ⁻¹' graphOn K F := by
    ext y
    simp [graphOn, ha]
  rw [h]
  exact hgraph.preimage (continuous_const.prodMk continuous_id)

/-- **Approximate fixed points.** For every `ε > 0` some `x ∈ K` lies in the convex hull of the
values of `F` at points of `K` within `ε` of `x`. -/
theorem exists_approx_fixedPoint {K : Set E} {F : E → Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (hFne : ∀ x ∈ K, (F x).Nonempty)
    (hFK : ∀ x ∈ K, F x ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, x ∈ convexHull ℝ (⋃ x' ∈ K ∩ ball x ε, F x') := by
  classical
  obtain ⟨t, htK, htf, hcover⟩ := hK.finite_cover_balls hε
  set T := htf.toFinset with hT
  choose! y hy using hFne
  set g : E → E := fun x => T.centerMass (fun c => tent ε c x) y with hg
  have hsum : ∀ x ∈ K, 0 < ∑ c ∈ T, tent ε c x := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcover hx)
    exact Finset.sum_pos' (fun c _ => tent_nonneg ε c x)
      ⟨c, htf.mem_toFinset.2 hc, tent_pos_iff.2 (mem_ball.1 hxc)⟩
  have hgmem : ∀ x ∈ K, g x ∈ convexHull ℝ (⋃ x' ∈ K ∩ ball x ε, F x') := by
    intro x hx
    have hfil : ∑ c ∈ T with tent ε c x ≠ 0, tent ε c x = ∑ c ∈ T, tent ε c x :=
      Finset.sum_filter_ne_zero T
    change T.centerMass (fun c => tent ε c x) y ∈ _
    rw [← Finset.centerMass_filter_ne_zero y]
    refine Finset.centerMass_mem_convexHull _ (fun c _ => tent_nonneg ε c x)
      (hfil ▸ hsum x hx) ?_
    intro c hc
    obtain ⟨hcT, hpos⟩ := Finset.mem_filter.1 hc
    have hcK : c ∈ K := htK (htf.mem_toFinset.1 hcT)
    refine mem_iUnion₂.2 ⟨c, ⟨hcK, ?_⟩, hy c hcK⟩
    rw [mem_ball, dist_comm]
    exact tent_pos_iff.1 (lt_of_le_of_ne (tent_nonneg ε c x) (Ne.symm hpos))
  have hgK : MapsTo g K K := fun x hx =>
    convexHull_min (iUnion₂_subset fun x' hx' => hFK x' hx'.1) hconv (hgmem x hx)
  have hgc : ContinuousOn g K := by
    have hs : ContinuousOn (fun x => ∑ c ∈ T, tent ε c x) K :=
      (continuous_finsetSum T fun c _ => continuous_tent ε c).continuousOn
    have hv : ContinuousOn (fun x => ∑ c ∈ T, tent ε c x • y c) K :=
      (continuous_finsetSum T fun c _ => (continuous_tent ε c).smul continuous_const).continuousOn
    exact (hs.inv₀ fun x hx => (hsum x hx).ne').smul hv
  obtain ⟨x, hx, hfx⟩ := schauder hK hconv hne hgc hgK
  have h := hgmem x hx
  rw [hfx] at h
  exact ⟨x, hx, h⟩

omit [NormedSpace ℝ E] in
/-- **A closed graph into a compact set is upper hemicontinuous**: for every `δ > 0`, the values
of `F` at points of `K` near `a` lie in the `δ`-thickening of `F a`. -/
theorem exists_uhc {K : Set E} {F : E → Set E} (hK : IsCompact K) (hFK : ∀ x ∈ K, F x ⊆ K)
    (hgraph : IsClosed (graphOn K F)) {a : E} (hFa : (F a).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ x' ∈ K, dist x' a < η → F x' ⊆ thickening δ (F a) := by
  by_contra hcon
  have hseq : ∀ n : ℕ, ∃ x' ∈ K, dist x' a < 1 / ((n : ℝ) + 1) ∧
      ∃ y ∈ F x', δ ≤ infDist y (F a) := by
    intro n
    by_contra hn
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun x' hx' hd y hy => ?_⟩
    rw [mem_thickening_iff_infDist_lt hFa]
    by_contra hy'
    exact hn ⟨x', hx', hd, y, hy, not_lt.1 hy'⟩
  choose x' hx'K hx'd y hyF hyd using hseq
  obtain ⟨b, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => hFK _ (hx'K n) (hyF n)
  have hxlim : Tendsto (x' ∘ φ) atTop (𝓝 a) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
      (fun n => (hx'd (φ n)).le) ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hgr : (a, b) ∈ graphOn K F :=
    hgraph.mem_of_tendsto (hxlim.prodMk_nhds hlim)
      (Eventually.of_forall fun n => ⟨hx'K (φ n), hyF (φ n)⟩)
  have h1 : δ ≤ infDist b (F a) :=
    ge_of_tendsto (((continuous_infDist_pt (F a)).tendsto b).comp hlim)
      (Eventually.of_forall fun n => hyd (φ n))
  rw [infDist_zero_of_mem hgr.2] at h1
  linarith

/-- **Kakutani's fixed-point theorem** (Kakutani 1941; Bohnenblust–Karlin 1950; Glicksberg 1952).
Let `K` be a nonempty compact convex subset of a real normed space and `F` a correspondence with
nonempty convex values in `K` at points of `K` and a closed graph over `K`. Then `F` has a fixed
point: some `x ∈ K` with `x ∈ F x`. -/
theorem kakutani {K : Set E} {F : E → Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hFne : ∀ x ∈ K, (F x).Nonempty) (hFconv : ∀ x ∈ K, Convex ℝ (F x))
    (hFK : ∀ x ∈ K, F x ⊆ K) (hgraph : IsClosed (graphOn K F)) : ∃ x ∈ K, x ∈ F x := by
  have happ : ∀ n : ℕ, ∃ x ∈ K,
      x ∈ convexHull ℝ (⋃ x' ∈ K ∩ ball x (1 / ((n : ℝ) + 1)), F x') :=
    fun n => exists_approx_fixedPoint hK hconv hne hFne hFK (by positivity)
  choose x hxK hxhull using happ
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  refine ⟨a, haK, ?_⟩
  rw [← (isClosed_apply_of_isClosed_graphOn hgraph haK).closure_eq,
    closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun δ hδ => ?_
  obtain ⟨η, hη, huhc⟩ := exists_uhc hK hFK hgraph (hFne a haK) hδ
  have h1 : ∀ᶠ n in atTop, dist ((x ∘ φ) n) a < η / 2 :=
    Metric.tendsto_nhds.1 hlim (η / 2) (half_pos hη)
  have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < η / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hη))
  have hev : ∀ᶠ n in atTop, (x ∘ φ) n ∈ thickening δ (F a) := by
    filter_upwards [h1, h2] with n hn1 hn2
    refine convexHull_min ?_ ((hFconv a haK).thickening δ) (hxhull (φ n))
    refine iUnion₂_subset fun x' hx' => huhc x' hx'.1 ?_
    calc dist x' a ≤ dist x' (x (φ n)) + dist (x (φ n)) a := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add ((mem_ball.1 hx'.2).trans hn2) hn1
      _ = η := add_halves η
  exact closure_thickening_subset_cthickening δ _ (mem_closure_of_tendsto hlim hev)

/-- **Kakutani's theorem in `ℝⁿ`**, the form in which it is usually quoted. -/
theorem kakutani_euclidean {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (hFne : ∀ x ∈ K, (F x).Nonempty)
    (hFconv : ∀ x ∈ K, Convex ℝ (F x)) (hFK : ∀ x ∈ K, F x ⊆ K)
    (hgraph : IsClosed (graphOn K F)) : ∃ x ∈ K, x ∈ F x :=
  kakutani hK hconv hne hFne hFconv hFK hgraph

end Kreps.GeneralEquilibrium.FixedPoint

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Economies and Walrasian equilibrium

Kreps I, Definitions 14.2–14.3 and Proposition 14.4, pp. 329–334.
Prices are unrestricted real vectors. Market clearing and social feasibility permit disposal.
Consumption spaces are arbitrary sets; the orthant assumption is explicit where needed.
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The primitives of a finite private-ownership economy, pp. 329–330. -/
structure Economy (H F : Type*) [Fintype H] [Fintype F] (k : ℕ) where
  /-- Consumption spaces. -/
  consumption : H → Set (Fin k → ℝ)
  /-- Utility functions, restricted to the consumption spaces. -/
  utility : H → (Fin k → ℝ) → ℝ
  /-- Consumers' commodity endowments. -/
  endowment : H → Fin k → ℝ
  /-- Each consumer owns a bundle in her consumption space. -/
  endowment_mem : ∀ h, endowment h ∈ consumption h
  /-- Firms' production possibility sets. -/
  production : F → Set (Fin k → ℝ)
  /-- A firm has some available production plan. -/
  production_nonempty : ∀ f, (production f).Nonempty
  /-- Consumer ownership shares of firms. -/
  share : H → F → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ h f, 0 ≤ share h f
  /-- Consumers jointly own each entire firm. -/
  share_sum : ∀ f, ∑ h, share h f = 1

/-- Endogenous wealth from endowment and distributed profits, p. 331. -/
noncomputable def wealth (E : Economy H F k) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * (p ⬝ᵥ z f)

variable (E : Economy H F k) (p : Fin k → ℝ)
  (x : H → Fin k → ℝ) (z : F → Fin k → ℝ)

/-- Definition 14.2: consumer optimality, firm optimality, and market clearing with disposal. -/
structure WalrasianEquilibrium : Prop where
  /-- Consumption feasibility. -/
  consumption_mem : ∀ h, x h ∈ E.consumption h
  /-- Endogenous budget constraints. -/
  budget : ∀ h, p ⬝ᵥ x h ≤ wealth E p z h
  /-- Consumers maximize utility subject to their budgets. -/
  consumer_optimal : ∀ h y, y ∈ E.consumption h →
    p ⬝ᵥ y ≤ wealth E p z h → E.utility h y ≤ E.utility h (x h)
  /-- Production feasibility. -/
  production_mem : ∀ f, z f ∈ E.production f
  /-- Firms maximize profit at the same prices. -/
  firm_optimal : ∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f
  /-- Free disposal of aggregate excess supply. -/
  clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Definition 14.3: an allocation is socially feasible if some production plans support it. -/
def SociallyFeasible (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  (∀ h, x h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) ∧
      ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

/-- Every equilibrium allocation is socially feasible. -/
theorem WalrasianEquilibrium.sociallyFeasible {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) : SociallyFeasible E x :=
  ⟨he.consumption_mem, z, he.production_mem, he.clearing⟩

/-- Endogenous wealth scales linearly with prices. -/
theorem wealth_scale (E : Economy H F k) (a : ℝ) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) : wealth E (a • p) z h = a * wealth E p z h := by
  simp only [wealth, smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- Proposition 14.4(a): multiplying equilibrium prices by a positive scalar preserves it. -/
theorem proposition_14_4a {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {a : ℝ} (ha : 0 < a) :
    WalrasianEquilibrium E (a • p) x z := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem, ?_, he.clearing⟩
  · intro h
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale] using
      mul_le_mul_of_nonneg_left (he.budget h) ha.le
  · intro h y hy hb
    apply he.consumer_optimal h y hy
    simpa only [smul_dotProduct, smul_eq_mul, wealth_scale, mul_le_mul_iff_right₀ ha] using hb
  · intro f y hy
    simpa only [smul_dotProduct, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (he.firm_optimal f y hy) ha.le

/-- Local insatiability on a consumption space, with the ambient metric. -/
def LocallyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ y ∈ X, dist y x < ε ∧ u x < u y

/-- Global insatiability on a consumption space. -/
def GloballyInsatiableOn (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∃ y ∈ X, u x < u y

/-- Local insatiability implies global insatiability. -/
theorem LocallyInsatiableOn.globally {X : Set (Fin k → ℝ)} {u}
    (hu : LocallyInsatiableOn X u) : GloballyInsatiableOn X u := by
  intro x hx
  obtain ⟨y, hy, _, hbetter⟩ := hu x hx 1 zero_lt_one
  exact ⟨y, hy, hbetter⟩

/-- Proposition 14.4(b): a locally insatiable consumer exhausts endogenous wealth.
The neighborhood argument of Proposition 3.1(d) works for arbitrary real prices. -/
theorem proposition_14_4b {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    p ⬝ᵥ x h = wealth E p z h := by
  apply le_antisymm (he.budget h)
  by_contra hn
  have hslack : p ⬝ᵥ x h < wealth E p z h := lt_of_not_ge hn
  have hc : Continuous (fun y : Fin k → ℝ => p ⬝ᵥ y) := by fun_prop
  have hopen : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < wealth E p z h} :=
    isOpen_lt hc continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (x h) hslack
  obtain ⟨y, hy, hd, hu'⟩ := hu (x h) (he.consumption_mem h) ε hε
  exact (not_lt_of_ge (he.consumer_optimal h y hy (hb hd).le)) hu'

/-- Proposition 14.4(c): global insatiability excludes the zero price vector. -/
theorem proposition_14_4c {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h)) : p ≠ 0 := by
  intro hp
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  have hb : p ⬝ᵥ y ≤ wealth E p z h := by simp [hp, wealth]
  exact (not_lt_of_ge (he.consumer_optimal h y hy hb)) hbetter

/-- Profit maximizers earn nonnegative profits when doing nothing is feasible. -/
theorem equilibrium_profit_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} (h0 : 0 ∈ E.production f) :
    0 ≤ p ⬝ᵥ z f := by simpa using he.firm_optimal f 0 h0

/-- Nonnegative profits make a consumer's initial endowment affordable, p. 331. -/
theorem endowment_affordable {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (h0 : ∀ f, 0 ∈ E.production f) (h : H) :
    p ⬝ᵥ E.endowment h ≤ wealth E p z h := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (equilibrium_profit_nonneg he (h0 f)))

/-- Aggregate wealth is aggregate endowment value plus aggregate profit. -/
theorem aggregate_wealth (E : Economy H F k) (p : Fin k → ℝ) (z : F → Fin k → ℝ) :
    ∑ h, wealth E p z h = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  simp only [wealth, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_mul, E.share_sum, one_mul]

/-- Proposition 14.4(e), aggregate Walras' law. -/
theorem proposition_14_4e_walras {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  calc (∑ h, p ⬝ᵥ x h) = ∑ h, wealth E p z h :=
      Finset.sum_congr rfl fun h _ => proposition_14_4b he (hu h)
    _ = _ := aggregate_wealth E p z

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium prices

Kreps I, Proposition 14.4(d–e) and Proposition 14.5, pp. 333–335.
The statements isolate the one-commodity conditions used in the printed proofs.
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Aggregate excess supply of a commodity. -/
noncomputable def excessSupply (E : Economy H F k) (x : H → Fin k → ℝ)
    (z : F → Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ h, E.endowment h i) + (∑ f, z f i) - ∑ h, x h i

/-- Market clearing means nonnegative aggregate excess supply. -/
theorem excessSupply_nonneg {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (i : Fin k) : 0 ≤ excessSupply E x z i :=
  sub_nonneg.mpr (he.clearing i)

/-- The value of aggregate excess supply, expanding the finite sums. -/
theorem value_excessSupply (E : Economy H F k) (p : Fin k → ℝ)
    (x : H → Fin k → ℝ) (z : F → Fin k → ℝ) :
    p ⬝ᵥ excessSupply E x z =
      (∑ h, p ⬝ᵥ E.endowment h) + (∑ f, p ⬝ᵥ z f) - ∑ h, p ⬝ᵥ x h := by
  simp only [dotProduct, excessSupply, mul_sub, mul_add, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i f => p i * z f i),
    Finset.sum_comm (f := fun i h => p i * x h i)]

/-- Each component's price times excess supply is zero under aggregate Walras' law. -/
theorem equilibrium_complementarity {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (i : Fin k) :
    p i * excessSupply E x z i = 0 := by
  have hw : p ⬝ᵥ excessSupply E x z = 0 := by
    rw [value_excessSupply, proposition_14_4e_walras he hu, sub_self]
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * excessSupply E x z j :=
    fun j _ => mul_nonneg (hp j) (excessSupply_nonneg he j)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hw i (Finset.mem_univ i)

/-- Proposition 14.4(e): a good in strict excess supply has zero price. -/
theorem proposition_14_4e_free_good {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {i : Fin k}
    (hs : 0 < excessSupply E x z i) : p i = 0 :=
  (mul_eq_zero.mp (equilibrium_complementarity he hp hu i)).resolve_right hs.ne'

/-- Strictly positive prices imply exact clearing under local insatiability. -/
theorem positive_prices_exact_clearing {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 < p i)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (i : Fin k) :
    (∑ h, x h i) = (∑ h, E.endowment h i) + ∑ f, z f i := by
  have hcomp := equilibrium_complementarity he (fun j => (hp j).le) hu i
  have hz := (mul_eq_zero.mp hcomp).resolve_left (hp i).ne'
  exact (sub_eq_zero.mp hz).symm

/-- A firm can freely dispose of a particular commodity. -/
def FreeDisposalGood (Z : Set (Fin k → ℝ)) (i : Fin k) : Prop :=
  ∀ y ∈ Z, ∀ t : ℝ, 0 ≤ t → y - t • Pi.single i 1 ∈ Z

/-- Proposition 14.4(d), firm case: free disposal of a good excludes a negative price. -/
theorem proposition_14_4d_firm {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} {i : Fin k}
    (hfd : FreeDisposalGood (E.production f) i) : 0 ≤ p i := by
  have h := he.firm_optimal f (z f - Pi.single i 1)
    (by simpa using hfd (z f) (he.production_mem f) 1 zero_le_one)
  simp only [dotProduct_sub, dotProduct_single, mul_one] at h
  linarith

/-- Proposition 14.4(d), consumer case: nondecreasing globally insatiable utility on the
nonnegative orthant excludes negative prices. -/
theorem proposition_14_4d_consumer {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hX : E.consumption h = Set.Ici 0)
    (hu : GloballyInsatiableOn (E.consumption h) (E.utility h))
    (hmono : MonotoneOn (E.utility h) (E.consumption h)) (i : Fin k) : 0 ≤ p i := by
  classical
  by_contra hn
  have hpi : p i < 0 := lt_of_not_ge hn
  obtain ⟨y, hy, hbetter⟩ := hu (x h) (he.consumption_mem h)
  let t : ℝ := (|p ⬝ᵥ y - wealth E p z h| + 1) / (-p i)
  have ht : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr hpi.le)
  have hnew : y + t • Pi.single i 1 ∈ E.consumption h := by
    rw [hX] at hy ⊢
    intro j
    change 0 ≤ y j + t * (Pi.single i (1 : ℝ) : Fin k → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht (by by_cases hji : j = i <;> simp [hji]))
  have hle : y ≤ y + t • Pi.single i 1 := by
    intro j
    change y j ≤ y j + t * (Pi.single i (1 : ℝ) : Fin k → ℝ) j
    exact le_add_of_nonneg_right (mul_nonneg ht (by by_cases hji : j = i <;> simp [hji]))
  have htp : t * p i = -(|p ⬝ᵥ y - wealth E p z h| + 1) := by
    dsimp [t]
    field_simp [hpi.ne]
  have hb : p ⬝ᵥ (y + t • Pi.single i 1) ≤ wealth E p z h := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_single]
    simp only [smul_eq_mul, mul_one, htp]
    linarith [le_abs_self (p ⬝ᵥ y - wealth E p z h)]
  have hopt := he.consumer_optimal h _ hnew hb
  exact not_lt_of_ge hopt (hbetter.trans_le (hmono hy hnew hle))

/-- Strict desirability of a good: increasing it alone strictly increases utility. -/
def StrictlyDesirableGood (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ)
    (i : Fin k) : Prop :=
  ∀ y ∈ X, ∀ t : ℝ, 0 < t → y + t • Pi.single i 1 ∈ X ∧ u y < u (y + t • Pi.single i 1)

/-- Proposition 14.5, part 1: a strictly desirable commodity has strictly positive price. -/
theorem proposition_14_5_part1 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H} {i : Fin k}
    (hi : StrictlyDesirableGood (E.consumption h) (E.utility h) i) : 0 < p i := by
  by_contra hn
  have hn' : p i ≤ 0 := le_of_not_gt hn
  obtain ⟨hy, hbetter⟩ := hi (x h) (he.consumption_mem h) 1 zero_lt_one
  have hb : p ⬝ᵥ (x h + (1 : ℝ) • Pi.single i 1) ≤ wealth E p z h := by
    simp only [one_smul, dotProduct_add, dotProduct_single, mul_one]
    linarith [he.budget h]
  exact (not_lt_of_ge (he.consumer_optimal h _ hy hb)) hbetter

/-- Proposition 14.5, part 2: an incremental input to a positively priced output also has
positive price. The hypothesis is required at every feasible production plan as in the book. -/
theorem proposition_14_5_part2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} {i j : Fin k} (hij : i ≠ j)
    (hi : 0 < p i)
    (htech : ∀ y ∈ E.production f, ∃ y' ∈ E.production f,
      0 < y' i - y i ∧ y' j - y j < 0 ∧ ∀ l, l ≠ i → l ≠ j → y' l = y l) :
    0 < p j := by
  classical
  by_contra hn
  have hj : p j ≤ 0 := le_of_not_gt hn
  obtain ⟨y, hy, hdi, hdj, hrest⟩ := htech (z f) (he.production_mem f)
  have hvec : y - z f = (y i - z f i) • Pi.single i 1 +
      (y j - z f j) • Pi.single j 1 := by
    ext l
    by_cases hli : l = i
    · subst l; simp [hij]
    by_cases hlj : l = j
    · subst l; simp [hij.symm]
    simp [hli, hlj, hrest l hli hlj]
  have hval : p ⬝ᵥ y - p ⬝ᵥ z f =
      (y i - z f i) * p i + (y j - z f j) * p j := by
    rw [← dotProduct_sub, hvec, dotProduct_add]
    simp only [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
  have hfirst : 0 < (y i - z f i) * p i := mul_pos hdi hi
  have hsecond : 0 ≤ (y j - z f j) * p j := mul_nonneg_of_nonpos_of_nonpos hdj.le hj
  linarith [he.firm_optimal f y hy]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fixed-point theory: Appendix 8

Kreps I, pp. 535–542. Brouwer and Kakutani are proved through attributed local copies of
LeanEconomics' analytic proofs. Banach is Mathlib's contraction theorem. Tarski and Zhou are
proved directly with the book's order completeness hypotheses. See the appendix inventory for
the remaining rational-interval construction. Nadler is proved in `Nadler.lean`.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped NNReal

/-- Proposition A8.1: the interval fixed-point theorem, by the intermediate value theorem. -/
theorem proposition_A8_1 {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hm : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = x := by
  have hφ : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 := hm (Set.left_mem_Icc.mpr zero_le_one)
  have h1 := hm (Set.right_mem_Icc.mpr zero_le_one)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' zero_le_one hφ
    (show (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) by constructor <;> linarith [h0.1, h1.2])
  exact ⟨x, hx, by linarith [hx0]⟩

/-- Proposition A8.2: Brouwer on any nonempty compact convex subset of finite-dimensional
commodity space; the map's domain is exactly that subset. -/
theorem proposition_A8_2 {k : ℕ} {X : Set (Fin k → ℝ)}
    (hne : X.Nonempty) (hc : IsCompact X) (hv : Convex ℝ X)
    {f : X → X} (hf : Continuous f) : ∃ x, f x = x :=
  FixedPoint.brouwer_subtype hc hv hne hf

/-- Kreps' sequential definition of upper semicontinuity on a compact domain (Appendix 3).
It includes closed values because constant input sequences are permitted. -/
def UpperSemicontinuousCorrespondence {k : ℕ} (X : Set (Fin k → ℝ))
    (F : (Fin k → ℝ) → Set (Fin k → ℝ)) : Prop :=
  ∀ (xs ys : ℕ → Fin k → ℝ) (x y : Fin k → ℝ),
    (∀ n, xs n ∈ X) → x ∈ X → (∀ n, ys n ∈ F (xs n)) →
    Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) → y ∈ F x

/-- On a closed domain, the sequential condition gives the closed graph required by Kakutani. -/
theorem upperSemicontinuous_closedGraph {k : ℕ} {X : Set (Fin k → ℝ)}
    {F : (Fin k → ℝ) → Set (Fin k → ℝ)} (hX : IsClosed X)
    (hF : UpperSemicontinuousCorrespondence X F) : IsClosed (FixedPoint.graphOn X F) := by
  refine IsSeqClosed.isClosed fun s a hs ha => ?_
  have hx : Tendsto (fun n => (s n).1) atTop (𝓝 a.1) := (continuous_fst.tendsto _).comp ha
  have hy : Tendsto (fun n => (s n).2) atTop (𝓝 a.2) := (continuous_snd.tendsto _).comp ha
  have haX := hX.mem_of_tendsto hx (Eventually.of_forall fun n => (hs n).1)
  exact ⟨haX, hF _ _ _ _ (fun n => (hs n).1) haX (fun n => (hs n).2) hx hy⟩

/-- Proposition A8.3, also Proposition 14.6: Kakutani with the book's upper-semicontinuity
hypothesis, derived from the fully proved closed-graph theorem. -/
theorem proposition_A8_3 {k : ℕ} {X : Set (Fin k → ℝ)}
    (hne : X.Nonempty) (hc : IsCompact X) (hv : Convex ℝ X)
    {F : (Fin k → ℝ) → Set (Fin k → ℝ)} (hF : UpperSemicontinuousCorrespondence X F)
    (hneF : ∀ x ∈ X, (F x).Nonempty) (hvF : ∀ x ∈ X, Convex ℝ (F x))
    (hm : ∀ x ∈ X, F x ⊆ X) : ∃ x ∈ X, x ∈ F x :=
  FixedPoint.kakutani hc hv hne hneF hvF hm (upperSemicontinuous_closedGraph hc.isClosed hF)

/-- Proposition 14.6, the Kakutani theorem used in Chapter 14, p. 338. -/
theorem proposition_14_6 {k : ℕ} {X : Set (Fin k → ℝ)}
    (hne : X.Nonempty) (hc : IsCompact X) (hv : Convex ℝ X)
    {F : (Fin k → ℝ) → Set (Fin k → ℝ)} (hF : UpperSemicontinuousCorrespondence X F)
    (hneF : ∀ x ∈ X, (F x).Nonempty) (hvF : ∀ x ∈ X, Convex ℝ (F x))
    (hm : ∀ x ∈ X, F x ⊆ X) : ∃ x ∈ X, x ∈ F x :=
  proposition_A8_3 hne hc hv hF hneF hvF hm

/-- Corollary A8.4: transport Brouwer through a homeomorphism. Nonemptiness, implicit in the
printed reference to Brouwer, is explicit; the empty space has no fixed point. -/
theorem corollary_A8_4 {X : Type*} [TopologicalSpace X] {k : ℕ}
    {Y : Set (Fin k → ℝ)} (hne : Y.Nonempty) (hc : IsCompact Y) (hv : Convex ℝ Y)
    (e : X ≃ₜ Y) {f : X → X} (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨y, hy⟩ := proposition_A8_2 hne hc hv
    (e.continuous.comp (hf.comp e.symm.continuous))
  refine ⟨e.symm y, e.injective ?_⟩
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hy

/-- Definition A8.5: a contraction with some real Lipschitz bound less than one. -/
def IsContraction {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ a : ℝ, a < 1 ∧ ∀ x y, dist (f x) (f y) ≤ a * dist x y

/-- Proposition A8.6: existence and uniqueness on every nonempty complete metric space. -/
theorem proposition_A8_6 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} (hf : IsContraction f) : ∃! x, f x = x := by
  obtain ⟨a, ha, hdist⟩ := hf
  let b : ℝ≥0 := ⟨max 0 a, le_max_left _ _⟩
  have hb : ContractingWith b f := by
    constructor
    · exact max_lt zero_lt_one ha
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (hdist x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  exact ⟨hb.fixedPoint f, hb.fixedPoint_isFixedPt, fun _ hx => hb.fixedPoint_unique hx⟩

/-- The convergence and geometric error estimate in the proof of A8.6, p. 538. -/
theorem banach_iteration {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {a : ℝ≥0} (hf : ContractingWith a f) (x : X) :
    Tendsto (fun n => f^[n] x) atTop (𝓝 (hf.fixedPoint f)) ∧
      ∀ n, dist (f^[n] x) (hf.fixedPoint f) ≤ dist x (f x) * (a : ℝ) ^ n / (1 - a) :=
  ⟨hf.tendsto_iterate_fixedPoint x, hf.apriori_dist_iterate_fixedPoint_le x⟩

/-- Proposition A8.10, in exactly the order-completeness form of the book: a bottom element
and suprema of all nonempty subsets suffice. The greatest fixed point is also the supremum of
all fixed points. Binary joins and a top element follow from these hypotheses. -/
theorem proposition_A8_10 {X : Type*} [PartialOrder X] (bottom : X)
    (hbottom : ∀ x, bottom ≤ x)
    (hsup : ∀ S : Set X, S.Nonempty → ∃ s, IsLUB S s)
    {f : X → X} (hf : Monotone f) :
    ∃ x, f x = x ∧ IsLUB {y | f y = y} x := by
  let S : Set X := {x | x ≤ f x}
  obtain ⟨x, hx⟩ := hsup S ⟨bottom, hbottom (f bottom)⟩
  have hxf : x ≤ f x := hx.2 (fun y hy => hy.trans (hf (hx.1 hy)))
  have hfx : f x ≤ x := hx.1 (hf hxf)
  have heq : f x = x := le_antisymm hfx hxf
  refine ⟨x, heq, ?_⟩
  constructor
  · intro y hy
    exact hx.1 (le_of_eq hy.symm)
  · intro y hy
    exact hy heq

/-- Proposition A8.11: Zhou's correspondence version of Tarski, with the printed join
condition and attainment of the supremum of every value. -/
theorem proposition_A8_11 {X : Type*} [SemilatticeSup X] (bottom : X)
    (hbottom : ∀ x, bottom ≤ x)
    (hsup : ∀ S : Set X, S.Nonempty → ∃ s, IsLUB S s)
    {F : X → Set X} (hvalues : ∀ x, ∃ m ∈ F x, IsLUB (F x) m)
    (hjoin : ∀ x y, y ≤ x → ∀ u ∈ F x, ∀ v ∈ F y, u ⊔ v ∈ F x) :
    ∃ x, x ∈ F x := by
  choose f hfmem hflub using hvalues
  have hm : Monotone f := by
    intro y x hyx
    have h := (hflub x).1 (hjoin x y hyx (f x) (hfmem x) (f y) (hfmem y))
    exact le_sup_right.trans h
  obtain ⟨x, hx, _⟩ := proposition_A8_10 bottom hbottom hsup hm
  exact ⟨x, by simpa only [hx] using hfmem x⟩

/-- The cube example following A8.10: continuity is not needed for a monotone cube self-map. -/
theorem tarski_cube {k : ℕ} {f : (Fin k → Set.Icc (0 : ℝ) 1) →
    (Fin k → Set.Icc (0 : ℝ) 1)} (hf : Monotone f) : ∃ x, f x = x := by
  let g : (Fin k → Set.Icc (0 : ℝ) 1) →o (Fin k → Set.Icc (0 : ℝ) 1) := ⟨f, hf⟩
  exact ⟨g.gfp, g.isFixedPt_gfp⟩

/-- The real-line counterexample on p. 540: without an upper bound, translation has no fixed
point despite monotonicity and conditional completeness. -/
theorem translation_no_fixed_point : Monotone (fun x : ℝ => x + 1) ∧
    ¬ ∃ x : ℝ, x + 1 = x := by
  constructor
  · intro x y h; linarith
  · rintro ⟨x, hx⟩; linarith

/-- The nonpositive half-line example on p. 540: removing the lower bound is also fatal. -/
theorem negative_translation_no_fixed_point :
    Set.MapsTo (fun x : ℝ => x - 1) (Set.Iic 0) (Set.Iic 0) ∧
      Monotone (fun x : ℝ => x - 1) ∧ ¬ ∃ x ∈ Set.Iic (0 : ℝ), x - 1 = x := by
  refine ⟨fun x hx => by change x ≤ 0 at hx; change x - 1 ≤ 0; linarith, ?_, ?_⟩
  · intro x y h; linarith
  · rintro ⟨x, _, hx⟩; linarith

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nadler's fixed-point theorem

Kreps I, Definition A8.7 and Proposition A8.8, p. 538. This is the compact-valued version
on an arbitrary nonempty complete metric space. The proof follows the requested nearest-point
iteration, whose successive distances decrease geometrically. Uniqueness is not asserted.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology Metric

/-- Definition A8.7: a correspondence is contractive in the Hausdorff metric. Nonempty
compact values are supplied separately, ensuring Hausdorff distances are finite. -/
def ContractiveCorrespondence {X : Type*} [MetricSpace X] (F : X → Set X) : Prop :=
  ∃ a : ℝ, a < 1 ∧ ∀ x y, hausdorffDist (F x) (F y) ≤ a * dist x y

/-- Proposition A8.8: every nonempty compact-valued Hausdorff contraction on a nonempty
complete metric space has a fixed point. -/
theorem proposition_A8_8 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {F : X → Set X} (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsCompact (F x))
    (hcontract : ContractiveCorrespondence F) : ∃ x, x ∈ F x := by
  classical
  obtain ⟨r, hr, hdist⟩ := hcontract
  let a := max 0 r
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt zero_lt_one hr
  have ha : ∀ x y, hausdorffDist (F x) (F y) ≤ a * dist x y := fun x y =>
    (hdist x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  choose next hnext hdnext using fun x => (hc x).exists_infDist_eq_dist (hne x) x
  let x₀ : X := Classical.choice inferInstance
  let xs : ℕ → X := fun n => next^[n] x₀
  have hsucc : ∀ n, xs (n + 1) = next (xs n) := fun n => Function.iterate_succ_apply' ..
  have hmem : ∀ n, xs (n + 1) ∈ F (xs n) := fun n => hsucc n ▸ hnext (xs n)
  have hfinite : ∀ x y, hausdorffEDist (F x) (F y) ≠ ⊤ := fun x y =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x) (hne y)
      (hc x).isBounded (hc y).isBounded
  have hstep : ∀ n, dist (xs (n + 1)) (xs (n + 2)) ≤ a * dist (xs n) (xs (n + 1)) := by
    intro n
    calc dist (xs (n + 1)) (xs (n + 2)) = infDist (xs (n + 1)) (F (xs (n + 1))) := by
          rw [hsucc (n + 1), hdnext]
      _ ≤ hausdorffDist (F (xs n)) (F (xs (n + 1))) :=
          infDist_le_hausdorffDist_of_mem (hmem n) (hfinite _ _)
      _ ≤ a * dist (xs n) (xs (n + 1)) := ha _ _
  have hgeom : ∀ n, dist (xs n) (xs (n + 1)) ≤ dist (xs 0) (xs 1) * a ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (xs (n + 1)) (xs (n + 1 + 1)) ≤ a * dist (xs n) (xs (n + 1)) := hstep n
        _ ≤ a * (dist (xs 0) (xs 1) * a ^ n) := mul_le_mul_of_nonneg_left ih ha0
        _ = dist (xs 0) (xs 1) * a ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric a (dist (xs 0) (xs 1)) ha1 hgeom)
  have hxsucc : Tendsto (fun n => xs (n + 1)) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat 1).2 hx
  have hbound : ∀ n, infDist (xs (n + 1)) (F x) ≤ a * dist (xs n) x := fun n =>
    (infDist_le_hausdorffDist_of_mem (hmem n) (hfinite _ _)).trans (ha _ _)
  have hleft := (continuous_infDist_pt (F x)).continuousAt.tendsto.comp hxsucc
  have hright : Tendsto (fun n => a * dist (xs n) x) atTop (𝓝 (0 : ℝ)) := by
    have hd : Tendsto (fun n => dist (xs n) x) atTop (𝓝 (dist x x)) :=
      hx.dist tendsto_const_nhds
    simpa only [dist_self, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul hd
  have hzero : infDist x (F x) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hbound)) infDist_nonneg
  exact ⟨x, ((hc x).isClosed.mem_iff_infDist_zero (hne x)).mpr hzero⟩

/-- The nonuniqueness observation on p. 538: a constant correspondence taking the entire
space fixes every point. If the space is compact, all hypotheses of Nadler are met. -/
theorem nadler_all_points_fixed {X : Type*} [MetricSpace X] :
    ContractiveCorrespondence (fun _ : X => (Set.univ : Set X)) ∧
      ∀ x : X, x ∈ (Set.univ : Set X) := by
  refine ⟨⟨0, zero_lt_one, fun _ _ => ?_⟩, fun x => Set.mem_univ x⟩
  simp

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Generalized games

Kreps I, Definition 14.7 and Proposition 14.8, pp. 339–341. The strategy spaces may have
different finite dimensions. The constraints and the own-action objective use a full-profile
parameter; the theorem also allows dependence on its own component, and thus applies to the
book's special case where the parameter matters only through the other players' actions.
The lower-continuity hypothesis is the companion-sequence definition from Appendix 4.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- The finite product of the players' strategy sets. -/
def strategySet {I : Type*} {k : I → ℕ} (A : ∀ i, Set (Fin (k i) → ℝ)) :
    Set (∀ i, Fin (k i) → ℝ) := Set.univ.pi A

/-- Definition 14.7(d–e): every player chooses a feasible own-utility maximizer. -/
def GeneralizedNash {I : Type*} {k : I → ℕ}
    (A : ∀ i, Set (Fin (k i) → ℝ))
    (C : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ))
    (u : ∀ i, (∀ j, Fin (k j) → ℝ) → (Fin (k i) → ℝ) → ℝ)
    (a : ∀ i, Fin (k i) → ℝ) : Prop :=
  a ∈ strategySet A ∧ ∀ i, a i ∈ C i a ∧ ∀ b ∈ C i a, u i a b ≤ u i a (a i)

/-- Problem 14.6: component best-response graphs combine into a closed product graph. -/
theorem productCorrespondence_closedGraph {I : Type*} {k : I → ℕ}
    {S : Set (∀ i, Fin (k i) → ℝ)} (hS : IsClosed S)
    {B : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ)}
    (hB : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ S ∧ v.2 ∈ B i v.1}) :
    IsClosed (FixedPoint.graphOn S (fun a => Set.univ.pi (fun i => B i a))) := by
  have heq : FixedPoint.graphOn S (fun a => Set.univ.pi (fun i => B i a)) =
      {v : (∀ i, Fin (k i) → ℝ) × (∀ i, Fin (k i) → ℝ) | v.1 ∈ S} ∩
        ⋂ i, (fun v => (v.1, v.2 i)) ⁻¹' {w | w.1 ∈ S ∧ w.2 ∈ B i w.1} := by
    ext v
    simp only [FixedPoint.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩,
      fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
  rw [heq]
  exact (hS.preimage continuous_fst).inter (isClosed_iInter fun i =>
    (hB i).preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))

/-- Problem 14.6: the pasted correspondence is nonempty valued, convex valued and has
closed graph, given those properties for each component correspondence. -/
theorem problem_14_6 {I : Type*} {k : I → ℕ}
    {S : Set (∀ i, Fin (k i) → ℝ)} (hS : IsClosed S)
    {B : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ)}
    (hne : ∀ i a, a ∈ S → (B i a).Nonempty)
    (hv : ∀ i a, a ∈ S → Convex ℝ (B i a))
    (hg : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ S ∧ v.2 ∈ B i v.1}) :
    (∀ a ∈ S, (Set.univ.pi (fun i => B i a)).Nonempty) ∧
      (∀ a ∈ S, Convex ℝ (Set.univ.pi (fun i => B i a))) ∧
      IsClosed (FixedPoint.graphOn S (fun a => Set.univ.pi (fun i => B i a))) := by
  classical
  refine ⟨?_, ?_, productCorrespondence_closedGraph hS hg⟩
  · intro a ha
    exact ⟨fun i => (hne i a ha).choose, fun i _ => (hne i a ha).choose_spec⟩
  · intro a ha
    exact convex_pi fun i _ => hv i a ha

/-- Proposition 14.8: a generalized game satisfying compactness, convexity, continuity of
constraints, and continuous quasi-concave utility has an equilibrium. The correspondence
continuity is stated as closed graph and the book's feasible companion-sequence condition. -/
theorem proposition_14_8 {I : Type*} [Finite I] {k : I → ℕ}
    (A : ∀ i, Set (Fin (k i) → ℝ))
    (C : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ))
    (u : ∀ i, (∀ j, Fin (k j) → ℝ) → (Fin (k i) → ℝ) → ℝ)
    (hAne : ∀ i, (A i).Nonempty) (hAc : ∀ i, IsCompact (A i))
    (hAv : ∀ i, Convex ℝ (A i))
    (hCm : ∀ i a, a ∈ strategySet A → C i a ⊆ A i)
    (hCne : ∀ i a, a ∈ strategySet A → (C i a).Nonempty)
    (hCv : ∀ i a, a ∈ strategySet A → Convex ℝ (C i a))
    (hCg : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ strategySet A ∧ v.2 ∈ C i v.1})
    (hCl : ∀ i (a : ℕ → ∀ j, Fin (k j) → ℝ) a₀,
      (∀ n, a n ∈ strategySet A) → a₀ ∈ strategySet A → Tendsto a atTop (𝓝 a₀) →
      ∀ b ∈ C i a₀, ∃ bs : ℕ → Fin (k i) → ℝ,
        (∀ᶠ n in atTop, bs n ∈ C i (a n)) ∧ Tendsto bs atTop (𝓝 b))
    (huc : ∀ i, ContinuousOn (fun v => u i v.1 v.2) (strategySet A ×ˢ A i))
    (huv : ∀ i a, a ∈ strategySet A → QuasiconcaveOn ℝ (A i) (u i a)) :
    ∃ a, GeneralizedNash A C u a := by
  classical
  let _ := Fintype.ofFinite I
  let S := strategySet A
  have hSc : IsCompact S := isCompact_univ_pi hAc
  have hSne : S.Nonempty := ⟨fun i => (hAne i).choose, fun i _ => (hAne i).choose_spec⟩
  have hSv : Convex ℝ S := convex_pi fun i _ => hAv i
  let B : ∀ i, (∀ j, Fin (k j) → ℝ) → Set (Fin (k i) → ℝ) :=
    fun i a => {b | b ∈ C i a ∧ ∀ y ∈ C i a, u i a y ≤ u i a b}
  have hBne : ∀ i a, a ∈ S → (B i a).Nonempty := by
    intro i a ha
    have hclosed : IsClosed (C i a) := by
      have heq : C i a = (fun b => (a, b)) ⁻¹' {v | v.1 ∈ S ∧ v.2 ∈ C i v.1} := by
        ext b; simp [ha]
      rw [heq]
      exact (hCg i).preimage (continuous_const.prodMk continuous_id)
    have hCc := (hAc i).of_isClosed_subset hclosed (hCm i a ha)
    have hcont : ContinuousOn (u i a) (C i a) :=
      (huc i).comp (continuousOn_const.prodMk continuousOn_id)
        (fun b hb => ⟨ha, hCm i a ha hb⟩)
    exact hCc.exists_isMaxOn (hCne i a ha) hcont
  have hBv : ∀ i a, a ∈ S → Convex ℝ (B i a) := by
    intro i a ha b hb c hc r s hr hs hrs
    refine ⟨hCv i a ha hb.1 hc.1 hr hs hrs, fun y hy => ?_⟩
    exact (le_min (hb.2 y hy) (hc.2 y hy)).trans
      ((quasiconcaveOn_iff_min_le.mp (huv i a ha)).2
        (hCm i a ha hb.1) (hCm i a ha hc.1) hr hs hrs)
  have hBg : ∀ i, IsClosed {v : (∀ j, Fin (k j) → ℝ) × (Fin (k i) → ℝ) |
      v.1 ∈ S ∧ v.2 ∈ B i v.1} := by
    intro i
    refine IsSeqClosed.isClosed fun v w hv hw => ?_
    have hpa := (continuous_fst.tendsto w).comp hw
    have hwa := hSc.isClosed.mem_of_tendsto hpa (Eventually.of_forall fun n => (hv n).1)
    have hwb := (hCg i).mem_of_tendsto hw
      (Eventually.of_forall fun n => ⟨(hv n).1, (hv n).2.1⟩)
    refine ⟨hwa, hwb.2, fun y hy => ?_⟩
    obtain ⟨ys, hys, hylim⟩ := hCl i (fun n => (v n).1) w.1 (fun n => (hv n).1)
      hwa hpa y hy
    have hlim1 : Tendsto (fun n => u i (v n).1 (ys n)) atTop (𝓝 (u i w.1 y)) := by
      apply ((huc i) (w.1, y) ⟨hwa, hCm i w.1 hwa hy⟩).tendsto.comp (f := fun n => ((v n).1, ys n))
      refine tendsto_nhdsWithin_iff.mpr ⟨hpa.prodMk_nhds hylim, ?_⟩
      exact hys.mono fun n hn => ⟨(hv n).1, hCm i _ (hv n).1 hn⟩
    have hlim2 : Tendsto (fun n => u i (v n).1 (v n).2) atTop (𝓝 (u i w.1 w.2)) := by
      apply ((huc i) w ⟨hwa, hCm i w.1 hwa hwb.2⟩).tendsto.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨hw,
        Eventually.of_forall fun n => ⟨(hv n).1, hCm i _ (hv n).1 (hv n).2.1⟩⟩
    exact le_of_tendsto_of_tendsto hlim1 hlim2 (hys.mono fun n hn => (hv n).2.2 _ hn)
  obtain ⟨a, ha, hfix⟩ := FixedPoint.kakutani
    (F := fun a => Set.univ.pi (fun i => B i a)) hSc hSv hSne
    (fun a ha => ⟨fun i => (hBne i a ha).choose,
      fun i _ => (hBne i a ha).choose_spec⟩)
    (fun a ha => convex_pi fun i _ => hBv i a ha)
    (fun a ha b hb i _ => hCm i a ha (hb i (Set.mem_univ i)).1)
    (productCorrespondence_closedGraph hSc.isClosed hBg)
  exact ⟨a, ha, fun i => hfix i (Set.mem_univ i)⟩

/-- The literal two-player heads/tails feasibility pathology on pp. 339–340: player one's
choice must equal player two's, while player two's must differ from player one's. -/
theorem headsTails_no_feasible_profile :
    ¬ ∃ a b : Bool, a ∈ ({b} : Set Bool) ∧ b ∈ ({!a} : Set Bool) := by
  rintro ⟨a, b, hab, hba⟩
  simp only [Set.mem_singleton_iff] at hab hba
  subst b
  cases a <;> simp at hba

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prescribing the zeros of an excess-demand function

Kreps I, Problem 14.10, p. 357. This is the literal distance-times-ratio construction requested
in the problem. It proves the indicated mathematical step toward Mas-Colell's theorem; it does
not assume or claim the economic realization theorem (Proposition 14.13).
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

/-- The nonnegative unit price simplex. -/
def priceSimplex (k : ℕ) : Set (Fin k → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Each unit-coordinate price vector belongs to the closed price simplex. -/
theorem priceSimplex_vertex {k : ℕ} (i : Fin k) :
    Pi.single i (1 : ℝ) ∈ priceSimplex k := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

/-- The relative interior of the price simplex, described by strictly positive coordinates. -/
def openPriceSimplex (k : ℕ) : Set (Fin k → ℝ) := {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

/-- Euclidean distance from a commodity vector to a set, using the canonical `ℓ²`
realization of the finite coordinate space rather than its default sup norm. -/
noncomputable def euclideanDistanceTo {k : ℕ} (p : Fin k → ℝ)
    (Q : Set (Fin k → ℝ)) : ℝ :=
  Metric.infDist ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm p)
    ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm '' Q)

/-- Euclidean distance to a fixed set is a continuous function of the commodity vector. -/
theorem euclideanDistanceTo_continuous {k : ℕ} (Q : Set (Fin k → ℝ)) :
    Continuous (fun p => euclideanDistanceTo p Q) :=
  (Metric.continuous_infDist_pt _).comp (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous

/-- Euclidean distance vanishes at points of the set. -/
theorem euclideanDistanceTo_of_mem {k : ℕ} {Q : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : p ∈ Q) : euclideanDistanceTo p Q = 0 :=
  Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hp)

/-- For a nonempty closed set, Euclidean distance is zero precisely on that set. -/
theorem euclideanDistanceTo_zero_iff {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : IsClosed Q) (hne : Q.Nonempty) (p : Fin k → ℝ) :
    euclideanDistanceTo p Q = 0 ↔ p ∈ Q := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm
  constructor
  · intro hz
    have hi : e p ∈ e '' Q := ((e.isClosedMap Q hQ).mem_iff_infDist_zero
      (hne.image e)).mpr hz
    obtain ⟨q, hq, heq⟩ := hi
    have hqp : q = p := e.injective heq
    simpa only [hqp] using hq
  · exact euclideanDistanceTo_of_mem

/-- The literal construction in Problem 14.10, using distance to the chosen closed set. -/
noncomputable def prescribedExcessDemand {k : ℕ} (Q : Set (Fin k → ℝ))
    (q p : Fin k → ℝ) : Fin k → ℝ := fun i => euclideanDistanceTo p Q * (q i / p i - 1)

/-- The construction is continuous away from zero prices, including the full simplex interior. -/
theorem prescribedExcessDemand_continuous {k : ℕ} (Q : Set (Fin k → ℝ)) (q : Fin k → ℝ) :
    ContinuousOn (prescribedExcessDemand Q q) (openPriceSimplex k) := by
  apply continuousOn_pi.mpr
  intro i
  exact (euclideanDistanceTo_continuous Q).continuousOn.mul
    ((continuousOn_const.div (continuous_apply i).continuousOn
      (fun p hp => (hp.1 i).ne')).sub continuousOn_const)

/-- The prescribed excess demand satisfies Walras' law exactly. -/
theorem prescribedExcessDemand_walras {k : ℕ} {Q : Set (Fin k → ℝ)} {q p : Fin k → ℝ}
    (hq : q ∈ priceSimplex k) (hp : p ∈ openPriceSimplex k) :
    p ⬝ᵥ prescribedExcessDemand Q q p = 0 := by
  have hterm : ∀ i, p i * prescribedExcessDemand Q q p i =
      euclideanDistanceTo p Q * (q i - p i) := by
    intro i
    unfold prescribedExcessDemand
    field_simp [(hp.1 i).ne']
  simp only [dotProduct, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hq.2, hp.2,
    sub_self, mul_zero]

/-- Problem 14.10: the zero set is exactly the prescribed nonempty closed set. -/
theorem prescribedExcessDemand_zero_iff {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : IsClosed Q) {q p : Fin k → ℝ} (hq : q ∈ Q) (hp : p ∈ openPriceSimplex k) :
    prescribedExcessDemand Q q p = 0 ↔ p ∈ Q := by
  constructor
  · intro hz
    by_contra hn
    have hd : euclideanDistanceTo p Q ≠ 0 :=
      fun hz => hn ((euclideanDistanceTo_zero_iff hQ ⟨q, hq⟩ p).mp hz)
    have hpq : p = q := by
      ext i
      have hi := congrFun hz i
      change euclideanDistanceTo p Q * (q i / p i - 1) = 0 at hi
      have hr := (mul_eq_zero.mp hi).resolve_left hd
      have hratio : q i / p i = 1 := sub_eq_zero.mp hr
      exact ((div_eq_one_iff_eq (hp.1 i).ne').mp hratio).symm
    exact hn (hpq ▸ hq)
  · intro hpQ
    ext i
    simp [prescribedExcessDemand, euclideanDistanceTo_of_mem hpQ]

/-- Positive prices and Walras' law exclude strictly negative excess demand in any good
when all excess demands are nonpositive. -/
theorem nonpositive_excessDemand_eq_zero {k : ℕ} {p v : Fin k → ℝ}
    (hp : ∀ i, 0 < p i) (hw : p ⬝ᵥ v = 0) (hv : ∀ i, v i ≤ 0) : v = 0 := by
  have hterms : ∀ i ∈ Finset.univ, p i * v i ≤ 0 :=
    fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (hv i)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hterms).mp hw
  ext i
  exact (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left (hp i).ne'

/-- Problem 14.10's last question: nonpositive excess demand gives the same price set as
zero excess demand, so no additional equilibria are introduced. -/
theorem prescribedExcessDemand_nonpositive_iff {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : IsClosed Q) {q p : Fin k → ℝ} (hqQ : q ∈ Q) (hq : q ∈ priceSimplex k)
    (hp : p ∈ openPriceSimplex k) :
    (∀ i, prescribedExcessDemand Q q p i ≤ 0) ↔ p ∈ Q := by
  constructor
  · intro hv
    exact (prescribedExcessDemand_zero_iff hQ hqQ hp).mp
      (nonpositive_excessDemand_eq_zero hp.1 (prescribedExcessDemand_walras hq hp) hv)
  · intro hpQ i
    rw [(prescribedExcessDemand_zero_iff hQ hqQ hp).mpr hpQ]
    exact le_rfl

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The zero-price limit in Proposition 14.14

Kreps I, p. 354 and Problem 14.11, p. 357. Without normalizing prices or restricting the
codomain to nonzero prices, the equilibrium correspondence need not have closed graph.
This one-consumer, one-good, no-firm economy has continuous strictly increasing utility.
For every positive endowment its equilibrium price is necessarily strictly positive, but the
prices `1/(n+1)` converge to zero. See `docs/corrections.md`.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- One consumer values the single good; there are no firms. -/
def oneGoodEconomy (e : ℝ) (he : 0 ≤ e) : Economy Unit Empty 1 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ x => x 0
  endowment := fun _ _ => e
  endowment_mem := fun _ _ => he
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- There are no production plans to specify in a pure-exchange economy. -/
def noFirms : Empty → Fin 1 → ℝ := fun f => nomatch f

/-- The good is strictly desirable on the nonnegative orthant. -/
theorem oneGood_desirable (e : ℝ) (he : 0 ≤ e) :
    StrictlyDesirableGood ((oneGoodEconomy e he).consumption ())
      ((oneGoodEconomy e he).utility ()) 0 := by
  intro y hy t ht
  have hsingle : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) = fun _ => 1 := by
    ext i
    fin_cases i
    simp
  rw [hsingle]
  constructor
  · intro i
    exact add_nonneg (hy i) (by simpa using ht.le)
  · change y 0 < y 0 + t * 1
    linarith

/-- All strictly positive prices support consumption of the entire endowment. -/
theorem oneGood_equilibrium (e : ℝ) (he : 0 ≤ e) (p : ℝ) (hp : 0 < p) :
    WalrasianEquilibrium (oneGoodEconomy e he) (fun _ => p) (fun _ _ => e) noFirms := by
  constructor
  · exact fun _ _ => he
  · intro h
    simp [wealth, oneGoodEconomy]
  · intro h y _ hb
    simp only [wealth, oneGoodEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      dotProduct, Fin.sum_univ_one] at hb
    exact (mul_le_mul_iff_right₀ hp).mp hb
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro i
    simp [oneGoodEconomy]

/-- The hypothesis on equilibrium prices in Proposition 14.14 holds for this entire family. -/
theorem oneGood_all_equilibrium_prices_positive (e : ℝ) (he : 0 ≤ e) {p x z}
    (hw : WalrasianEquilibrium (oneGoodEconomy e he) p x z) : 0 < p 0 :=
  proposition_14_5_part1 hw (oneGood_desirable e he)

/-- Zero prices cannot be equilibrium prices for this family. -/
theorem oneGood_zero_not_equilibrium (e : ℝ) (he : 0 ≤ e) (x : Unit → Fin 1 → ℝ) :
    ¬ WalrasianEquilibrium (oneGoodEconomy e he) 0 x noFirms := by
  intro hw
  exact lt_irrefl (0 : ℝ) (oneGood_all_equilibrium_prices_positive e he hw)

/-- The explicit equilibrium prices used in the counterexample. -/
noncomputable def vanishingPrices (n : ℕ) : Fin 1 → ℝ := fun _ => 1 / ((n : ℝ) + 1)

/-- Every price in the sequence is an equilibrium price at the same endowment and allocation. -/
theorem vanishingPrices_equilibrium (n : ℕ) :
    WalrasianEquilibrium (oneGoodEconomy 1 zero_le_one) (vanishingPrices n)
      (fun _ _ => 1) noFirms :=
  oneGood_equilibrium 1 zero_le_one (1 / ((n : ℝ) + 1)) (by positivity)

/-- The sequence converges to the zero vector in commodity-price space. -/
theorem vanishingPrices_tendsto_zero : Tendsto vanishingPrices atTop (𝓝 0) := by
  exact tendsto_pi_nhds.mpr fun _ => tendsto_one_div_add_atTop_nhds_zero_nat

/-- Proposition 14.14 fails in the unrestricted price codomain: even a fixed economy's
set of equilibrium prices and the fixed allocation is not closed. -/
theorem proposition_14_14_unnormalized_counterexample :
    ¬ IsClosed {p : Fin 1 → ℝ |
      WalrasianEquilibrium (oneGoodEconomy 1 zero_le_one) p (fun _ _ => 1) noFirms} := by
  intro hc
  have hz := hc.mem_of_tendsto vanishingPrices_tendsto_zero
    (Eventually.of_forall vanishingPrices_equilibrium)
  exact oneGood_zero_not_equilibrium 1 zero_le_one _ hz

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal Leontief economy

Kreps I, p. 352. Alice and Bob have the common utility `min(x₁,x₂)` and complementary unit
endowments `(1,0)` and `(0,1)`. Every price in the closed normalized simplex is an equilibrium
price, including its endpoints. This is the book's entire example, not a selected price.
-/

namespace Kreps.GeneralEquilibrium

/-- Alice and Bob each own one unit of a different good and both have Leontief utility. -/
def leontiefEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ y => min (y 0) (y 1)
  endowment := fun h => Pi.single h 1
  endowment_mem := by
    intro h i
    by_cases hi : i = h <;> simp [hi]
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Leontief utility is continuous, as asserted in the example's economic primitives. -/
theorem leontief_utility_continuous (h : Fin 2) : Continuous (leontiefEconomy.utility h) :=
  (continuous_apply 0).min (continuous_apply 1)

/-- The diagonal bundle spends exactly the household's wealth at normalized prices. -/
theorem leontief_budget {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex 2) (h : Fin 2) :
    p ⬝ᵥ (fun _ => p h) = p h := by
  change (∑ i, p i * p h) = p h
  rw [← Finset.sum_mul, hp.2, one_mul]

/-- The Leontief utility of any affordable bundle is at most the value of the endowment. -/
theorem leontief_optimal {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex 2)
    (h : Fin 2) {y : Fin 2 → ℝ} (hb : p ⬝ᵥ y ≤ p h) : min (y 0) (y 1) ≤ p h := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  calc min (y 0) (y 1) = p 0 * min (y 0) (y 1) + p 1 * min (y 0) (y 1) := by
        rw [← add_mul, hsum, one_mul]
    _ ≤ p 0 * y 0 + p 1 * y 1 := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hp.1 0))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (hp.1 1))
    _ ≤ p h := by simpa [dotProduct, Fin.sum_univ_two] using hb

/-- The example on p. 352: every nonnegative normalized price supports the allocation
`xᴬ=(p₁,p₁)`, `xᴮ=(p₂,p₂)`. Zero prices at either endpoint are included. -/
theorem leontief_every_simplex_price {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex 2) :
    WalrasianEquilibrium leontiefEconomy p (fun h _ => p h) (fun f => nomatch f) := by
  constructor
  · intro h i
    exact hp.1 h
  · intro h
    simp only [wealth, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      leontiefEconomy, dotProduct_single, mul_one, leontief_budget hp]
    exact le_rfl
  · intro h y _ hb
    simp only [wealth, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      leontiefEconomy, dotProduct_single, mul_one] at hb
    simpa only [leontiefEconomy, min_self] using leontief_optimal hp h hb
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro i
    change (∑ h, p h) ≤ (∑ h : Fin 2, (Pi.single h (1 : ℝ) : Fin 2 → ℝ) i) + ∑ f : Empty, _
    rw [hp.2]
    fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- The simplex of equilibrium prices contains distinct boundary prices. -/
theorem leontief_multiple_equilibrium_prices :
    (Pi.single (0 : Fin 2) (1 : ℝ)) ∈ priceSimplex 2 ∧
      (Pi.single (1 : Fin 2) (1 : ℝ)) ∈ priceSimplex 2 ∧
      (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ Pi.single 1 1 := by
  refine ⟨priceSimplex_vertex 0, priceSimplex_vertex 1, ?_⟩
  intro heq
  have := congrFun heq 0
  norm_num at this

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence with a bounded excess-demand correspondence

Kreps I, Proposition 14.11 (Debreu–Gale–Kuhn–Nikaido), pp. 348–349.
The product correspondence combines excess demand with the auctioneer's maximizers on the
closed price simplex. Compactness, convexity, nonemptiness and the closed graph are derived;
Kakutani then supplies the fixed point. Only the weak Walras inequality is assumed.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- The nonnegative unit price simplex is closed. -/
theorem priceSimplex_isClosed (k : ℕ) : IsClosed (priceSimplex k) := by
  have heq : priceSimplex k = (⋂ i, {p : Fin k → ℝ | 0 ≤ p i}) ∩
      {p | ∑ i, p i = 1} := by
    ext p
    simp [priceSimplex]
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Every simplex coordinate lies between zero and one. -/
theorem priceSimplex_subset_cube {k : ℕ} : priceSimplex k ⊆ Set.Icc 0 1 := by
  intro p hp
  refine ⟨hp.1, fun i => ?_⟩
  change p i ≤ (1 : ℝ)
  have h := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  simpa only [hp.2] using h

/-- The price simplex is compact. -/
theorem priceSimplex_isCompact (k : ℕ) : IsCompact (priceSimplex k) :=
  isCompact_Icc.of_isClosed_subset (priceSimplex_isClosed k) priceSimplex_subset_cube

/-- The price simplex is convex. -/
theorem priceSimplex_convex (k : ℕ) : Convex ℝ (priceSimplex k) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- A positive number of commodities makes the unit simplex nonempty. -/
theorem priceSimplex_nonempty {k : ℕ} (hk : 0 < k) : (priceSimplex k).Nonempty :=
  ⟨Pi.single ⟨0, hk⟩ 1, priceSimplex_vertex _⟩

/-- Prices that maximize the value of a specified excess-demand vector. -/
def auctioneerPrices {k : ℕ} (v : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {p | p ∈ priceSimplex k ∧ ∀ q ∈ priceSimplex k, q ⬝ᵥ v ≤ p ⬝ᵥ v}

/-- The auctioneer has a maximizing price at every excess-demand vector. -/
theorem auctioneerPrices_nonempty {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    (auctioneerPrices v).Nonempty := by
  have hc : ContinuousOn (fun p => p ⬝ᵥ v) (priceSimplex k) := by fun_prop
  obtain ⟨p, hp, hm⟩ :=
    (priceSimplex_isCompact k).exists_isMaxOn (priceSimplex_nonempty hk) hc
  exact ⟨p, hp, hm⟩

/-- The auctioneer's maximizing price set is convex. -/
theorem auctioneerPrices_convex {k : ℕ} (v : Fin k → ℝ) :
    Convex ℝ (auctioneerPrices v) := by
  intro p hp q hq a b ha hb hab
  refine ⟨priceSimplex_convex k hp.1 hq.1 ha hb hab, fun r hr => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hp.2 r hr) ha
  have h2 := mul_le_mul_of_nonneg_left (hq.2 r hr) hb
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
  change r ⬝ᵥ v ≤ a * (p ⬝ᵥ v) + b * (q ⬝ᵥ v)
  calc r ⬝ᵥ v = (a + b) * (r ⬝ᵥ v) := by rw [hab, one_mul]
    _ = a * (r ⬝ᵥ v) + b * (r ⬝ᵥ v) := add_mul _ _ _
    _ ≤ a * (p ⬝ᵥ v) + b * (q ⬝ᵥ v) := add_le_add h1 h2

/-- Each excess-demand coordinate is at most the auctioneer's maximized value. -/
theorem coordinate_le_auctioneer_value {k : ℕ} {p v : Fin k → ℝ}
    (hp : p ∈ auctioneerPrices v) (i : Fin k) : v i ≤ p ⬝ᵥ v := by
  simpa only [single_dotProduct, one_mul] using hp.2 _ (priceSimplex_vertex i)

/-- The auctioneer characterization used literally in Debreu's proof: positive price can
be placed only on a largest excess-demand coordinate. -/
theorem auctioneerPrices_iff_maximal_support {k : ℕ} {p v : Fin k → ℝ} :
    p ∈ auctioneerPrices v ↔
      p ∈ priceSimplex k ∧ ∀ i, 0 < p i → ∀ j, v j ≤ v i := by
  constructor
  · intro hp
    refine ⟨hp.1, fun i hpi j => ?_⟩
    have hnon : ∀ l ∈ Finset.univ, 0 ≤ p l * (p ⬝ᵥ v - v l) :=
      fun l _ => mul_nonneg (hp.1.1 l) (sub_nonneg.mpr (coordinate_le_auctioneer_value hp l))
    have hsum : ∑ l, p l * (p ⬝ᵥ v - v l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.2, one_mul]
      exact sub_self _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsum i (Finset.mem_univ i)
    have heq : p ⬝ᵥ v = v i := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hpi.ne')
    exact heq ▸ coordinate_le_auctioneer_value hp j
  · rintro ⟨hp, hs⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra hn
      push Not at hn
      have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hn i)
      rw [hp.2] at hz
      exact (not_le_of_gt zero_lt_one) hz
    have heq : ∀ j, p j * v j = p j * v i := by
      intro j
      by_cases hj : p j = 0
      · simp [hj]
      · rw [le_antisymm (hs i hi j) (hs j (lt_of_le_of_ne (hp.1 j) (Ne.symm hj)) i)]
    have hpval : p ⬝ᵥ v = v i := by
      simp only [dotProduct, heq, ← Finset.sum_mul, hp.2, one_mul]
    refine ⟨hp, fun q hq => ?_⟩
    rw [hpval]
    calc q ⬝ᵥ v ≤ ∑ j, q j * v i :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs i hi j) (hq.1 j)
      _ = v i := by rw [← Finset.sum_mul, hq.2, one_mul]

/-- The auctioneer correspondence has closed graph. -/
theorem auctioneerPrices_closedGraph (k : ℕ) :
    IsClosed {vp : (Fin k → ℝ) × (Fin k → ℝ) | vp.2 ∈ auctioneerPrices vp.1} := by
  refine IsSeqClosed.isClosed fun s a hs ha => ?_
  have hp := (continuous_snd.tendsto a).comp ha
  refine ⟨(priceSimplex_isClosed k).mem_of_tendsto hp
    (Eventually.of_forall fun n => (hs n).1), fun q hq => ?_⟩
  have hleft : Continuous (fun w : (Fin k → ℝ) × (Fin k → ℝ) => q ⬝ᵥ w.1) := by
    fun_prop
  have hright : Continuous (fun w : (Fin k → ℝ) × (Fin k → ℝ) => w.2 ⬝ᵥ w.1) := by
    fun_prop
  exact le_of_tendsto_of_tendsto ((hleft.tendsto a).comp ha) ((hright.tendsto a).comp ha)
    (Eventually.of_forall fun n => (hs n).2 q hq)

/-- Debreu's product correspondence: new prices maximize current excess demand, while new
excess demand belongs to the correspondence at current prices (pp. 348–349). -/
def debreuProductMap {k : ℕ} (Z : (Fin k → ℝ) → Set (Fin k → ℝ))
    (s : (Fin k → ℝ) × (Fin k → ℝ)) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  auctioneerPrices s.2 ×ˢ Z s.1

/-- Proposition 14.11: a uniformly bounded, nonempty convex-valued upper-semicontinuous
excess-demand correspondence satisfying weak Walras' law has a nonpositive excess demand
at some price in the closed simplex. The commodity dimension is positive. -/
theorem proposition_14_11 {k : ℕ} (hk : 0 < k)
    {Z : (Fin k → ℝ) → Set (Fin k → ℝ)}
    (hu : UpperSemicontinuousCorrespondence (priceSimplex k) Z)
    (hne : ∀ p ∈ priceSimplex k, (Z p).Nonempty)
    (hv : ∀ p ∈ priceSimplex k, Convex ℝ (Z p))
    (hw : ∀ p ∈ priceSimplex k, ∀ v ∈ Z p, p ⬝ᵥ v ≤ 0)
    (hb : ∃ R : ℝ, ∀ p ∈ priceSimplex k, ∀ v ∈ Z p, ‖v‖ ≤ R) :
    ∃ p ∈ priceSimplex k, ∃ v ∈ Z p, ∀ i, v i ≤ 0 := by
  obtain ⟨R, hR⟩ := hb
  let B : Set (Fin k → ℝ) := Metric.closedBall 0 (max R 0)
  let S := priceSimplex k ×ˢ B
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBv : Convex ℝ B := convex_closedBall _ _
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  have hSc : IsCompact S := (priceSimplex_isCompact k).prod hBc
  have hSv : Convex ℝ S := (priceSimplex_convex k).prod hBv
  have hSne : S.Nonempty := (priceSimplex_nonempty hk).prod hBne
  have hZB : ∀ p ∈ priceSimplex k, Z p ⊆ B := by
    intro p hp v hv
    exact mem_closedBall_zero_iff.mpr ((hR p hp v hv).trans (le_max_left R 0))
  have hgraph : IsClosed (FixedPoint.graphOn S (debreuProductMap Z)) := by
    refine IsSeqClosed.isClosed fun s a hs ha => ?_
    have hin : a.1 ∈ S := hSc.isClosed.mem_of_tendsto ((continuous_fst.tendsto a).comp ha)
      (Eventually.of_forall fun n => (hs n).1)
    have hprice : a.2.1 ∈ auctioneerPrices a.1.2 := by
      have hc : Continuous (fun w : ((Fin k → ℝ) × (Fin k → ℝ)) ×
          ((Fin k → ℝ) × (Fin k → ℝ)) => (w.1.2, w.2.1)) := by fun_prop
      exact (auctioneerPrices_closedGraph k).mem_of_tendsto ((hc.tendsto a).comp ha)
        (Eventually.of_forall fun n => (hs n).2.1)
    have hpp : Tendsto (fun n => (s n).1.1) atTop (𝓝 a.1.1) :=
      ((continuous_fst.comp continuous_fst).tendsto a).comp ha
    have hvv : Tendsto (fun n => (s n).2.2) atTop (𝓝 a.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto a).comp ha
    exact ⟨hin, hprice, hu _ _ _ _ (fun n => (hs n).1.1) hin.1
      (fun n => (hs n).2.2) hpp hvv⟩
  obtain ⟨s, hs, hfix⟩ := FixedPoint.kakutani (F := debreuProductMap Z) hSc hSv hSne
    (fun s hs => (auctioneerPrices_nonempty hk s.2).prod (hne s.1 hs.1))
    (fun s hs => (auctioneerPrices_convex s.2).prod (hv s.1 hs.1))
    (fun s hs y hy => ⟨hy.1.1, hZB s.1 hs.1 hy.2⟩) hgraph
  exact ⟨s.1, hs.1, s.2, hfix.2, fun i =>
    (coordinate_le_auctioneer_value hfix.1 i).trans (hw s.1 hs.1 s.2 hfix.2)⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal Brouwer price update

Kreps I, Problem 14.8, p. 356. The unnormalized coordinate is
`max {pᵢ, ζᵢ(p) + pᵢ}` and division by the sum of these coordinates normalizes prices.
The map is continuous on the closed simplex, maps that simplex into itself, and every fixed
point has nonpositive excess demand under the weak Walras inequality. Brouwer supplies one.
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

/-- The literal unnormalized coordinate in Problem 14.8. -/
noncomputable def priceUpdateWeights {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Fin k → ℝ := fun i => max (p i) (z p i + p i)

/-- The price update of Problem 14.8, divided by its sum of coordinates. -/
noncomputable def brouwerPriceUpdate {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Fin k → ℝ :=
  (∑ i, priceUpdateWeights z p i)⁻¹ • priceUpdateWeights z p

/-- The maximum formula equals the old price plus the positive part of excess demand. -/
theorem priceUpdateWeights_eq {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : priceUpdateWeights z p = p + fun i => max (z p i) 0 := by
  ext i
  change max (p i) (z p i + p i) = p i + max (z p i) 0
  by_cases h : z p i ≤ 0
  · rw [max_eq_left (by linarith), max_eq_right h, add_zero]
  · have hp : 0 ≤ z p i := (lt_of_not_ge h).le
    rw [max_eq_right (by linarith), max_eq_left hp]
    ring

/-- The normalizing denominator is at least one, including simplex boundary prices. -/
theorem priceUpdateWeights_sum_ge_one {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) : 1 ≤ ∑ i, priceUpdateWeights z p i := by
  rw [← hp.2]
  exact Finset.sum_le_sum fun i _ => le_max_left _ _

/-- The literal update maps every nonnegative normalized price to another such price. -/
theorem brouwerPriceUpdate_mapsTo {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ) :
    Set.MapsTo (brouwerPriceUpdate z) (priceSimplex k) (priceSimplex k) := by
  intro p hp
  have hpos : 0 < ∑ i, priceUpdateWeights z p i :=
    zero_lt_one.trans_le (priceUpdateWeights_sum_ge_one z hp)
  refine ⟨fun i => ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hpos.le)
      ((hp.1 i).trans (le_max_left _ _))
  · simp only [brouwerPriceUpdate, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'

/-- Continuity of the book's update requires continuity only on the closed simplex. -/
theorem brouwerPriceUpdate_continuous {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hz : ContinuousOn z (priceSimplex k)) :
    ContinuousOn (brouwerPriceUpdate z) (priceSimplex k) := by
  have hw : ContinuousOn (priceUpdateWeights z) (priceSimplex k) := by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_apply i).continuousOn.sup
      (((continuous_apply i).comp_continuousOn hz).add (continuous_apply i).continuousOn)
  have hs : ContinuousOn (fun p => ∑ i, priceUpdateWeights z p i) (priceSimplex k) :=
    continuousOn_finsetSum _ fun i _ => (continuous_apply i).comp_continuousOn hw
  exact (hs.inv₀ (fun p hp =>
    (zero_lt_one.trans_le (priceUpdateWeights_sum_ge_one z hp)).ne')).smul hw

/-- Nonpositive positive-part-weighted excess demand forces every coordinate to be
nonpositive: the positive summands would otherwise include a strictly positive square. -/
theorem nonpositive_of_positivePart_value_nonpositive {k : ℕ} (v : Fin k → ℝ)
    (hv : (fun i => max (v i) 0) ⬝ᵥ v ≤ 0) : ∀ i, v i ≤ 0 := by
  have hnon : ∀ i ∈ Finset.univ, 0 ≤ max (v i) 0 * v i := by
    intro i _
    rcases le_total (v i) 0 with hi | hi
    · rw [max_eq_right hi, zero_mul]
    · rw [max_eq_left hi]; exact mul_self_nonneg _
  intro i
  have hi := Finset.single_le_sum hnon (Finset.mem_univ i)
  have hterm : max (v i) 0 * v i ≤ 0 := hi.trans hv
  by_contra hn
  have hip : 0 < v i := lt_of_not_ge hn
  rw [max_eq_left hip.le] at hterm
  exact not_le_of_gt (mul_pos hip hip) hterm

/-- Every fixed point of the literal map clears excess demand weakly; equality in Walras'
law is not required. -/
theorem brouwerPriceUpdate_fixedPoint {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) (hw : p ⬝ᵥ z p ≤ 0)
    (hfix : brouwerPriceUpdate z p = p) : ∀ i, z p i ≤ 0 := by
  have hs := priceUpdateWeights_sum_ge_one z hp
  have hpos : 0 < ∑ i, priceUpdateWeights z p i := zero_lt_one.trans_le hs
  have heq := congrArg (fun q => q ⬝ᵥ z p) hfix
  simp only [brouwerPriceUpdate, smul_dotProduct, smul_eq_mul] at heq
  rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', priceUpdateWeights_eq, add_dotProduct] at heq
  have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hw
  rw [priceUpdateWeights_eq] at hmul
  apply nonpositive_of_positivePart_value_nonpositive
  nlinarith

/-- Problem 14.8: Brouwer applied to the literal normalized-maximum map gives a price
with nonpositive excess demand for every continuous function obeying weak Walras' law. -/
theorem problem_14_8 {k : ℕ} (hk : 0 < k) {z : (Fin k → ℝ) → Fin k → ℝ}
    (hz : ContinuousOn z (priceSimplex k))
    (hw : ∀ p ∈ priceSimplex k, p ⬝ᵥ z p ≤ 0) :
    ∃ p ∈ priceSimplex k, ∀ i, z p i ≤ 0 := by
  obtain ⟨p, hp, hfix⟩ := FixedPoint.brouwer (priceSimplex_isCompact k)
    (priceSimplex_convex k) (priceSimplex_nonempty hk)
    (brouwerPriceUpdate_continuous hz) (brouwerPriceUpdate_mapsTo z)
  exact ⟨p, hp, brouwerPriceUpdate_fixedPoint hp (hw p hp) hfix⟩

/-- Zero excess demand supplies a concrete instance: the update is the identity on the simplex. -/
theorem brouwerPriceUpdate_zero {k : ℕ} {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) :
    brouwerPriceUpdate (fun _ => 0) p = p := by
  have hw : priceUpdateWeights (fun _ => 0) p = p := by
    ext i
    simp [priceUpdateWeights]
  simp only [brouwerPriceUpdate, hw, hp.2, inv_one, one_smul]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Budget continuity for the bounded economy

Kreps I, proof of Proposition 14.9, pp. 342–344. Income is endogenous and may include
maximized profits. The lower-continuity argument uses a strictly affordable bundle, then
mixes toward it by a coefficient tending to zero. No demand or equilibrium is assumed.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A budget constraint within a specified consumption space and price-dependent wealth. -/
def linearBudget {k : ℕ} (X : Set (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ)
    (p : Fin k → ℝ) : Set (Fin k → ℝ) := {y | y ∈ X ∧ p ⬝ᵥ y ≤ w p}

/-- Convex consumption spaces give convex budget sets at arbitrary real prices. -/
theorem linearBudget_convex {k : ℕ} {X : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    (w : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) : Convex ℝ (linearBudget X w p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  change a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ w p
  calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * w p + b * w p :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = w p := by rw [← add_mul, hab, one_mul]

/-- Closed consumption spaces and continuous wealth give a closed budget graph. -/
theorem linearBudget_closedGraph {k : ℕ} {X P : Set (Fin k → ℝ)}
    (hX : IsClosed X) (hP : IsClosed P) {w : (Fin k → ℝ) → ℝ} (hw : Continuous w) :
    IsClosed {v : (Fin k → ℝ) × (Fin k → ℝ) | v.1 ∈ P ∧ v.2 ∈ linearBudget X w v.1} := by
  exact (hP.preimage continuous_fst).inter ((hX.preimage continuous_snd).inter
    (isClosed_le (by fun_prop) (hw.comp continuous_fst)))

/-- The companion-sequence step of Proposition 14.9: a strictly affordable bundle implies
lower continuity of the budget correspondence, including at a binding budget. -/
theorem linearBudget_companion {k : ℕ} {X P : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    {w : (Fin k → ℝ) → ℝ} (hw : ContinuousOn w P)
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ} (hps : ∀ n, ps n ∈ P) (hp : p ∈ P)
    (hlim : Tendsto ps atTop (𝓝 p)) {y : Fin k → ℝ} (hy : y ∈ linearBudget X w p)
    (hslater : ∃ x ∈ X, p ⬝ᵥ x < w p) :
    ∃ ys : ℕ → Fin k → ℝ, (∀ᶠ n in atTop, ys n ∈ linearBudget X w (ps n)) ∧
      Tendsto ys atTop (𝓝 y) := by
  obtain ⟨x, hx, hstrict⟩ := hslater
  have hwlim : Tendsto (fun n => w (ps n)) atTop (𝓝 (w p)) :=
    (hw p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall hps⟩)
  have hcy : Tendsto (fun n => ps n ⬝ᵥ y) atTop (𝓝 (p ⬝ᵥ y)) :=
    ((show Continuous (fun q => q ⬝ᵥ y) by fun_prop).tendsto p).comp hlim
  have hcx : Tendsto (fun n => ps n ⬝ᵥ x) atTop (𝓝 (p ⬝ᵥ x)) :=
    ((show Continuous (fun q => q ⬝ᵥ x) by fun_prop).tendsto p).comp hlim
  rcases lt_or_eq_of_le hy.2 with hylt | hyeq
  · refine ⟨fun _ => y, ?_, tendsto_const_nhds⟩
    have he := (hwlim.sub hcy).eventually (lt_mem_nhds (sub_pos.mpr hylt))
    exact he.mono fun n hn => ⟨hy.1, (sub_pos.mp hn).le⟩
  · let t : ℕ → ℝ := fun n => max 0 (ps n ⬝ᵥ y - w (ps n)) /
      (ps n ⬝ᵥ y - ps n ⬝ᵥ x)
    have hden : 0 < p ⬝ᵥ y - p ⬝ᵥ x := by rw [hyeq]; exact sub_pos.mpr hstrict
    have htlim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have hn := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hcy.sub hwlim)
      have ht := hn.div (hcy.sub hcx) hden.ne'
      convert ht using 1
      simp only [hyeq, sub_self, max_self, zero_div]
    have hdpos := (hcy.sub hcx).eventually (lt_mem_nhds hden)
    have hxcheap := (hwlim.sub hcx).eventually (lt_mem_nhds (sub_pos.mpr hstrict))
    refine ⟨fun n => (1 - t n) • y + t n • x, ?_, ?_⟩
    · filter_upwards [hdpos, hxcheap] with n hnD hnC
      have ht0 : 0 ≤ t n := div_nonneg (le_max_left _ _) hnD.le
      have ht1 : t n ≤ 1 := (div_le_one hnD).mpr
        (max_le hnD.le (by linarith))
      have htprod : t n * (ps n ⬝ᵥ y - ps n ⬝ᵥ x) =
          max 0 (ps n ⬝ᵥ y - w (ps n)) := div_mul_cancel₀ _ hnD.ne'
      refine ⟨hX hy.1 hx (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      change (1 - t n) * (ps n ⬝ᵥ y) + t n * (ps n ⬝ᵥ x) ≤ w (ps n)
      have hmax := le_max_right 0 (ps n ⬝ᵥ y - w (ps n))
      nlinarith
    · have h1 : Tendsto (fun n => (1 : ℝ) - t n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub htlim
      have h2 := (h1.smul (tendsto_const_nhds (x := y))).add
        (htlim.smul (tendsto_const_nhds (x := x)))
      simpa only [one_smul, zero_smul, add_zero] using h2

/-- An interior endowment has a strictly cheaper neighboring bundle at every normalized
nonnegative price. This is the strict-feasibility fact used in the bounded economy. -/
theorem interior_endowment_strictly_affordable {k : ℕ} {X : Set (Fin k → ℝ)}
    {e p : Fin k → ℝ} (he : e ∈ interior X) (hp : p ∈ priceSimplex k)
    {w : ℝ} (hw : p ⬝ᵥ e ≤ w) : ∃ x ∈ X, p ⬝ᵥ x < w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra hn
    push Not at hn
    have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hn i)
    rw [hp.2] at hz
    exact (not_le_of_gt zero_lt_one) hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  let d : Fin k → ℝ := Pi.single i 1
  have hd : ‖d‖ = 1 := by simp [d, Pi.norm_single]
  have hmem : e - (r / 2) • d ∈ X := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : e - (r / 2) • d - e = -((r / 2) • d) := by abel
    rw [heq, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  refine ⟨_, hmem, ?_⟩
  rw [dotProduct_sub, dotProduct_smul]
  simp only [d, dotProduct_single, mul_one, smul_eq_mul]
  have hprod : 0 < (r / 2) * p i := mul_pos (half_pos hr) hi
  linarith

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bounded economy's generalized game

Kreps I, Proposition 14.9, pp. 342–344. The players are an auctioneer, the households and
the firms. Household budgets use maximized profits, as in the source, rather than profits
at the current actions of the firm players. Compactness supplies finite attained profit
maxima, and their continuity follows from the maximum theorem.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The economic primitive hypotheses of Proposition 14.9. -/
structure BoundedEconomyHyp (E : Economy H F k) : Prop where
  /-- Compact consumption spaces. -/
  consumption_compact : ∀ h, IsCompact (E.consumption h)
  /-- Convex consumption spaces. -/
  consumption_convex : ∀ h, Convex ℝ (E.consumption h)
  /-- Endowments are interior to consumption spaces. -/
  endowment_interior : ∀ h, E.endowment h ∈ interior (E.consumption h)
  /-- Utilities are continuous on their consumption spaces. -/
  utility_continuous : ∀ h, ContinuousOn (E.utility h) (E.consumption h)
  /-- Preferences are convex, represented by quasi-concave utility. -/
  utility_quasiconcave : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h)
  /-- Compact technologies. -/
  production_compact : ∀ f, IsCompact (E.production f)
  /-- Convex technologies. -/
  production_convex : ∀ f, Convex ℝ (E.production f)
  /-- Doing nothing is feasible for every firm. -/
  production_zero : ∀ f, (0 : Fin k → ℝ) ∈ E.production f

/-- The maximal profit used in the consumer players' budget constraints. -/
noncomputable def boundedProfit (E : Economy H F k) (f : F) (p : Fin k → ℝ) : ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' E.production f)

/-- Compact nonempty technologies make the profit supremum finite and attained. -/
theorem boundedProfit_attained {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (f : F) (p : Fin k → ℝ) : ∃ y ∈ E.production f,
    boundedProfit E f p = p ⬝ᵥ y ∧ ∀ z ∈ E.production f, p ⬝ᵥ z ≤ p ⬝ᵥ y :=
  (hE.production_compact f).exists_sSup_image_eq_and_ge (E.production_nonempty f)
    (by fun_prop)

/-- A maximizing plan realizes the profit function. -/
theorem boundedProfit_eq_of_max {E : Economy H F k} (hE : BoundedEconomyHyp E)
    {f : F} {p z : Fin k → ℝ} (hz : z ∈ E.production f)
    (hm : ∀ y ∈ E.production f, p ⬝ᵥ y ≤ p ⬝ᵥ z) : boundedProfit E f p = p ⬝ᵥ z := by
  obtain ⟨y, hy, hv, hbest⟩ := boundedProfit_attained hE f p
  rw [hv]
  exact le_antisymm (hm y hy) (hbest z hz)

/-- The zero production plan guarantees nonnegative maximized profits at every price. -/
theorem boundedProfit_nonnegative {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (f : F) (p : Fin k → ℝ) : 0 ≤ boundedProfit E f p := by
  obtain ⟨y, _, hv, hm⟩ := boundedProfit_attained hE f p
  rw [hv]
  simpa only [dotProduct_zero] using hm 0 (hE.production_zero f)

/-- Maximized profit is continuous for a compact fixed technology. -/
theorem boundedProfit_continuous {E : Economy H F k} (hE : BoundedEconomyHyp E) (f : F) :
    Continuous (boundedProfit E f) :=
  (hE.production_compact f).continuous_sSup (by fun_prop)

/-- Endogenous wealth based on maximized profits, as specified on p. 342. -/
noncomputable def boundedWealth (E : Economy H F k) (h : H) (p : Fin k → ℝ) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * boundedProfit E f p

/-- This maximized-profit wealth is continuous in prices. -/
theorem boundedWealth_continuous {E : Economy H F k} (hE : BoundedEconomyHyp E) (h : H) :
    Continuous (boundedWealth E h) := by
  apply Continuous.add (by fun_prop)
  exact continuous_finsetSum _ fun f _ => continuous_const.mul (boundedProfit_continuous hE f)

/-- Nonnegative profit distributions make the endowment affordable. -/
theorem endowment_value_le_boundedWealth {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (h : H) (p : Fin k → ℝ) : p ⬝ᵥ E.endowment h ≤ boundedWealth E h p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (boundedProfit_nonnegative hE f p))

/-- Every consumer player has a strictly affordable bundle at every normalized price. -/
theorem boundedWealth_strictly_affordable {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (h : H) {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) :
    ∃ x ∈ E.consumption h, p ⬝ᵥ x < boundedWealth E h p :=
  interior_endowment_strictly_affordable (hE.endowment_interior h) hp
    (endowment_value_le_boundedWealth hE h p)

/-- The auctioneer, household and firm players in the game of Proposition 14.9. -/
abbrev EconomyPlayer (H F : Type*) := Option (H ⊕ F)

/-- The strategy sets: price simplex, consumption spaces and technologies. -/
def boundedActions (E : Economy H F k) : EconomyPlayer H F → Set (Fin k → ℝ)
  | none => priceSimplex k
  | some (Sum.inl h) => E.consumption h
  | some (Sum.inr f) => E.production f

/-- The household allocation extracted from a strategy profile. -/
def gameConsumption (a : EconomyPlayer H F → Fin k → ℝ) (h : H) : Fin k → ℝ :=
  a (some (Sum.inl h))

/-- The production plans extracted from a strategy profile. -/
def gameProduction (a : EconomyPlayer H F → Fin k → ℝ) (f : F) : Fin k → ℝ :=
  a (some (Sum.inr f))

/-- Constraints use maximized profits, while firms and the auctioneer are unconstrained
beyond their respective full strategy sets. -/
def boundedConstraints (E : Economy H F k) : EconomyPlayer H F →
    (EconomyPlayer H F → Fin k → ℝ) → Set (Fin k → ℝ)
  | none, _ => priceSimplex k
  | some (Sum.inl h), a => linearBudget (E.consumption h) (boundedWealth E h) (a none)
  | some (Sum.inr f), _ => E.production f

/-- The utilities of the auctioneer, households and firms, p. 342. -/
noncomputable def boundedPayoff (E : Economy H F k) : EconomyPlayer H F →
    (EconomyPlayer H F → Fin k → ℝ) → (Fin k → ℝ) → ℝ
  | none, a, p => p ⬝ᵥ (-excessSupply E (gameConsumption a) (gameProduction a))
  | some (Sum.inl h), _, x => E.utility h x
  | some (Sum.inr _), a, z => a none ⬝ᵥ z

/-- A linear dot-product objective is quasi-concave on every convex feasible domain. -/
theorem dotProduct_quasiconcave {X : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    (p : Fin k → ℝ) : QuasiconcaveOn ℝ X (fun x => p ⬝ᵥ x) := by
  apply quasiconcaveOn_iff_min_le.mpr
  refine ⟨hX, fun x _ y _ a b ha hb hab => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  change min (p ⬝ᵥ x) (p ⬝ᵥ y) ≤ a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y)
  calc min (p ⬝ᵥ x) (p ⬝ᵥ y) =
      a * min (p ⬝ᵥ x) (p ⬝ᵥ y) + b * min (p ⬝ᵥ x) (p ⬝ᵥ y) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Walrasian equilibrium from bounded economic primitives

Kreps I, Proposition 14.9, pp. 342–344. All generalized-game hypotheses are derived from
the compact convex economic primitives and interior endowments. The auctioneer's optimality
and the aggregate budget inequality then establish commodity-by-commodity market clearing.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The auctioneer/household/firm game satisfies Proposition 14.8 under the primitive
hypotheses of the bounded economy theorem. -/
theorem boundedGame_nash_exists {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (hk : 0 < k) :
    ∃ a, GeneralizedNash (boundedActions E) (boundedConstraints E) (boundedPayoff E) a := by
  have hAc : ∀ i, IsCompact (boundedActions E i) := by
    rintro (_ | (h | f))
    · exact priceSimplex_isCompact k
    · exact hE.consumption_compact h
    · exact hE.production_compact f
  have hSc : IsCompact (strategySet (boundedActions E)) := isCompact_univ_pi hAc
  refine proposition_14_8 (boundedActions E) (boundedConstraints E) (boundedPayoff E)
    ?_ hAc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | (h | f))
    · exact priceSimplex_nonempty hk
    · exact ⟨E.endowment h, E.endowment_mem h⟩
    · exact E.production_nonempty f
  · rintro (_ | (h | f))
    · exact priceSimplex_convex k
    · exact hE.consumption_convex h
    · exact hE.production_convex f
  · rintro (_ | (h | f)) a _ y hy
    · exact hy
    · exact hy.1
    · exact hy
  · rintro (_ | (h | f)) a ha
    · exact priceSimplex_nonempty hk
    · obtain ⟨x, hx, hc⟩ := boundedWealth_strictly_affordable hE h (ha none (Set.mem_univ _))
      exact ⟨x, hx, hc.le⟩
    · exact E.production_nonempty f
  · rintro (_ | (h | f)) a _
    · exact priceSimplex_convex k
    · exact linearBudget_convex (hE.consumption_convex h) _ _
    · exact hE.production_convex f
  · rintro (_ | (h | f))
    · exact hSc.isClosed.prod (priceSimplex_isClosed k)
    · have hbudget := linearBudget_closedGraph (hE.consumption_compact h).isClosed
        (priceSimplex_isClosed k) (boundedWealth_continuous hE h)
      refine IsSeqClosed.isClosed fun s a hs ha => ?_
      have hstate := hSc.isClosed.mem_of_tendsto ((continuous_fst.tendsto a).comp ha)
        (Eventually.of_forall fun n => (hs n).1)
      have hp : Continuous (fun v : ((EconomyPlayer H F → Fin k → ℝ) × (Fin k → ℝ)) =>
          (v.1 none, v.2)) := by fun_prop
      have hb := hbudget.mem_of_tendsto ((hp.tendsto a).comp ha)
        (Eventually.of_forall fun n =>
          ⟨(hs n).1 none (Set.mem_univ _), (hs n).2⟩)
      exact ⟨hstate, hb.2⟩
    · exact hSc.isClosed.prod (hE.production_compact f).isClosed
  · rintro (_ | (h | f)) a a₀ ha ha₀ hlim b hb
    · exact ⟨fun _ => b, Eventually.of_forall fun _ => hb, tendsto_const_nhds⟩
    · apply linearBudget_companion (hE.consumption_convex h)
        (boundedWealth_continuous hE h).continuousOn
        (fun n => ha n none (Set.mem_univ _)) (ha₀ none (Set.mem_univ _))
        (((continuous_apply none).tendsto a₀).comp hlim) hb
      exact boundedWealth_strictly_affordable hE h (ha₀ none (Set.mem_univ _))
    · exact ⟨fun _ => b, Eventually.of_forall fun _ => hb, tendsto_const_nhds⟩
  · rintro (_ | (h | f))
    · change ContinuousOn
        (fun v : (EconomyPlayer H F → Fin k → ℝ) × (Fin k → ℝ) =>
          v.2 ⬝ᵥ (-excessSupply E (gameConsumption v.1) (gameProduction v.1))) _
      have hc : Continuous (fun v : (EconomyPlayer H F → Fin k → ℝ) × (Fin k → ℝ) =>
          v.2 ⬝ᵥ (-excessSupply E (gameConsumption v.1) (gameProduction v.1))) := by
        unfold excessSupply gameConsumption gameProduction
        fun_prop
      exact hc.continuousOn
    · exact (hE.utility_continuous h).comp continuousOn_snd (fun _ hx => hx.2)
    · dsimp only [boundedPayoff]
      fun_prop
  · rintro (_ | (h | f)) a _
    · let v := -excessSupply E (gameConsumption a) (gameProduction a)
      change QuasiconcaveOn ℝ (priceSimplex k) (fun p => p ⬝ᵥ v)
      have heq : (fun p => p ⬝ᵥ v) = (fun p => v ⬝ᵥ p) :=
        funext fun p => dotProduct_comm p v
      rw [heq]
      exact dotProduct_quasiconcave (priceSimplex_convex k) v
    · exact hE.utility_quasiconcave h
    · exact dotProduct_quasiconcave (hE.production_convex f) (a none)

/-- At a Nash profile every firm's action realizes its maximized profit, so the two
wealth formulas agree. -/
theorem boundedGame_wealth_eq {E : Economy H F k} (hE : BoundedEconomyHyp E)
    {a : EconomyPlayer H F → Fin k → ℝ}
    (ha : GeneralizedNash (boundedActions E) (boundedConstraints E) (boundedPayoff E) a)
    (h : H) : boundedWealth E h (a none) = wealth E (a none) (gameProduction a) h := by
  unfold boundedWealth wealth
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  have hf := ha.2 (some (Sum.inr f))
  rw [boundedProfit_eq_of_max hE hf.1 hf.2]
  rfl

/-- Nash equilibria of the bounded game are Walrasian equilibria: maximizers solve the
individual problems, and the auctioneer's simplex deviations enforce market clearing. -/
theorem boundedGame_isWalrasian {E : Economy H F k} (hE : BoundedEconomyHyp E)
    {a : EconomyPlayer H F → Fin k → ℝ}
    (ha : GeneralizedNash (boundedActions E) (boundedConstraints E) (boundedPayoff E) a) :
    WalrasianEquilibrium E (a none) (gameConsumption a) (gameProduction a) := by
  have hbudget : ∀ h, a none ⬝ᵥ gameConsumption a h ≤
      wealth E (a none) (gameProduction a) h := by
    intro h
    have hb := (ha.2 (some (Sum.inl h))).1.2
    rw [← boundedGame_wealth_eq hE ha h]
    exact hb
  constructor
  · intro h
    exact (ha.2 (some (Sum.inl h))).1.1
  · exact hbudget
  · intro h y hy hb
    apply (ha.2 (some (Sum.inl h))).2 y
    refine ⟨hy, ?_⟩
    rw [boundedGame_wealth_eq hE ha h]
    exact hb
  · intro f
    exact (ha.2 (some (Sum.inr f))).1
  · intro f y hy
    exact (ha.2 (some (Sum.inr f))).2 y hy
  · intro i
    have hsum := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hbudget h)
    rw [aggregate_wealth] at hsum
    have hvalue : a none ⬝ᵥ (-excessSupply E (gameConsumption a) (gameProduction a)) ≤ 0 := by
      rw [dotProduct_neg, value_excessSupply]
      linarith
    have hmax : a none ∈ auctioneerPrices
        (-excessSupply E (gameConsumption a) (gameProduction a)) := ha.2 none
    have hi := (coordinate_le_auctioneer_value hmax i).trans hvalue
    change -(excessSupply E (gameConsumption a) (gameProduction a) i) ≤ 0 at hi
    exact sub_nonneg.mp (neg_nonpos.mp hi)

/-- Proposition 14.9: the bounded economy has a Walrasian equilibrium, derived entirely
from compactness, convexity, continuous convex preferences and interior endowments. -/
theorem proposition_14_9 {E : Economy H F k} (hE : BoundedEconomyHyp E) (hk : 0 < k) :
    ∃ p ∈ priceSimplex k, ∃ x z, WalrasianEquilibrium E p x z := by
  obtain ⟨a, ha⟩ := boundedGame_nash_exists hE hk
  exact ⟨a none, ha.1 none (Set.mem_univ _), gameConsumption a, gameProduction a,
    boundedGame_isWalrasian hE ha⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why the bounded game uses maximized profits

Kreps I, Problem 14.7, p. 356. A one-consumer, one-firm, one-good economy satisfies every
primitive assumption of Proposition 14.9: `X=[0,2]`, `e=1`, `u(x)=x`, `Z=[-2,0]`, full ownership.
At price one the firm's feasible action `z=-2` would give the consumer wealth `-1`, making
the modified constraint empty. Maximized profit is zero and the original budget is nonempty.
Thus the proposed replacement destroys a hypothesis needed for Proposition 14.8 away from
equilibrium, even in an economy satisfying all the bounded-economy assumptions.
-/

namespace Kreps.GeneralEquilibrium

/-- The compact one-good economy used to test the modified constraint in Problem 14.7. -/
def lossActionEconomy : Economy Unit Unit 1 where
  consumption := fun _ => Set.Icc 0 2
  utility := fun _ x => x 0
  endowment := fun _ _ => 1
  endowment_mem := by intro h; constructor <;> intro i <;> norm_num
  production := fun _ => Set.Icc (fun _ => -2) 0
  production_nonempty := by intro f; exact ⟨0, by constructor <;> intro i <;> norm_num⟩
  share := fun _ _ => 1
  share_nonneg := by intros; norm_num
  share_sum := by intro f; simp

/-- The example satisfies every hypothesis of the bounded-economy existence theorem. -/
theorem lossActionEconomy_hyp : BoundedEconomyHyp lossActionEconomy := by
  constructor
  · intro h; exact isCompact_Icc
  · intro h; exact convex_Icc _ _
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩
    intro y hy
    have hb : ∀ i, |y i - 1| < 1 := by
      intro i
      have hi := norm_le_pi_norm (y - fun _ : Fin 1 => (1 : ℝ)) i
      have hd : ‖y - fun _ : Fin 1 => (1 : ℝ)‖ < 1 := by
        simpa only [Metric.mem_ball, dist_eq_norm, lossActionEconomy] using hy
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hi.trans_lt hd
    constructor
    · intro i
      change (0 : ℝ) ≤ y i
      have hi := (abs_lt.mp (hb i)).1
      linarith
    · intro i
      change y i ≤ (2 : ℝ)
      have hi := (abs_lt.mp (hb i)).2
      linarith
  · intro h; exact (continuous_apply 0).continuousOn
  · intro h
    change QuasiconcaveOn ℝ (Set.Icc (0 : Fin 1 → ℝ) 2) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      dotProduct_quasiconcave (convex_Icc (0 : Fin 1 → ℝ) 2) (fun _ => 1)
  · intro f; exact isCompact_Icc
  · intro f; exact convex_Icc _ _
  · intro f; constructor <;> intro i <;> norm_num

/-- The example has a Walrasian equilibrium by the primitive existence theorem. -/
theorem lossActionEconomy_equilibrium :
    ∃ p ∈ priceSimplex 1, ∃ x z, WalrasianEquilibrium lossActionEconomy p x z :=
  proposition_14_9 lossActionEconomy_hyp (by norm_num)

/-- The firm is allowed to undertake the loss-making action `-2`. -/
theorem lossAction_feasible : (fun _ : Fin 1 => (-2 : ℝ)) ∈ lossActionEconomy.production () := by
  constructor <;> intro i <;> norm_num

/-- The profit-maximizing firm instead chooses zero production and earns zero profit. -/
theorem lossAction_maximizedProfit :
    boundedProfit lossActionEconomy () (fun _ => 1) = 0 := by
  have hz : (0 : Fin 1 → ℝ) ∈ lossActionEconomy.production () :=
    lossActionEconomy_hyp.production_zero ()
  have hm : ∀ y ∈ lossActionEconomy.production (), (fun _ => (1 : ℝ)) ⬝ᵥ y ≤
      (fun _ => (1 : ℝ)) ⬝ᵥ (0 : Fin 1 → ℝ) := by
    intro y hy
    simpa only [dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply] using hy.2 0
  simpa only [dotProduct_zero] using boundedProfit_eq_of_max lossActionEconomy_hyp hz hm

/-- The original game gives the consumer wealth exactly one. -/
theorem lossAction_original_wealth_one :
    boundedWealth lossActionEconomy () (fun _ => 1) = 1 := by
  simp only [boundedWealth, Fintype.sum_unique]
  rw [lossAction_maximizedProfit]
  norm_num [lossActionEconomy, dotProduct]

/-- With maximized profits, the consumer's wealth is one and her endowment is affordable. -/
theorem lossAction_original_budget_nonempty :
    (linearBudget (lossActionEconomy.consumption ())
      (boundedWealth lossActionEconomy ()) (fun _ => 1)).Nonempty := by
  refine ⟨fun _ => 1, lossActionEconomy.endowment_mem (), ?_⟩
  exact endowment_value_le_boundedWealth lossActionEconomy_hyp () _

/-- Problem 14.7: using the firm's current feasible action instead of its maximized profit
can make the consumer's budget set empty, invalidating the nonempty-constraint hypothesis. -/
theorem problem_14_7_current_profit_budget_empty :
    {y : Fin 1 → ℝ | y ∈ lossActionEconomy.consumption () ∧
      (fun _ => (1 : ℝ)) ⬝ᵥ y ≤
        wealth lossActionEconomy (fun _ => 1) (fun _ _ => -2) ()} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hl : 0 ≤ y 0 := hy.1.1 0
  have hb := hy.2
  norm_num [wealth, lossActionEconomy, dotProduct, Fin.sum_univ_one] at hb
  linarith

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Truncated prices and interior excess-demand existence

Kreps I, Proposition 14.12, pp. 349–351. Positive truncations of the simplex admit
Kakutani fixed points. Walras' law and the common lower bound give a common bound on
their excess demands. The boundary-divergence hypothesis then puts their limit inside
the simplex, where upper semicontinuity and the auctioneer's optimality give zero demand.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- The affine parametrization of the simplex with every price at least `ε`. -/
def trimmedPrice {k : ℕ} (ε : ℝ) (q : Fin k → ℝ) : Fin k → ℝ :=
  fun i => ε + (1 - k * ε) * q i

/-- A positive truncation below `1/k` puts every simplex price in the open simplex. -/
theorem trimmedPrice_mem {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hkε : k * ε < 1)
    {q : Fin k → ℝ} (hq : q ∈ priceSimplex k) :
    trimmedPrice ε q ∈ openPriceSimplex k ∧ ∀ i, ε ≤ trimmedPrice ε q i := by
  have hl : ∀ i, ε ≤ trimmedPrice ε q i := fun i =>
    le_add_of_nonneg_right (mul_nonneg (by linarith) (hq.1 i))
  refine ⟨⟨fun i => hε.trans_le (hl i), ?_⟩, hl⟩
  simp only [trimmedPrice, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hq.2]
  ring

/-- The value at trimmed prices separates the floor and the auctioneer's residual weight. -/
theorem trimmedPrice_value {k : ℕ} (ε : ℝ) (q v : Fin k → ℝ) :
    trimmedPrice ε q ⬝ᵥ v = ε * ∑ i, v i + (1 - k * ε) * (q ⬝ᵥ v) := by
  simp only [dotProduct, trimmedPrice, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- Walras' law bounds each demand above on a simplex with prices bounded away from zero. -/
theorem excessDemand_upper_of_price_floor {k : ℕ} {p v : Fin k → ℝ} {ε L : ℝ}
    (hp : p ∈ priceSimplex k) (hε : 0 < ε) (hL : 0 ≤ L)
    (hfloor : ∀ i, ε ≤ p i) (hlower : ∀ i, -L ≤ v i) (hw : p ⬝ᵥ v = 0) :
    ∀ i, v i ≤ L / ε := by
  have hsum : ∑ j, p j * (v j + L) = L := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
    change p ⬝ᵥ v + L = L
    rw [hw, zero_add]
  intro i
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * (v j + L) :=
    fun j _ => mul_nonneg (hp.1 j) (by linarith [hlower j])
  have hi := Finset.single_le_sum hnon (Finset.mem_univ i)
  rw [hsum] at hi
  have hf := mul_le_mul_of_nonneg_right (hfloor i) (show 0 ≤ v i + L by
    linarith [hlower i])
  apply (le_div_iff₀ hε).mpr
  nlinarith [mul_nonneg hε.le hL]

/-- The truncated product map retains the auctioneer's closed-simplex coordinate. -/
def trimmedProductMap {k : ℕ} (ε : ℝ) (Z : (Fin k → ℝ) → Set (Fin k → ℝ))
    (s : (Fin k → ℝ) × (Fin k → ℝ)) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  auctioneerPrices s.2 ×ˢ Z (trimmedPrice ε s.1)

/-- At every positive truncation there is an excess demand whose maximizing residual
price generates its own actual price; all Kakutani hypotheses follow from the primitives. -/
theorem trimmed_excessDemand_fixedPoint {k : ℕ} (hk : 0 < k) {ε L : ℝ}
    (hε : 0 < ε) (hkε : k * ε < 1) (hL : 0 ≤ L)
    {Z : (Fin k → ℝ) → Set (Fin k → ℝ)}
    (hu : UpperSemicontinuousCorrespondence (openPriceSimplex k) Z)
    (hne : ∀ p ∈ openPriceSimplex k, (Z p).Nonempty)
    (hv : ∀ p ∈ openPriceSimplex k, Convex ℝ (Z p))
    (hw : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, p ⬝ᵥ v = 0)
    (hlower : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, ∀ i, -L ≤ v i) :
    ∃ q v, q ∈ auctioneerPrices v ∧ v ∈ Z (trimmedPrice ε q) := by
  let B : Set (Fin k → ℝ) := Set.Icc (fun _ => -L) (fun _ => L / ε)
  let S := priceSimplex k ×ˢ B
  have hBc : IsCompact B := isCompact_Icc
  have hBv : Convex ℝ B := convex_Icc _ _
  have hBne : B.Nonempty := ⟨0, fun _ => by simpa using neg_nonpos.mpr hL,
    fun _ => by simpa using div_nonneg hL hε.le⟩
  have hSc : IsCompact S := (priceSimplex_isCompact k).prod hBc
  have hSv : Convex ℝ S := (priceSimplex_convex k).prod hBv
  have hSne : S.Nonempty := (priceSimplex_nonempty hk).prod hBne
  have ht : ∀ q ∈ priceSimplex k, trimmedPrice ε q ∈ openPriceSimplex k :=
    fun q hq => (trimmedPrice_mem hε hkε hq).1
  have hc : Continuous (trimmedPrice (k := k) ε) := by unfold trimmedPrice; fun_prop
  have hZB : ∀ q ∈ priceSimplex k, Z (trimmedPrice ε q) ⊆ B := by
    intro q hq v hv
    have hp := ht q hq
    exact ⟨hlower _ hp v hv, excessDemand_upper_of_price_floor
      ⟨fun i => (hp.1 i).le, hp.2⟩ hε hL (trimmedPrice_mem hε hkε hq).2
      (hlower _ hp v hv) (hw _ hp v hv)⟩
  have hgraph : IsClosed (FixedPoint.graphOn S (trimmedProductMap ε Z)) := by
    refine IsSeqClosed.isClosed fun s a hs ha => ?_
    have hin : a.1 ∈ S := hSc.isClosed.mem_of_tendsto ((continuous_fst.tendsto a).comp ha)
      (Eventually.of_forall fun n => (hs n).1)
    have hprice : a.2.1 ∈ auctioneerPrices a.1.2 := by
      have hproj : Continuous (fun w : ((Fin k → ℝ) × (Fin k → ℝ)) ×
          ((Fin k → ℝ) × (Fin k → ℝ)) => (w.1.2, w.2.1)) := by fun_prop
      exact (auctioneerPrices_closedGraph k).mem_of_tendsto ((hproj.tendsto a).comp ha)
        (Eventually.of_forall fun n => (hs n).2.1)
    have hpp := (hc.tendsto a.1.1).comp
      (((continuous_fst.comp continuous_fst).tendsto a).comp ha)
    have hvv : Tendsto (fun n => (s n).2.2) atTop (𝓝 a.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto a).comp ha
    exact ⟨hin, hprice, hu _ _ _ _ (fun n => ht _ (hs n).1.1) (ht _ hin.1)
      (fun n => (hs n).2.2) hpp hvv⟩
  obtain ⟨s, hs, hfix⟩ := FixedPoint.kakutani (F := trimmedProductMap ε Z) hSc hSv hSne
    (fun s hs => (auctioneerPrices_nonempty hk s.2).prod (hne _ (ht _ hs.1)))
    (fun s hs => (auctioneerPrices_convex s.2).prod (hv _ (ht _ hs.1)))
    (fun s hs y hy => ⟨hy.1.1, hZB s.1 hs.1 hy.2⟩) hgraph
  exact ⟨s.1, s.2, hfix⟩

/-- For sufficiently small price floors, fixed points have a common demand bound,
independent of the truncation. This strengthens the bound used in the book's limit step. -/
theorem trimmed_fixedPoint_bound {k : ℕ} {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hkε : k * ε ≤ 1 / 2) {q v : Fin k → ℝ} (hq : q ∈ auctioneerPrices v)
    (hlower : ∀ i, -L ≤ v i) (hw : trimmedPrice ε q ⬝ᵥ v = 0) :
    ∀ i, v i ≤ L := by
  have hsum : -(k : ℝ) * L ≤ ∑ i, v i := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlower i)
  rw [trimmedPrice_value] at hw
  have hm := mul_le_mul_of_nonneg_left hsum hε
  have hhalf : (k : ℝ) * ε * L ≤ (1 - k * ε) * L := by nlinarith
  have hval : (1 - k * ε) * (q ⬝ᵥ v) ≤ (1 - k * ε) * L := by nlinarith
  have hv : q ⬝ᵥ v ≤ L := (mul_le_mul_iff_right₀ (by linarith : 0 < 1 - k * ε)).mp hval
  exact fun i => (coordinate_le_auctioneer_value hq i).trans hv

/-- Euclidean length of a commodity vector through its canonical `ℓ²` realization. -/
noncomputable def euclideanBundleNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ‖(PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm v‖

/-- Euclidean length is continuous for the standard finite-coordinate topology. -/
theorem euclideanBundleNorm_continuous (k : ℕ) :
    Continuous (euclideanBundleNorm (k := k)) :=
  (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous.norm

/-- Each coordinate's absolute value is bounded by the Euclidean length. -/
theorem coordinate_abs_le_euclideanBundleNorm {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    |v i| ≤ euclideanBundleNorm v := by
  exact PiLp.norm_apply_le ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm v) i

/-- The boundary hypothesis of Proposition 14.12, quantified over every selection of
excess demands along every interior-price sequence with a nonpositive-coordinate limit. -/
def ExcessDemandBoundaryDivergence {k : ℕ}
    (Z : (Fin k → ℝ) → Set (Fin k → ℝ)) : Prop :=
  ∀ (p v : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
    (∀ n, p n ∈ openPriceSimplex k) → (∀ n, v n ∈ Z (p n)) →
    Tendsto p atTop (𝓝 p₀) → (¬ ∀ i, 0 < p₀ i) →
    Tendsto (fun n => euclideanBundleNorm (v n)) atTop atTop

/-- Proposition 14.12: a nonempty convex upper-semicontinuous excess-demand correspondence
on the open simplex, with Walras' law, a uniform lower bound and boundary divergence,
has zero excess demand at an interior price. No equilibrium or bounded selection is assumed. -/
theorem proposition_14_12 {k : ℕ} (hk : 0 < k)
    {Z : (Fin k → ℝ) → Set (Fin k → ℝ)}
    (hu : UpperSemicontinuousCorrespondence (openPriceSimplex k) Z)
    (hne : ∀ p ∈ openPriceSimplex k, (Z p).Nonempty)
    (hv : ∀ p ∈ openPriceSimplex k, Convex ℝ (Z p))
    (hw : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, p ⬝ᵥ v = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, ∀ i, B ≤ v i)
    (hboundary : ExcessDemandBoundaryDivergence Z) :
    ∃ p ∈ openPriceSimplex k, (0 : Fin k → ℝ) ∈ Z p := by
  obtain ⟨B, hB⟩ := hb
  let L : ℝ := max (-B) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hlower : ∀ p ∈ openPriceSimplex k, ∀ v ∈ Z p, ∀ i, -L ≤ v i := by
    intro p hp v hv i
    have hBL : -B ≤ L := le_max_left _ _
    linarith [hB p hp v hv i]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let ε : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) * (1 / (2 * k))
  have hεpos : ∀ n, 0 < ε n := fun n =>
    mul_pos (one_div_pos.mpr (by positivity)) (one_div_pos.mpr (by positivity))
  have hεhalf : ∀ n, k * ε n ≤ 1 / 2 := by
    intro n
    have heq : k * ε n = (1 / ((n : ℝ) + 1)) / 2 := by
      dsimp [ε]
      field_simp
    rw [heq]
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / (2 * (k : ℝ)))
  have hex : ∀ n, ∃ q v, q ∈ auctioneerPrices v ∧ v ∈ Z (trimmedPrice (ε n) q) :=
    fun n => trimmed_excessDemand_fixedPoint hk (hεpos n) (by linarith [hεhalf n])
      hL hu hne hv hw hlower
  choose q v hq hv using hex
  have hp : ∀ n, trimmedPrice (ε n) (q n) ∈ openPriceSimplex k := fun n =>
    (trimmedPrice_mem (hεpos n) (by linarith [hεhalf n]) (hq n).1).1
  have hvbounds : ∀ n, v n ∈ Set.Icc (fun _ => -L) (fun _ => L) := by
    intro n
    exact ⟨hlower _ (hp n) _ (hv n), trimmed_fixedPoint_bound (hεpos n).le hL
      (hεhalf n) (hq n) (hlower _ (hp n) _ (hv n)) (hw _ (hp n) _ (hv n))⟩
  have hcompact := (priceSimplex_isCompact k).prod
    (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin k => -L) (fun _ => L)))
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n => show (q n, v n) ∈ priceSimplex k ×ˢ
      Set.Icc (fun _ => -L) (fun _ => L) from ⟨(hq n).1, hvbounds n⟩)
  have hqlim : Tendsto (fun n => q (φ n)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hlim
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hlim
  have hplim : Tendsto (fun n => trimmedPrice (ε (φ n)) (q (φ n))) atTop (𝓝 a.1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he := hεlim.comp hφ.tendsto_atTop
    have hi := ((continuous_apply i).tendsto a.1).comp hqlim
    have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hck : Tendsto (fun _ : ℕ => (k : ℝ)) atTop (𝓝 (k : ℝ)) := tendsto_const_nhds
    simpa only [trimmedPrice, Function.comp_apply, mul_zero, sub_zero, one_mul, zero_add] using
      he.add ((hc1.sub (hck.mul he)).mul hi)
  have hapos : ∀ i, 0 < a.1 i := by
    by_contra hn
    have hdiv := hboundary _ _ a.1 (fun n => hp (φ n)) (fun n => hv (φ n)) hplim hn
    exact not_tendsto_atTop_of_tendsto_nhds
      ((euclideanBundleNorm_continuous k).tendsto a.2 |>.comp hvlim) hdiv
  have haopen : a.1 ∈ openPriceSimplex k := ⟨hapos, ha.1.2⟩
  have hmem : a.2 ∈ Z a.1 := hu _ _ _ _ (fun n => hp (φ n)) haopen
    (fun n => hv (φ n)) hplim hvlim
  have hamax : a.1 ∈ auctioneerPrices a.2 := by
    exact (auctioneerPrices_closedGraph k).mem_of_tendsto (hvlim.prodMk_nhds hqlim)
      (Eventually.of_forall fun n => hq (φ n))
  have hwzero := hw _ haopen _ hmem
  have hnon : ∀ i, a.2 i ≤ 0 := fun i => by
    simpa only [hwzero] using coordinate_le_auctioneer_value hamax i
  have hzero := nonpositive_excessDemand_eq_zero hapos hwzero hnon
  exact ⟨a.1, haopen, hzero ▸ hmem⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Function specialization and a nonvacuous boundary-divergence example

Kreps I, Proposition 14.12, pp. 349–351. Continuous excess-demand functions are the
singleton-valued case. The ratio function `qᵢ/pᵢ - 1`, for any fixed interior price `q`,
satisfies every assumption in every positive commodity dimension and vanishes exactly at `q`.
This verifies consistency of the hypotheses; it does not assert an economic realization.
The separate price correspondence specifically requested in Problem 14.9 is not used here.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- A continuous function has an upper-semicontinuous singleton correspondence on its domain. -/
theorem continuousOn_singleton_upper {k : ℕ} {S : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ} (hc : ContinuousOn z S) :
    UpperSemicontinuousCorrespondence S (fun p => {z p}) := by
  intro xs ys x y hxs hx hys hxl hyl
  have heq : ys = fun n => z (xs n) := funext fun n => Set.mem_singleton_iff.mp (hys n)
  rw [heq] at hyl
  have hz := (hc x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxl, Eventually.of_forall hxs⟩)
  exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hyl hz)

/-- The continuous-function specialization of Proposition 14.12. This conclusion also
appears in Problem 14.9, whose requested alternative map is a separate construction. -/
theorem interior_excessDemand_function_exists {k : ℕ} (hk : 0 < k)
    {z : (Fin k → ℝ) → Fin k → ℝ}
    (hc : ContinuousOn z (openPriceSimplex k))
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ i, B ≤ z p i)
    (hd : ∀ (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
      (∀ n, p n ∈ openPriceSimplex k) → Tendsto p atTop (𝓝 p₀) →
      (¬ ∀ i, 0 < p₀ i) → Tendsto (fun n => euclideanBundleNorm (z (p n))) atTop atTop) :
    ∃ p ∈ openPriceSimplex k, z p = 0 := by
  have hb' : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ v ∈ ({z p} : Set _), ∀ i, B ≤ v i := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun p hp v hv => Set.mem_singleton_iff.mp hv ▸ hB p hp⟩
  have hd' : ExcessDemandBoundaryDivergence (fun p => {z p}) := by
    intro p v p₀ hp hv hlim hn
    have heq : v = fun n => z (p n) := funext fun n => Set.mem_singleton_iff.mp (hv n)
    rw [heq]
    exact hd p p₀ hp hlim hn
  obtain ⟨p, hp, hz⟩ := proposition_14_12 hk (continuousOn_singleton_upper hc)
    (fun p _ => Set.singleton_nonempty (z p)) (fun p _ => convex_singleton (z p))
    (fun p hp v hv => Set.mem_singleton_iff.mp hv ▸ hw p hp) hb' hd'
  exact ⟨p, hp, (Set.mem_singleton_iff.mp hz).symm⟩

/-- A family with a prescribed unique interior equilibrium and divergence at the boundary. -/
noncomputable def ratioExcessDemand {k : ℕ} (q p : Fin k → ℝ) : Fin k → ℝ :=
  fun i => q i / p i - 1

/-- Equal positive prices give an explicit interior target in every positive dimension. -/
theorem uniformPrice_mem {k : ℕ} (hk : 0 < k) :
    (fun _ : Fin k => (1 : ℝ) / k) ∈ openPriceSimplex k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun _ => div_pos zero_lt_one hkpos, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Ratio excess demand is continuous on the full open simplex. -/
theorem ratioExcessDemand_continuous {k : ℕ} (q : Fin k → ℝ) :
    ContinuousOn (ratioExcessDemand q) (openPriceSimplex k) := by
  apply continuousOn_pi.mpr
  intro i
  exact (continuousOn_const.div (continuous_apply i).continuousOn
    (fun p hp => (hp.1 i).ne')).sub continuousOn_const

/-- The ratio function satisfies Walras' law exactly at normalized prices. -/
theorem ratioExcessDemand_walras {k : ℕ} {q p : Fin k → ℝ}
    (hq : q ∈ priceSimplex k) (hp : p ∈ openPriceSimplex k) :
    p ⬝ᵥ ratioExcessDemand q p = 0 := by
  have heq : ∀ i, p i * ratioExcessDemand q p i = q i - p i := by
    intro i
    unfold ratioExcessDemand
    field_simp [(hp.1 i).ne']
  simp only [dotProduct, heq, Finset.sum_sub_distrib, hq.2, hp.2, sub_self]

/-- The coordinate lower bound is uniform over the entire open simplex. -/
theorem ratioExcessDemand_lower {k : ℕ} {q p : Fin k → ℝ}
    (hq : q ∈ priceSimplex k) (hp : p ∈ openPriceSimplex k) (i : Fin k) :
    -1 ≤ ratioExcessDemand q p i := by
  have h := div_nonneg (hq.1 i) (hp.1 i).le
  dsimp [ratioExcessDemand]
  linarith

/-- Every approach to a boundary price makes the ratio function's norm diverge. -/
theorem ratioExcessDemand_boundary {k : ℕ} {q : Fin k → ℝ}
    (hq : q ∈ openPriceSimplex k) (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ)
    (hp : ∀ n, p n ∈ openPriceSimplex k) (hlim : Tendsto p atTop (𝓝 p₀))
    (hn : ¬ ∀ i, 0 < p₀ i) :
    Tendsto (fun n => euclideanBundleNorm (ratioExcessDemand q (p n))) atTop atTop := by
  obtain ⟨i, hi⟩ : ∃ i, p₀ i ≤ 0 := by simpa only [not_forall, not_lt] using hn
  have hp₀ : p₀ ∈ priceSimplex k := (priceSimplex_isClosed k).mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨fun j => (hp n).1 j |>.le, (hp n).2⟩)
  have hz : p₀ i = 0 := le_antisymm hi (hp₀.1 i)
  have hilim : Tendsto (fun n => p n i) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hz, Function.comp_def] using ((continuous_apply i).tendsto p₀).comp hlim
  have hright : Tendsto (fun n => p n i) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hilim, Eventually.of_forall fun n => (hp n).1 i⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hright
  have hdiv := Filter.Tendsto.const_mul_atTop (hq.1 i) hinv
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [tendsto_atTop.mp hdiv (M + 1)] with n hn
  simp only [Function.comp_apply] at hn
  have hle : ratioExcessDemand q (p n) i ≤ euclideanBundleNorm (ratioExcessDemand q (p n)) :=
    (le_abs_self _).trans (coordinate_abs_le_euclideanBundleNorm _ i)
  dsimp [ratioExcessDemand] at hle
  rw [div_eq_mul_inv] at hle
  linarith

/-- The ratio construction has exactly the chosen price as its zero on the open simplex. -/
theorem ratioExcessDemand_zero_iff {k : ℕ} {q p : Fin k → ℝ}
    (hp : p ∈ openPriceSimplex k) : ratioExcessDemand q p = 0 ↔ p = q := by
  constructor
  · intro hz
    ext i
    have hi := congrFun hz i
    change q i / p i - 1 = 0 at hi
    exact ((div_eq_one_iff_eq (hp.1 i).ne').mp (by linarith)).symm
  · rintro rfl
    ext i
    simp [ratioExcessDemand, (hp.1 i).ne']

/-- Every interior target price supplies a full nonvacuous instance of Proposition 14.12. -/
theorem ratioExcessDemand_existence {k : ℕ} (hk : 0 < k) {q : Fin k → ℝ}
    (hq : q ∈ openPriceSimplex k) :
    ∃ p ∈ openPriceSimplex k, ratioExcessDemand q p = 0 := by
  have hqc : q ∈ priceSimplex k := ⟨fun i => (hq.1 i).le, hq.2⟩
  exact interior_excessDemand_function_exists hk (ratioExcessDemand_continuous q)
    (fun p hp => ratioExcessDemand_walras hqc hp)
    ⟨-1, fun p hp i => ratioExcessDemand_lower hqc hp i⟩ (ratioExcessDemand_boundary hq)

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal boundary price correspondence

Kreps I, Problem 14.9, pp. 356–357. In the interior, new prices put positive weight
only on greatest excess demands. On the boundary, positive weight is restricted to
goods with zero current price. The boundary-divergence condition makes this precise
piecewise correspondence upper semicontinuous; Kakutani produces an interior zero.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- Boundary prices put positive weight only on currently free goods. -/
def zeroPriceSupport {k : ℕ} (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {q | q ∈ priceSimplex k ∧ ∀ i, 0 < q i → p i = 0}

/-- The exact two-branch price correspondence specified in Problem 14.9. -/
noncomputable def boundaryPriceMap {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Set (Fin k → ℝ) := by
  classical
  exact if p ∈ openPriceSimplex k then auctioneerPrices (z p) else zeroPriceSupport p

/-- The map's values always consist of normalized nonnegative prices. -/
theorem boundaryPriceMap_subset {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : boundaryPriceMap z p ⊆ priceSimplex k := by
  intro q hq
  unfold boundaryPriceMap at hq
  split_ifs at hq <;> exact hq.1

/-- Boundary support is convex, including mixtures whose weights are zero. -/
theorem zeroPriceSupport_convex {k : ℕ} (p : Fin k → ℝ) :
    Convex ℝ (zeroPriceSupport p) := by
  intro q hq r hr a b ha hb hab
  refine ⟨priceSimplex_convex k hq.1 hr.1 ha hb hab, fun i hi => ?_⟩
  by_contra hn
  have hqi : q i = 0 := le_antisymm (le_of_not_gt fun h => hn (hq.2 i h)) (hq.1.1 i)
  have hri : r i = 0 := le_antisymm (le_of_not_gt fun h => hn (hr.2 i h)) (hr.1.1 i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqi, hri, mul_zero, add_zero,
    lt_self_iff_false] at hi

/-- A boundary price has a zero coordinate, which supplies a vertex in its support set. -/
theorem zeroPriceSupport_nonempty {k : ℕ} {p : Fin k → ℝ}
    (hp : p ∈ priceSimplex k) (hn : p ∉ openPriceSimplex k) :
    (zeroPriceSupport p).Nonempty := by
  have hnpos : ¬ ∀ i, 0 < p i := fun h => hn ⟨h, hp.2⟩
  obtain ⟨i, hi⟩ : ∃ i, p i ≤ 0 := by simpa only [not_forall, not_lt] using hnpos
  have hz : p i = 0 := le_antisymm hi (hp.1 i)
  refine ⟨Pi.single i 1, priceSimplex_vertex i, fun j hj => ?_⟩
  by_cases hji : j = i
  · simpa only [hji] using hz
  · simp [hji] at hj

/-- The exact price map is nonempty-valued on the closed simplex. -/
theorem boundaryPriceMap_nonempty {k : ℕ} (hk : 0 < k)
    (z : (Fin k → ℝ) → Fin k → ℝ) {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) :
    (boundaryPriceMap z p).Nonempty := by
  unfold boundaryPriceMap
  split_ifs with h
  · exact auctioneerPrices_nonempty hk _
  · exact zeroPriceSupport_nonempty hp h

/-- The exact price map is convex-valued. -/
theorem boundaryPriceMap_convex {k : ℕ} (z : (Fin k → ℝ) → Fin k → ℝ)
    (p : Fin k → ℝ) : Convex ℝ (boundaryPriceMap z p) := by
  unfold boundaryPriceMap
  split_ifs
  · exact auctioneerPrices_convex _
  · exact zeroPriceSupport_convex _

/-- Only the coordinate whose price stays positive is needed for this demand bound. -/
theorem excessDemand_coordinate_bound {k : ℕ} {p v : Fin k → ℝ} {δ L : ℝ}
    (hp : p ∈ priceSimplex k) (hδ : 0 < δ) (hL : 0 ≤ L) (i : Fin k)
    (hpi : δ ≤ p i) (hlower : ∀ j, -L ≤ v j) (hw : p ⬝ᵥ v = 0) :
    v i ≤ L / δ := by
  have hsum : ∑ j, p j * (v j + L) = L := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
    change p ⬝ᵥ v + L = L
    rw [hw, zero_add]
  have hnon : ∀ j ∈ Finset.univ, 0 ≤ p j * (v j + L) :=
    fun j _ => mul_nonneg (hp.1 j) (by linarith [hlower j])
  have hi := Finset.single_le_sum hnon (Finset.mem_univ i)
  rw [hsum] at hi
  have hf := mul_le_mul_of_nonneg_right hpi (show 0 ≤ v i + L by linarith [hlower i])
  apply (le_div_iff₀ hδ).mpr
  nlinarith [mul_nonneg hδ.le hL]

/-- Upper semicontinuity of the literal map: positive limiting current prices cannot
receive positive new weight at a boundary limit, because that would bound every demand. -/
theorem boundaryPriceMap_upper {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hc : ContinuousOn z (openPriceSimplex k))
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ i, B ≤ z p i)
    (hd : ∀ (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
      (∀ n, p n ∈ openPriceSimplex k) → Tendsto p atTop (𝓝 p₀) →
      (¬ ∀ i, 0 < p₀ i) → Tendsto (fun n => euclideanBundleNorm (z (p n))) atTop atTop) :
    UpperSemicontinuousCorrespondence (priceSimplex k) (boundaryPriceMap z) := by
  intro p q p₀ q₀ hp hp₀ hq hplim hqlim
  have hq₀ : q₀ ∈ priceSimplex k := (priceSimplex_isClosed k).mem_of_tendsto hqlim
    (Eventually.of_forall fun n => boundaryPriceMap_subset z _ (hq n))
  by_cases hopen : p₀ ∈ openPriceSimplex k
  · have hevent : ∀ᶠ n in atTop, p n ∈ openPriceSimplex k := by
      have hpos : ∀ i, ∀ᶠ n in atTop, 0 < p n i := fun i =>
        (((continuous_apply i).tendsto p₀).comp hplim).eventually
          (eventually_gt_nhds (hopen.1 i))
      filter_upwards [Filter.eventually_all.mpr hpos] with n hn
      exact ⟨hn, (hp n).2⟩
    have hzlim := (hc p₀ hopen).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hplim, hevent⟩)
    have hmax : q₀ ∈ auctioneerPrices (z p₀) :=
      (auctioneerPrices_closedGraph k).mem_of_tendsto (hzlim.prodMk_nhds hqlim) (by
        filter_upwards [hevent] with n hn
        simpa only [boundaryPriceMap, ite_eq_left hn, Function.comp_apply] using hq n)
    simpa only [boundaryPriceMap, ite_eq_left hopen] using hmax
  · simp only [boundaryPriceMap, ite_eq_right hopen]
    refine ⟨hq₀, fun i hqi => ?_⟩
    by_contra hpi
    have hpipos : 0 < p₀ i := lt_of_le_of_ne (hp₀.1 i) (Ne.symm hpi)
    let δ := p₀ i / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδp : δ < p₀ i := by dsimp [δ]; linarith
    have hpevent : ∀ᶠ n in atTop, δ < p n i :=
      (((continuous_apply i).tendsto p₀).comp hplim).eventually (eventually_gt_nhds hδp)
    have hqevent : ∀ᶠ n in atTop, 0 < q n i :=
      (((continuous_apply i).tendsto q₀).comp hqlim).eventually (eventually_gt_nhds hqi)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpevent.and hqevent)
    have htail : ∀ n, δ < p (n + N) i ∧ 0 < q (n + N) i :=
      fun n => hN (n + N) (Nat.le_add_left _ _)
    have htailopen : ∀ n, p (n + N) ∈ openPriceSimplex k := by
      intro n
      by_contra hn
      have hzero : p (n + N) i = 0 := by
        have hsupport : q (n + N) ∈ zeroPriceSupport (p (n + N)) := by
          simpa only [boundaryPriceMap, ite_eq_right hn] using hq (n + N)
        exact hsupport.2 i (htail n).2
      linarith [(htail n).1]
    have htailmax : ∀ n, q (n + N) ∈ auctioneerPrices (z (p (n + N))) := by
      intro n
      simpa only [boundaryPriceMap, ite_eq_left (htailopen n)] using hq (n + N)
    obtain ⟨B, hB⟩ := hb
    let L : ℝ := max (-B) 0
    have hL : 0 ≤ L := le_max_right _ _
    have hlower : ∀ n j, -L ≤ z (p (n + N)) j := by
      intro n j
      have hBL : -B ≤ L := le_max_left _ _
      linarith [hB _ (htailopen n) j]
    have hupper : ∀ n j, z (p (n + N)) j ≤ L / δ := by
      intro n j
      have hj := (auctioneerPrices_iff_maximal_support.mp (htailmax n)).2 i (htail n).2 j
      exact hj.trans (excessDemand_coordinate_bound (hp (n + N)) hδ hL i
        (htail n).1.le (hlower n) (hw _ (htailopen n)))
    let K : Set (Fin k → ℝ) := Set.Icc (fun _ => -L) (fun _ => L / δ)
    have hKne : K.Nonempty := ⟨0, fun _ => by simpa using neg_nonpos.mpr hL,
      fun _ => by simpa using div_nonneg hL hδ.le⟩
    obtain ⟨v, _, hmax⟩ := (isCompact_Icc : IsCompact K).exists_isMaxOn hKne
      (euclideanBundleNorm_continuous k).continuousOn
    have hbounded : ∀ n, euclideanBundleNorm (z (p (n + N))) ≤ euclideanBundleNorm v :=
      fun n => hmax ⟨hlower n, hupper n⟩
    have hnotpos : ¬ ∀ j, 0 < p₀ j := fun hj => hopen ⟨hj, hp₀.2⟩
    have hdiv := hd (fun n => p (n + N)) p₀ htailopen
      (hplim.comp (tendsto_add_atTop_nat N)) hnotpos
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hdiv (euclideanBundleNorm v + 1)).exists
    linarith [hbounded n]

/-- Every fixed point of the literal map is interior and has zero excess demand. -/
theorem boundaryPriceMap_fixedPoint {k : ℕ} {z : (Fin k → ℝ) → Fin k → ℝ}
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) (hfix : p ∈ boundaryPriceMap z p) :
    p ∈ openPriceSimplex k ∧ z p = 0 := by
  have hopen : p ∈ openPriceSimplex k := by
    by_contra hn
    have hs : p ∈ zeroPriceSupport p := by
      simpa only [boundaryPriceMap, ite_eq_right hn] using hfix
    have hz : ∀ i, p i = 0 := fun i =>
      le_antisymm (le_of_not_gt fun hi => (ne_of_gt hi) (hs.2 i hi)) (hp.1 i)
    have hsum := hp.2
    simp only [hz, Finset.sum_const_zero] at hsum
    norm_num at hsum
  have hm : p ∈ auctioneerPrices (z p) := by
    simpa only [boundaryPriceMap, ite_eq_left hopen] using hfix
  refine ⟨hopen, nonpositive_excessDemand_eq_zero hopen.1 (hw p hopen) (fun i => ?_)⟩
  simpa only [hw p hopen] using coordinate_le_auctioneer_value hm i

/-- Problem 14.9: Kakutani applied to the specified interior/boundary price map gives
an interior zero of excess demand, with all map properties derived above. -/
theorem problem_14_9 {k : ℕ} (hk : 0 < k) {z : (Fin k → ℝ) → Fin k → ℝ}
    (hc : ContinuousOn z (openPriceSimplex k))
    (hw : ∀ p ∈ openPriceSimplex k, p ⬝ᵥ z p = 0)
    (hb : ∃ B : ℝ, ∀ p ∈ openPriceSimplex k, ∀ i, B ≤ z p i)
    (hd : ∀ (p : ℕ → Fin k → ℝ) (p₀ : Fin k → ℝ),
      (∀ n, p n ∈ openPriceSimplex k) → Tendsto p atTop (𝓝 p₀) →
      (¬ ∀ i, 0 < p₀ i) → Tendsto (fun n => euclideanBundleNorm (z (p n))) atTop atTop) :
    ∃ p ∈ openPriceSimplex k, z p = 0 := by
  obtain ⟨p, hp, hfix⟩ := proposition_A8_3 (priceSimplex_nonempty hk)
    (priceSimplex_isCompact k) (priceSimplex_convex k) (boundaryPriceMap_upper hc hw hb hd)
    (fun p hp => boundaryPriceMap_nonempty hk z hp) (fun p _ => boundaryPriceMap_convex z p)
    (fun p _ => boundaryPriceMap_subset z p)
  exact ⟨p, boundaryPriceMap_fixedPoint hw hp hfix⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Normalization alone does not repair Proposition 14.14

Kreps I, p. 354 and Problem 14.11. Endowments in the source are nonnegative, so
wealth can vanish at a nonzero normalized price. One consumer values only the second
of two goods and owns `(0,1)`. Positive normalized second prices support her endowment;
their limit `(1,0)` makes her desirable good free and destroys optimality.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A two-good pure-exchange family with continuous utility equal to the second coordinate. -/
def secondGoodEconomy (e : Fin 2 → ℝ) (he : 0 ≤ e) : Economy Unit Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ x => x 1
  endowment := fun _ => e
  endowment_mem := fun _ => he
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The source's utility continuity assumption holds on the entire commodity space. -/
theorem secondGood_utility_continuous (e : Fin 2 → ℝ) (he : 0 ≤ e) :
    Continuous ((secondGoodEconomy e he).utility ()) := continuous_apply 1

/-- Increasing the second good strictly improves utility throughout the orthant. -/
theorem secondGood_desirable (e : Fin 2 → ℝ) (he : 0 ≤ e) :
    StrictlyDesirableGood ((secondGoodEconomy e he).consumption ())
      ((secondGoodEconomy e he).utility ()) 1 := by
  intro y hy t ht
  constructor
  · intro j
    change 0 ≤ y j + t * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht.le (by by_cases hj : j = 1 <;> simp [hj]))
  · change y 1 < y 1 + t * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
    simpa using ht

/-- Every equilibrium in the family has nonnegative prices and a strictly positive
second price, so the source hypothesis holds for all endowments, including zero ones. -/
theorem secondGood_equilibrium_price_conditions (e : Fin 2 → ℝ) (he : 0 ≤ e) {p x z}
    (hW : WalrasianEquilibrium (secondGoodEconomy e he) p x z) :
    (∀ i, 0 ≤ p i) ∧ 0 < p 1 := by
  have hd := secondGood_desirable e he
  have hu : GloballyInsatiableOn ((secondGoodEconomy e he).consumption ())
      ((secondGoodEconomy e he).utility ()) := by
    intro y hy
    exact ⟨y + (1 : ℝ) • Pi.single 1 1, (hd y hy 1 zero_lt_one).1,
      (hd y hy 1 zero_lt_one).2⟩
  exact ⟨fun i => proposition_14_4d_consumer hW rfl hu
    (fun _ _ _ _ hle => hle 1) i, proposition_14_5_part1 hW hd⟩

/-- The literal fixed endowment used in the normalized counterexample. -/
def freeGoodEndowment : Fin 2 → ℝ := ![0, 1]

/-- This endowment is admissible in the source's nonnegative orthant. -/
theorem freeGoodEndowment_nonneg : 0 ≤ freeGoodEndowment := by
  intro i
  fin_cases i <;> norm_num [freeGoodEndowment]

/-- At any nonnegative first price and positive second price, keeping this endowment is optimal. -/
theorem secondGood_equilibrium {p : Fin 2 → ℝ} (hp₀ : 0 ≤ p 0) (hp₁ : 0 < p 1) :
    WalrasianEquilibrium (secondGoodEconomy freeGoodEndowment freeGoodEndowment_nonneg)
      p (fun _ => freeGoodEndowment) (fun f => nomatch f) := by
  constructor
  · exact fun _ => freeGoodEndowment_nonneg
  · intro h
    simp [wealth, secondGoodEconomy]
  · intro h y hy hb
    have hfirst : 0 ≤ p 0 * y 0 := mul_nonneg hp₀ (hy 0)
    simp only [wealth, secondGoodEconomy, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, dotProduct, Fin.sum_univ_two, freeGoodEndowment,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      mul_one, zero_add] at hb ⊢
    nlinarith
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro i
    simp [secondGoodEconomy]

/-- A normalized equilibrium price sequence with a nonzero boundary limit. -/
noncomputable def boundaryEquilibriumPrices (n : ℕ) : Fin 2 → ℝ :=
  ![1 - 1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1)]

/-- Every price of the sequence lies in the closed normalized simplex. -/
theorem boundaryEquilibriumPrices_mem (n : ℕ) :
    boundaryEquilibriumPrices n ∈ priceSimplex 2 := by
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  constructor
  · intro i
    fin_cases i
    · change 0 ≤ 1 - 1 / ((n : ℝ) + 1)
      linarith
    · change 0 ≤ 1 / ((n : ℝ) + 1)
      positivity
  · simp [boundaryEquilibriumPrices, Fin.sum_univ_two]

/-- The normalized price sequence supports the same allocation in the same economy. -/
theorem boundaryEquilibriumPrices_equilibrium (n : ℕ) :
    WalrasianEquilibrium (secondGoodEconomy freeGoodEndowment freeGoodEndowment_nonneg)
      (boundaryEquilibriumPrices n) (fun _ => freeGoodEndowment) (fun f => nomatch f) :=
  secondGood_equilibrium ((boundaryEquilibriumPrices_mem n).1 0) (by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity)

/-- The limit price is the nonzero normalized vector `(1,0)`. -/
theorem boundaryEquilibriumPrices_limit :
    Tendsto boundaryEquilibriumPrices atTop (𝓝 (![1, 0] : Fin 2 → ℝ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ))
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Even the normalized equilibrium-price set at fixed endowment and allocation is not closed. -/
theorem proposition_14_14_normalized_counterexample :
    ¬ IsClosed {p : Fin 2 → ℝ | p ∈ priceSimplex 2 ∧
      WalrasianEquilibrium (secondGoodEconomy freeGoodEndowment freeGoodEndowment_nonneg)
        p (fun _ => freeGoodEndowment) (fun f => nomatch f)} := by
  intro hc
  have hw := (hc.mem_of_tendsto boundaryEquilibriumPrices_limit
    (Eventually.of_forall fun n => ⟨boundaryEquilibriumPrices_mem n,
      boundaryEquilibriumPrices_equilibrium n⟩)).2
  have hpos := (secondGood_equilibrium_price_conditions _ _ hw).2
  norm_num at hpos

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Corrected continuity of the equilibrium correspondence

Kreps I, Proposition 14.14 and Problem 14.11, pp. 354, 357. Closed consumption and
production sets, continuous utility and strict budget feasibility at the limit give
the asserted sequential limit result. On the nonnegative orthant, positive limiting
wealth supplies strict feasibility. Normalization alone does not ensure this condition.

The companion-sequence proof generalizes this chapter's `linearBudget_companion` to
independently varying price and wealth sequences; the economic application allows
endowments and equilibrium production profits to vary simultaneously.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- Strict feasibility gives companion budgets when both prices and wealth vary. -/
theorem budgetSequence_companion {k : ℕ} {X : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ} {ws : ℕ → ℝ} {w : ℝ}
    (hplim : Tendsto ps atTop (𝓝 p)) (hwlim : Tendsto ws atTop (𝓝 w))
    {y : Fin k → ℝ} (hy : y ∈ X) (hbudget : p ⬝ᵥ y ≤ w)
    (hslater : ∃ x ∈ X, p ⬝ᵥ x < w) :
    ∃ ys : ℕ → Fin k → ℝ, (∀ᶠ n in atTop, ys n ∈ X ∧ ps n ⬝ᵥ ys n ≤ ws n) ∧
      Tendsto ys atTop (𝓝 y) := by
  obtain ⟨x, hx, hstrict⟩ := hslater
  have hcy : Tendsto (fun n => ps n ⬝ᵥ y) atTop (𝓝 (p ⬝ᵥ y)) :=
    ((show Continuous (fun q => q ⬝ᵥ y) by fun_prop).tendsto p).comp hplim
  have hcx : Tendsto (fun n => ps n ⬝ᵥ x) atTop (𝓝 (p ⬝ᵥ x)) :=
    ((show Continuous (fun q => q ⬝ᵥ x) by fun_prop).tendsto p).comp hplim
  rcases lt_or_eq_of_le hbudget with hylt | hyeq
  · refine ⟨fun _ => y, ?_, tendsto_const_nhds⟩
    have he := (hwlim.sub hcy).eventually (lt_mem_nhds (sub_pos.mpr hylt))
    exact he.mono fun n hn => ⟨hy, (sub_pos.mp hn).le⟩
  · let t : ℕ → ℝ := fun n => max 0 (ps n ⬝ᵥ y - ws n) / (ps n ⬝ᵥ y - ps n ⬝ᵥ x)
    have hden : 0 < p ⬝ᵥ y - p ⬝ᵥ x := by rw [hyeq]; exact sub_pos.mpr hstrict
    have htlim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have hn := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hcy.sub hwlim)
      have ht := hn.div (hcy.sub hcx) hden.ne'
      convert ht using 1
      simp only [hyeq, sub_self, max_self, zero_div]
    have hdpos := (hcy.sub hcx).eventually (lt_mem_nhds hden)
    have hxcheap := (hwlim.sub hcx).eventually (lt_mem_nhds (sub_pos.mpr hstrict))
    refine ⟨fun n => (1 - t n) • y + t n • x, ?_, ?_⟩
    · filter_upwards [hdpos, hxcheap] with n hnD hnC
      have ht0 : 0 ≤ t n := div_nonneg (le_max_left _ _) hnD.le
      have ht1 : t n ≤ 1 := (div_le_one hnD).mpr (max_le hnD.le (by linarith))
      have htprod : t n * (ps n ⬝ᵥ y - ps n ⬝ᵥ x) =
          max 0 (ps n ⬝ᵥ y - ws n) := div_mul_cancel₀ _ hnD.ne'
      refine ⟨hX hy hx (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      change (1 - t n) * (ps n ⬝ᵥ y) + t n * (ps n ⬝ᵥ x) ≤ ws n
      have hmax := le_max_right 0 (ps n ⬝ᵥ y - ws n)
      nlinarith
    · have h1 : Tendsto (fun n => (1 : ℝ) - t n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub htlim
      have h2 := (h1.smul (tendsto_const_nhds (x := y))).add
        (htlim.smul (tendsto_const_nhds (x := x)))
      simpa only [one_smul, zero_smul, add_zero] using h2

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Vary only household endowments, keeping consumers, firms and ownership shares fixed. -/
def withEndowment (E : Economy H F k) (e : H → Fin k → ℝ)
    (he : ∀ h, e h ∈ E.consumption h) : Economy H F k :=
  { E with endowment := e, endowment_mem := he }

/-- Wealth is continuous jointly in endowments, prices and production plans. -/
theorem wealth_endowment_tendsto (E : Economy H F k)
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hzlim : Tendsto zs atTop (𝓝 z)) (h : H) :
    Tendsto (fun n => wealth (withEndowment E (es n) (hes n)) (ps n) (zs n) h) atTop
      (𝓝 (wealth (withEndowment E e he) p z h)) := by
  change Tendsto (fun n => ps n ⬝ᵥ es n h + ∑ f, E.share h f * (ps n ⬝ᵥ zs n f)) atTop
    (𝓝 (p ⬝ᵥ e h + ∑ f, E.share h f * (p ⬝ᵥ z f)))
  have hc : Continuous (fun s : (H → Fin k → ℝ) × (Fin k → ℝ) × (F → Fin k → ℝ) =>
      s.2.1 ⬝ᵥ s.1 h + ∑ f, E.share h f * (s.2.1 ⬝ᵥ s.2.2 f)) := by fun_prop
  simpa only [Function.comp_def] using
    (hc.tendsto (e, p, z)).comp (helim.prodMk_nhds (hplim.prodMk_nhds hzlim))

/-- Corrected Proposition 14.14: equilibrium limits remain equilibria when each limiting
budget has a strictly affordable bundle. No compactness, nonsatiation or convexity of
preferences is required, and prices need not be normalized for this qualified statement. -/
theorem equilibrium_limit_of_strict_budget (E : Economy H F k)
    (hXc : ∀ h, IsClosed (E.consumption h)) (hXv : ∀ h, Convex ℝ (E.consumption h))
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hZc : ∀ f, IsClosed (E.production f))
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {xs : ℕ → H → Fin k → ℝ} {x : H → Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hxlim : Tendsto xs atTop (𝓝 x)) (hzlim : Tendsto zs atTop (𝓝 z))
    (hW : ∀ n, WalrasianEquilibrium (withEndowment E (es n) (hes n)) (ps n) (xs n) (zs n))
    (hstrict : ∀ h, ∃ y ∈ E.consumption h,
      p ⬝ᵥ y < wealth (withEndowment E e he) p z h) :
    WalrasianEquilibrium (withEndowment E e he) p x z := by
  have hxl : ∀ h, Tendsto (fun n => xs n h) atTop (𝓝 (x h)) :=
    fun h => ((continuous_apply h).tendsto x).comp hxlim
  have hzl : ∀ f, Tendsto (fun n => zs n f) atTop (𝓝 (z f)) :=
    fun f => ((continuous_apply f).tendsto z).comp hzlim
  have hxm : ∀ h, x h ∈ E.consumption h := fun h => (hXc h).mem_of_tendsto (hxl h)
    (Eventually.of_forall fun n => (hW n).consumption_mem h)
  have hwm := wealth_endowment_tendsto E hes he helim hplim hzlim
  have hdot : Continuous (fun s : (Fin k → ℝ) × (Fin k → ℝ) => s.1 ⬝ᵥ s.2) := by
    fun_prop
  constructor
  · exact hxm
  · intro h
    exact le_of_tendsto_of_tendsto ((hdot.tendsto (p, x h)).comp
      (hplim.prodMk_nhds (hxl h))) (hwm h)
      (Eventually.of_forall fun n => (hW n).budget h)
  · intro h y hy hb
    obtain ⟨ys, hys, hyslim⟩ := budgetSequence_companion (hXv h) hplim (hwm h) hy hb (hstrict h)
    have huys := (huc h y hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hyslim, hys.mono fun _ hn => hn.1⟩)
    have huxs := (huc h (x h) (hxm h)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxl h,
        Eventually.of_forall fun n => (hW n).consumption_mem h⟩)
    apply le_of_tendsto_of_tendsto huys huxs
    exact hys.mono fun n hn => (hW n).consumer_optimal h (ys n) hn.1 hn.2
  · intro f
    exact (hZc f).mem_of_tendsto (hzl f)
      (Eventually.of_forall fun n => (hW n).production_mem f)
  · intro f y hy
    have hleft := (hdot.tendsto (p, y)).comp (hplim.prodMk_nhds tendsto_const_nhds)
    have hright := (hdot.tendsto (p, z f)).comp (hplim.prodMk_nhds (hzl f))
    exact le_of_tendsto_of_tendsto hleft hright
      (Eventually.of_forall fun n => (hW n).firm_optimal f y hy)
  · intro i
    have hleft : Continuous (fun a : H → Fin k → ℝ => ∑ h, a h i) := by fun_prop
    have hright : Continuous (fun a : (H → Fin k → ℝ) × (F → Fin k → ℝ) =>
        (∑ h, a.1 h i) + ∑ f, a.2 f i) := by fun_prop
    exact le_of_tendsto_of_tendsto ((hleft.tendsto x).comp hxlim)
      ((hright.tendsto (e, z)).comp (helim.prodMk_nhds hzlim))
      (Eventually.of_forall fun n => (hW n).clearing i)

/-- On the source's orthant domains, positive limiting wealth supplies the missing
strict-feasibility condition and hence the corrected equilibrium-correspondence limit. -/
theorem proposition_14_14_positive_wealth (E : Economy H F k)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hZc : ∀ f, IsClosed (E.production f))
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {xs : ℕ → H → Fin k → ℝ} {x : H → Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hxlim : Tendsto xs atTop (𝓝 x)) (hzlim : Tendsto zs atTop (𝓝 z))
    (hW : ∀ n, WalrasianEquilibrium (withEndowment E (es n) (hes n)) (ps n) (xs n) (zs n))
    (hwealth : ∀ h, 0 < wealth (withEndowment E e he) p z h) :
    WalrasianEquilibrium (withEndowment E e he) p x z := by
  apply equilibrium_limit_of_strict_budget E
    (fun h => hX h ▸ isClosed_Ici) (fun h => hX h ▸ convex_Ici 0) huc hZc
    hes he helim hplim hxlim hzlim hW
  intro h
  exact ⟨0, hX h ▸ Set.self_mem_Ici, by simpa only [dotProduct_zero] using hwealth h⟩

/-- A primitive sufficient condition for the corrected limit result: strictly positive
limiting endowments and feasible zero production imply positive wealth at a nonzero
nonnegative limit price. Profit nonnegativity is derived from the equilibrium sequence. -/
theorem proposition_14_14_positive_endowments (E : Economy H F k)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hZc : ∀ f, IsClosed (E.production f)) (hZzero : ∀ f, (0 : Fin k → ℝ) ∈ E.production f)
    {es : ℕ → H → Fin k → ℝ} {e : H → Fin k → ℝ}
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ}
    {xs : ℕ → H → Fin k → ℝ} {x : H → Fin k → ℝ}
    {zs : ℕ → F → Fin k → ℝ} {z : F → Fin k → ℝ}
    (hes : ∀ n h, es n h ∈ E.consumption h) (he : ∀ h, e h ∈ E.consumption h)
    (helim : Tendsto es atTop (𝓝 e)) (hplim : Tendsto ps atTop (𝓝 p))
    (hxlim : Tendsto xs atTop (𝓝 x)) (hzlim : Tendsto zs atTop (𝓝 z))
    (hW : ∀ n, WalrasianEquilibrium (withEndowment E (es n) (hes n)) (ps n) (xs n) (zs n))
    (hepos : ∀ h i, 0 < e h i) (hpnonneg : ∀ i, 0 ≤ p i) (hpne : p ≠ 0) :
    WalrasianEquilibrium (withEndowment E e he) p x z := by
  apply proposition_14_14_positive_wealth E hX huc hZc hes he helim hplim hxlim hzlim hW
  intro h
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra hn
    push Not at hn
    exact hpne (funext fun i => le_antisymm (hn i) (hpnonneg i))
  have hendowment : 0 < p ⬝ᵥ e h := Finset.sum_pos'
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hpnonneg j) (hepos h j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hepos h i)⟩
  have hprofits : ∀ f, 0 ≤ p ⬝ᵥ z f := by
    intro f
    have hc : Continuous (fun s : (Fin k → ℝ) × (F → Fin k → ℝ) => s.1 ⬝ᵥ s.2 f) := by
      fun_prop
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hc.tendsto (p, z)).comp (hplim.prodMk_nhds hzlim))
    exact Eventually.of_forall fun n => by
      change 0 ≤ ps n ⬝ᵥ zs n f
      simpa only [dotProduct_zero] using (hW n).firm_optimal f 0 (hZzero f)
  exact add_pos_of_pos_of_nonneg hendowment (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (hprofits f))

/-- With a continuous excess-demand function, the set of its zeros is closed relative
to its domain, including the open simplex used in the chapter's equilibrium-set discussion. -/
theorem excessDemand_zero_set_closed {k : ℕ} {S : Set (Fin k → ℝ)}
    {z : (Fin k → ℝ) → Fin k → ℝ} (hc : ContinuousOn z S) :
    IsClosed {p : S | z p = 0} :=
  isClosed_eq hc.domRestrict continuous_const

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence with bounded aggregate resources

Kreps I, Proposition 14.10, pp. 345–346. Closedness of consumption sets is explicit:
it is needed for compactness of the bounded auxiliary economy and is absent from
the literal printed statement. The corrected theorem truncates consumers and firms,
uses Proposition 14.9, and extends optimality using semi-strict preferences.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

/-- The strict-improvement clause of semi-strict quasi-concavity, in ambient coordinates.
Together with `QuasiconcaveOn`, this is the Chapter 2 definition after restricting to the domain. -/
def SemiStrictImprovement {k : ℕ} (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, u x < u y → ∀ t : ℝ, 0 < t → t < 1 →
    u x < u ((1 - t) • x + t • y)

/-- Mixtures with sufficiently small positive weight remain inside a ball around the origin. -/
theorem exists_small_mixture {k : ℕ} (x y : Fin k → ℝ) {R : ℝ} (hx : ‖x‖ < R) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖(1 - t) • x + t • y‖ < R := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun n => (1 - t n) • x + t n • y) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n => (1 : ℝ) - t n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    simpa only [one_smul, zero_smul, add_zero] using
      (h1.smul (tendsto_const_nhds (x := x))).add (ht.smul (tendsto_const_nhds (x := y)))
  have hn := ((continuous_norm.tendsto x).comp hm).eventually (gt_mem_nhds hx)
  have hsmall := ht.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hsmall⟩ := (hn.and hsmall).exists
  exact ⟨t n, by dsimp [t]; positivity, hsmall, hn⟩

/-- A maximizer strictly inside the artificial bound is a global maximizer under
semi-strict preferences. This is the nonbinding-truncation step of Proposition 14.10. -/
theorem maximizer_untruncate {k : ℕ} {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hX : Convex ℝ X) (hu : SemiStrictImprovement X u) {x : Fin k → ℝ} {R : ℝ}
    (hx : x ∈ X) (hxR : ‖x‖ < R)
    (hmax : ∀ y ∈ X, ‖y‖ ≤ R → u y ≤ u x) : ∀ y ∈ X, u y ≤ u x := by
  intro y hy
  by_contra hn
  have hbetter := lt_of_not_ge hn
  obtain ⟨t, ht0, ht1, hmix⟩ := exists_small_mixture x y hxR
  have hmem := hX hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  exact not_lt_of_ge (hmax _ hmem hmix.le) (hu x hx y hy hbetter t ht0 ht1)

/-- Linear profit has the strict-improvement property on every production set. -/
theorem linearPayoff_semistrict {k : ℕ} (X : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    SemiStrictImprovement X (fun z => p ⬝ᵥ z) := by
  intro x _ y _ hxy t ht _
  change p ⬝ᵥ x < p ⬝ᵥ ((1 - t) • x + t • y)
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  change p ⬝ᵥ x < (1 - t) * (p ⬝ᵥ x) + t * (p ⬝ᵥ y)
  nlinarith [mul_pos ht (sub_pos.mpr hxy)]

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Primitive assumptions of Proposition 14.10, with the necessary closed-consumption
qualification. The resource bound is the source's bound on each feasible production plan. -/
structure ResourceBoundedEconomyHyp (E : Economy H F k) : Prop where
  /-- Closedness makes the truncated consumption spaces compact. -/
  consumption_closed : ∀ h, IsClosed (E.consumption h)
  /-- Consumption spaces are convex. -/
  consumption_convex : ∀ h, Convex ℝ (E.consumption h)
  /-- Only nonnegative commodity bundles are consumed. -/
  consumption_nonneg : ∀ h, E.consumption h ⊆ Set.Ici 0
  /-- Endowments are interior. -/
  endowment_interior : ∀ h, E.endowment h ∈ interior (E.consumption h)
  /-- Preferences have continuous utility representations. -/
  utility_continuous : ∀ h, ContinuousOn (E.utility h) (E.consumption h)
  /-- The weak part of semi-strictly convex preferences. -/
  utility_quasiconcave : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h)
  /-- The strict-improvement part of semi-strictly convex preferences. -/
  utility_semistrict : ∀ h, SemiStrictImprovement (E.consumption h) (E.utility h)
  /-- Technologies retain the standing closedness assumption. -/
  production_closed : ∀ f, IsClosed (E.production f)
  /-- Technologies are convex. -/
  production_convex : ∀ f, Convex ℝ (E.production f)
  /-- Zero production is feasible. -/
  production_zero : ∀ f, (0 : Fin k → ℝ) ∈ E.production f
  /-- Source condition (c), using explicit Euclidean length. -/
  resource_bound : ∃ B : ℝ, ∀ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) → (∀ i, 0 ≤ (∑ h, E.endowment h i) + ∑ f, z f i) →
    ∀ f, euclideanBundleNorm (z f) ≤ B

/-- The coordinate norm is bounded by the Euclidean norm used in the resource hypothesis. -/
theorem coordinateNorm_le_euclideanBundleNorm {k : ℕ} (x : Fin k → ℝ) :
    ‖x‖ ≤ euclideanBundleNorm x := by
  have hnon : 0 ≤ euclideanBundleNorm x := norm_nonneg _
  exact (pi_norm_le_iff_of_nonneg hnon).mpr fun i => coordinate_abs_le_euclideanBundleNorm x i

/-- A nonnegative household bundle is bounded in norm by the aggregate resource vector
whenever the aggregate of household bundles is componentwise below that vector. -/
theorem household_norm_le_resources (x : H → Fin k → ℝ) (r : Fin k → ℝ)
    (hx : ∀ h i, 0 ≤ x h i) (hclear : ∀ i, ∑ h, x h i ≤ r i) (h : H) :
    ‖x h‖ ≤ ‖r‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr
  intro i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hx j i)
    (Finset.mem_univ h)
  rw [Real.norm_of_nonneg (hx h i)]
  exact (hi.trans (hclear i)).trans ((le_abs_self _).trans (norm_le_pi_norm r i))

/-- Truncate the original consumption and production sets by a common closed ball.
Endowments, utilities and ownership are unchanged. -/
noncomputable def truncatedEconomy (E : Economy H F k) (R : ℝ) (hR : 0 ≤ R)
    (he : ∀ h, ‖E.endowment h‖ ≤ R) (hz : ∀ f, (0 : Fin k → ℝ) ∈ E.production f) :
    Economy H F k where
  consumption := fun h => E.consumption h ∩ Metric.closedBall 0 R
  utility := E.utility
  endowment := E.endowment
  endowment_mem := fun h => ⟨E.endowment_mem h, mem_closedBall_zero_iff.mpr (he h)⟩
  production := fun f => E.production f ∩ Metric.closedBall 0 R
  production_nonempty := fun f => ⟨0, hz f, Metric.mem_closedBall_self hR⟩
  share := E.share
  share_nonneg := E.share_nonneg
  share_sum := E.share_sum

/-- The closed truncated economy satisfies every primitive hypothesis of Proposition 14.9. -/
theorem truncatedEconomy_bounded {E : Economy H F k} (hE : ResourceBoundedEconomyHyp E)
    {R : ℝ} (hR : 0 < R) (he : ∀ h, ‖E.endowment h‖ < R) :
    BoundedEconomyHyp (truncatedEconomy E R hR.le (fun h => (he h).le) hE.production_zero) := by
  constructor
  · intro h
    exact (isCompact_closedBall (0 : Fin k → ℝ) R).of_isClosed_subset
      ((hE.consumption_closed h).inter Metric.isClosed_closedBall) Set.inter_subset_right
  · intro h
    exact (hE.consumption_convex h).inter (convex_closedBall _ _)
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.inter_mem (mem_interior_iff_mem_nhds.mp (hE.endowment_interior h))
      (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (he h)))
  · intro h
    exact (hE.utility_continuous h).mono Set.inter_subset_left
  · intro h
    rw [quasiconcaveOn_iff_min_le]
    have hqc := quasiconcaveOn_iff_min_le.mp (hE.utility_quasiconcave h)
    refine ⟨(hE.consumption_convex h).inter (convex_closedBall _ _), ?_⟩
    intro x hx y hy a b ha hb hab
    exact hqc.2 hx.1 hy.1 ha hb hab
  · intro f
    exact (isCompact_closedBall (0 : Fin k → ℝ) R).of_isClosed_subset
      ((hE.production_closed f).inter Metric.isClosed_closedBall) Set.inter_subset_right
  · intro f
    exact (hE.production_convex f).inter (convex_closedBall _ _)
  · intro f
    exact ⟨hE.production_zero f, Metric.mem_closedBall_self hR.le⟩

/-- Corrected Proposition 14.10: bounded aggregate resources give equilibrium from
economic primitives when the consumption sets are closed. The resource bound is used
to prove that every artificial truncation is slack at the bounded-economy equilibrium. -/
theorem proposition_14_10_closed_consumption {E : Economy H F k}
    (hE : ResourceBoundedEconomyHyp E) (hk : 0 < k) :
    ∃ p ∈ priceSimplex k, ∃ x z, WalrasianEquilibrium E p x z := by
  obtain ⟨B₀, hB₀⟩ := hE.resource_bound
  let B : ℝ := max B₀ 0
  let A : ℝ := ‖∑ h, E.endowment h‖
  let R : ℝ := A + (Fintype.card F + 1) * B + 1
  have hB : 0 ≤ B := le_max_right _ _
  have hA : 0 ≤ A := norm_nonneg _
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hR : 0 < R := by dsimp [R]; positivity
  have hAR : A < R := by
    have hprod := mul_nonneg (show (0 : ℝ) ≤ Fintype.card F + 1 by positivity) hB
    dsimp [R]
    linarith
  have hBR : B < R := by
    have hFB := mul_nonneg hF hB
    dsimp [R]
    nlinarith
  have htotalR : A + Fintype.card F * B < R := by dsimp [R]; linarith
  have hend : ∀ h i, 0 ≤ E.endowment h i :=
    fun h => hE.consumption_nonneg h (E.endowment_mem h)
  have heA : ∀ h, ‖E.endowment h‖ ≤ A := fun h =>
    household_norm_le_resources E.endowment (∑ h, E.endowment h) hend
      (fun i => by simp only [Finset.sum_apply, le_refl]) h
  have heR : ∀ h, ‖E.endowment h‖ < R := fun h => (heA h).trans_lt hAR
  let E' := truncatedEconomy E R hR.le (fun h => (heR h).le) hE.production_zero
  have hE' : BoundedEconomyHyp E' := truncatedEconomy_bounded hE hR heR
  obtain ⟨p, hp, x, z, hW⟩ := proposition_14_9 hE' hk
  have hxm : ∀ h, x h ∈ E.consumption h := fun h => (hW.consumption_mem h).1
  have hzm : ∀ f, z f ∈ E.production f := fun f => (hW.production_mem f).1
  have hxnonneg : ∀ h i, 0 ≤ x h i := fun h => hE.consumption_nonneg h (hxm h)
  have hresource_nonneg : ∀ i, 0 ≤ (∑ h, E.endowment h i) + ∑ f, z f i := by
    intro i
    exact (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) => hxnonneg h i).trans (hW.clearing i)
  have hzB : ∀ f, ‖z f‖ ≤ B := fun f =>
    (coordinateNorm_le_euclideanBundleNorm (z f)).trans
      ((hB₀ z hzm hresource_nonneg f).trans (le_max_left _ _))
  have hresource : ‖(∑ h, E.endowment h) + ∑ f, z f‖ ≤ A + Fintype.card F * B := by
    calc ‖(∑ h, E.endowment h) + ∑ f, z f‖ ≤ A + ‖∑ f, z f‖ := norm_add_le _ _
      _ ≤ A + ∑ f, ‖z f‖ := add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ A + Fintype.card F * B := by
        apply add_le_add le_rfl
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hzB f)
  have hxR : ∀ h, ‖x h‖ < R := by
    intro h
    apply (household_norm_le_resources x ((∑ h, E.endowment h) + ∑ f, z f)
      hxnonneg (fun i => ?_) h).trans_lt (hresource.trans_lt htotalR)
    simpa only [Pi.add_apply, Finset.sum_apply, E', truncatedEconomy] using hW.clearing i
  refine ⟨p, hp, x, z, hxm, hW.budget, ?_, hzm, ?_, hW.clearing⟩
  · intro h y hy hb
    let C := linearBudget (E.consumption h) (fun _ => wealth E p z h) p
    have hCv : Convex ℝ C := linearBudget_convex (hE.consumption_convex h) _ _
    have hCs : SemiStrictImprovement C (E.utility h) :=
      fun a ha b hb hab t ht0 ht1 => hE.utility_semistrict h a ha.1 b hb.1 hab t ht0 ht1
    have hmax : ∀ a ∈ C, ‖a‖ ≤ R → E.utility h a ≤ E.utility h (x h) := by
      intro a ha haR
      exact hW.consumer_optimal h a ⟨ha.1, mem_closedBall_zero_iff.mpr haR⟩ ha.2
    exact maximizer_untruncate hCv hCs ⟨hxm h, hW.budget h⟩ (hxR h) hmax y ⟨hy, hb⟩
  · intro f y hy
    exact maximizer_untruncate (hE.production_convex f) (linearPayoff_semistrict _ p)
      (hzm f) ((hzB f).trans_lt hBR)
      (fun a ha haR => hW.firm_optimal f a ⟨ha, mem_closedBall_zero_iff.mpr haR⟩) y hy

/-- Pure exchange automatically satisfies the production-resource condition. -/
theorem pureExchange_resource_bound (E : Economy H Empty k) :
    ∃ B : ℝ, ∀ z : Empty → Fin k → ℝ, (∀ f, z f ∈ E.production f) →
      (∀ i, 0 ≤ (∑ h, E.endowment h i) + ∑ f, z f i) →
      ∀ f, euclideanBundleNorm (z f) ≤ B :=
  ⟨0, fun _ _ _ f => nomatch f⟩

/-- The source's pure-exchange specialization, with closed consumption spaces explicit. -/
theorem proposition_14_10_pure_exchange (E : Economy H Empty k) (hk : 0 < k)
    (hXc : ∀ h, IsClosed (E.consumption h)) (hXv : ∀ h, Convex ℝ (E.consumption h))
    (hXn : ∀ h, E.consumption h ⊆ Set.Ici 0)
    (hei : ∀ h, E.endowment h ∈ interior (E.consumption h))
    (huc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (huq : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h))
    (hus : ∀ h, SemiStrictImprovement (E.consumption h) (E.utility h)) :
    ∃ p ∈ priceSimplex k, ∃ x z, WalrasianEquilibrium E p x z :=
  proposition_14_10_closed_consumption
    ⟨hXc, hXv, hXn, hei, huc, huq, hus, (fun f => nomatch f),
      (fun f => nomatch f), (fun f => nomatch f), pureExchange_resource_bound E⟩ hk

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The closed-consumption qualification in Proposition 14.10

Kreps I, pp. 345–346. Two consumers on the strict positive orthant value different goods
and each own `(1,1)`. These convex open consumption sets satisfy the literal assumptions,
but there is no equilibrium. A one-good closed-orthant economy supplies an explicit witness
to the corrected primitive theorem. The resource-condition examples use the same coordinates.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- Commodity bundles with every coordinate strictly positive. -/
def strictPositiveBundles (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 < x i}

/-- The strict orthant is open. -/
theorem strictPositiveBundles_open (k : ℕ) : IsOpen (strictPositiveBundles k) := by
  have heq : strictPositiveBundles k = ⋂ i, {x : Fin k → ℝ | 0 < x i} := by
    ext x
    simp [strictPositiveBundles]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The strict orthant is convex despite not being closed. -/
theorem strictPositiveBundles_convex (k : ℕ) : Convex ℝ (strictPositiveBundles k) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  rcases lt_or_eq_of_le ha with ha | hzero
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i).le)
  · have hb1 : b = 1 := by linarith
    simp only [← hzero, hb1, zero_mul, one_mul, zero_add]
    exact hy i

/-- Two consumers each value their own indexed good and must consume both goods positively. -/
def strictExchangeEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => strictPositiveBundles 2
  utility := fun h x => x h
  endowment := fun _ _ => 1
  endowment_mem := fun _ _ => zero_lt_one
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Each consumer's preferred good is strictly desirable on the actual open domain. -/
theorem strictExchange_desirable (h : Fin 2) :
    StrictlyDesirableGood (strictExchangeEconomy.consumption h)
      (strictExchangeEconomy.utility h) h := by
  intro x hx t ht
  constructor
  · intro j
    change 0 < x j + t * (Pi.single h (1 : ℝ) : Fin 2 → ℝ) j
    exact add_pos_of_pos_of_nonneg (hx j)
      (mul_nonneg ht.le (by by_cases hj : j = h <;> simp [hj]))
  · change x h < x h + t * (Pi.single h (1 : ℝ) : Fin 2 → ℝ) h
    simpa using ht

/-- Every literal primitive assumption of 14.10 holds in the open-domain example.
Closedness of consumption sets, needed by the proof but not printed, is deliberately absent. -/
theorem strictExchange_literal_assumptions :
    (∀ h, Convex ℝ (strictExchangeEconomy.consumption h) ∧
      strictExchangeEconomy.consumption h ⊆ Set.Ici 0 ∧
      strictExchangeEconomy.endowment h ∈ interior (strictExchangeEconomy.consumption h) ∧
      ContinuousOn (strictExchangeEconomy.utility h) (strictExchangeEconomy.consumption h) ∧
      QuasiconcaveOn ℝ (strictExchangeEconomy.consumption h) (strictExchangeEconomy.utility h) ∧
      SemiStrictImprovement (strictExchangeEconomy.consumption h)
        (strictExchangeEconomy.utility h)) ∧
    (∀ f, IsClosed (strictExchangeEconomy.production f) ∧
      Convex ℝ (strictExchangeEconomy.production f) ∧ 0 ∈ strictExchangeEconomy.production f) ∧
    (∃ B : ℝ, ∀ z : Empty → Fin 2 → ℝ,
      (∀ f, z f ∈ strictExchangeEconomy.production f) →
      (∀ i, 0 ≤ (∑ h, strictExchangeEconomy.endowment h i) + ∑ f, z f i) →
      ∀ f, euclideanBundleNorm (z f) ≤ B) := by
  refine ⟨?_, (fun f => nomatch f), pureExchange_resource_bound strictExchangeEconomy⟩
  intro h
  refine ⟨strictPositiveBundles_convex 2, (fun x hx i => (hx i).le), ?_,
    (continuous_apply h).continuousOn, ?_, ?_⟩
  · change (fun _ : Fin 2 => (1 : ℝ)) ∈ interior (strictPositiveBundles 2)
    rw [(strictPositiveBundles_open 2).interior_eq]
    exact strictExchangeEconomy.endowment_mem h
  · change QuasiconcaveOn ℝ (strictPositiveBundles 2) (fun x => x h)
    simpa only [single_dotProduct, one_mul] using
      dotProduct_quasiconcave (strictPositiveBundles_convex 2)
        (Pi.single h (1 : ℝ) : Fin 2 → ℝ)
  · change SemiStrictImprovement (strictPositiveBundles 2) (fun x => x h)
    simpa only [single_dotProduct, one_mul] using
      linearPayoff_semistrict (strictPositiveBundles 2) (Pi.single h (1 : ℝ) : Fin 2 → ℝ)

/-- The literal Proposition 14.10 is false without closed consumption sets: every
strictly positive bundle admits an affordable strict improvement for one of these consumers. -/
theorem proposition_14_10_open_consumption_counterexample :
    ¬ ∃ p x z, WalrasianEquilibrium strictExchangeEconomy p x z := by
  rintro ⟨p, x, z, hW⟩
  have hp : ∀ i, 0 < p i := fun i => proposition_14_5_part1 hW (strictExchange_desirable i)
  let c := x 0
  have hc : ∀ i, 0 < c i := hW.consumption_mem 0
  let d : ℝ := p 1 * c 1 / (2 * p 0)
  have hd : 0 < d := div_pos (mul_pos (hp 1) (hc 1)) (mul_pos (by norm_num) (hp 0))
  let y : Fin 2 → ℝ := ![c 0 + d, c 1 / 2]
  have hy : y ∈ strictExchangeEconomy.consumption 0 := by
    intro i
    fin_cases i
    · change 0 < c 0 + d
      exact add_pos (hc 0) hd
    · change 0 < c 1 / 2
      exact div_pos (hc 1) (by norm_num)
  have hcost : p ⬝ᵥ y = p ⬝ᵥ c := by
    simp only [dotProduct, Fin.sum_univ_two, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    dsimp [d]
    field_simp [(hp 0).ne']
    ring
  have hbudget : p ⬝ᵥ y ≤ wealth strictExchangeEconomy p z 0 := by
    rw [hcost]
    exact hW.budget 0
  have hopt := hW.consumer_optimal 0 y hy hbudget
  change c 0 + d ≤ c 0 at hopt
  linarith

/-- The one-good closed-orthant economy satisfies every corrected primitive hypothesis. -/
theorem oneGood_resourceBoundedHyp : ResourceBoundedEconomyHyp (oneGoodEconomy 1 zero_le_one) := by
  constructor
  · intro h; exact isClosed_Ici
  · intro h; exact convex_Ici 0
  · intro h; exact Set.Subset.rfl
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    have hpos : (fun _ : Fin 1 => (1 : ℝ)) ∈ strictPositiveBundles 1 := fun _ => zero_lt_one
    exact Filter.mem_of_superset ((strictPositiveBundles_open 1).mem_nhds hpos)
      (fun x hx i => (hx i).le)
  · intro h; exact (continuous_apply 0).continuousOn
  · intro h
    change QuasiconcaveOn ℝ (Set.Ici (0 : Fin 1 → ℝ)) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      dotProduct_quasiconcave (convex_Ici (0 : Fin 1 → ℝ)) (fun _ => 1)
  · intro h
    change SemiStrictImprovement (Set.Ici (0 : Fin 1 → ℝ)) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      linearPayoff_semistrict (Set.Ici (0 : Fin 1 → ℝ)) (fun _ => 1)
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · exact pureExchange_resource_bound _

/-- Applying the corrected theorem to its explicit primitive witness produces equilibrium. -/
theorem oneGood_resourceBounded_equilibrium :
    ∃ p ∈ priceSimplex 1, ∃ x z, WalrasianEquilibrium (oneGoodEconomy 1 zero_le_one) p x z :=
  proposition_14_10_closed_consumption oneGood_resourceBoundedHyp (by norm_num)

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constant returns and the bounded-resource condition

Kreps I, pp. 332 and 345. Equilibrium profit vanishes under constant returns. The
literal reciprocal conversion examples with output ratios `1.1` and `1` violate the
resource bound even though the technologies are closed convex cones containing zero.
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

/-- The constant-returns observation on p. 332, in the nonnegative-scaling form of
Chapter 9's `ConstantReturns`: profit maximization and ray closure force zero profit. -/
theorem constantReturns_equilibrium_profit_zero {H F : Type*} [Fintype H] [Fintype F]
    {k : ℕ} {E : Economy H F k} {p x z} (hW : WalrasianEquilibrium E p x z) (f : F)
    (hscale : ∀ y ∈ E.production f, ∀ t : ℝ, 0 ≤ t → t • y ∈ E.production f) :
    p ⬝ᵥ z f = 0 := by
  have hzero : (0 : Fin k → ℝ) ∈ E.production f := by
    simpa only [zero_smul] using hscale (z f) (hW.production_mem f) 0 le_rfl
  have hnon := hW.firm_optimal f 0 hzero
  have hdouble := hW.firm_optimal f ((2 : ℝ) • z f)
    (hscale (z f) (hW.production_mem f) 2 (by norm_num))
  simp only [dotProduct_zero] at hnon
  simp only [dotProduct_smul, smul_eq_mul] at hdouble
  linarith

/-- Positive ray closure suffices under the standing closed-technology assumption;
zero production is derived by taking the limit of smaller positive rescalings. -/
theorem positiveConstantReturns_equilibrium_profit_zero {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} {E : Economy H F k} {p x z}
    (hW : WalrasianEquilibrium E p x z) (f : F) (hclosed : IsClosed (E.production f))
    (hscale : ∀ y ∈ E.production f, ∀ t : ℝ, 0 < t → t • y ∈ E.production f) :
    p ⬝ᵥ z f = 0 := by
  have hlim : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • z f)
      Filter.atTop (nhds (0 : Fin k → ℝ)) := by
    simpa only [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := z f))
  have hzero := hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
    hscale (z f) (hW.production_mem f) (1 / ((n : ℝ) + 1)) (by positivity))
  apply constantReturns_equilibrium_profit_zero hW f
  intro y hy t ht
  rcases lt_or_eq_of_le ht with ht | hzeroT
  · exact hscale y hy t ht
  · simpa only [← hzeroT, zero_smul] using hzero

/-- A technology converts input good `i` to output good `j` at a fixed ratio. -/
def conversionRay (r : ℝ) (i j : Fin 2) : Set (Fin 2 → ℝ) :=
  {z | z i ≤ 0 ∧ z j = -r * z i}

/-- These constant-returns technologies are closed. -/
theorem conversionRay_closed (r : ℝ) (i j : Fin 2) : IsClosed (conversionRay r i j) :=
  (isClosed_le (continuous_apply i) continuous_const).inter
    (isClosed_eq (continuous_apply j) (by fun_prop))

/-- These technologies are convex. -/
theorem conversionRay_convex (r : ℝ) (i j : Fin 2) : Convex ℝ (conversionRay r i j) := by
  intro x hx y hy a b ha hb _
  constructor
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.1)
  · change a * x j + b * y j = -r * (a * x i + b * y i)
    rw [hx.2, hy.2]
    ring

/-- Every nonnegative rescaling of a conversion plan is feasible. -/
theorem conversionRay_scale (r : ℝ) (i j : Fin 2) {z : Fin 2 → ℝ}
    (hz : z ∈ conversionRay r i j) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ conversionRay r i j := by
  refine ⟨mul_nonpos_of_nonneg_of_nonpos ht hz.1, ?_⟩
  change t * z j = -r * (t * z i)
  rw [hz.2]
  ring

/-- Zero production is feasible. -/
theorem conversionRay_zero (r : ℝ) (i j : Fin 2) : (0 : Fin 2 → ℝ) ∈ conversionRay r i j := by
  constructor <;> simp

/-- The first firm converts good 1 to 2; the second converts good 2 to 1. -/
def reciprocalTechnology (r : ℝ) (f : Fin 2) : Set (Fin 2 → ℝ) :=
  if f = 0 then conversionRay r 0 1 else conversionRay r 1 0

/-- Both technologies are closed, convex, contain zero and have constant returns. -/
theorem reciprocalTechnology_properties (r : ℝ) (f : Fin 2) :
    IsClosed (reciprocalTechnology r f) ∧ Convex ℝ (reciprocalTechnology r f) ∧
      (0 : Fin 2 → ℝ) ∈ reciprocalTechnology r f ∧
      ∀ z ∈ reciprocalTechnology r f, ∀ t : ℝ, 0 ≤ t → t • z ∈ reciprocalTechnology r f := by
  unfold reciprocalTechnology
  split_ifs <;> exact ⟨conversionRay_closed _ _ _, conversionRay_convex _ _ _,
    conversionRay_zero _ _ _, fun _ hz _ ht => conversionRay_scale _ _ _ hz ht⟩

/-- Both firms operate at the same nonnegative input scale. -/
def reciprocalPlans (r t : ℝ) (f : Fin 2) : Fin 2 → ℝ :=
  if f = 0 then ![-t, r * t] else ![r * t, -t]

/-- Equal-scale plans are feasible in each technology. -/
theorem reciprocalPlans_feasible (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : Fin 2) :
    reciprocalPlans r t f ∈ reciprocalTechnology r f := by
  fin_cases f <;> simp [reciprocalPlans, reciprocalTechnology, conversionRay, ht]

/-- The two firms together produce `(r-1)t` units of each commodity. -/
theorem reciprocalPlans_aggregate (r t : ℝ) (i : Fin 2) :
    ∑ f, reciprocalPlans r t f i = (r - 1) * t := by
  fin_cases i <;> simp [reciprocalPlans, Fin.sum_univ_two] <;> ring

/-- At any ratio at least one, resource-feasible plans have no uniform bound. -/
theorem reciprocalTechnology_no_resource_bound {r : ℝ} (hr : 1 ≤ r)
    (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i) :
    ¬ ∃ B : ℝ, ∀ z : Fin 2 → Fin 2 → ℝ,
      (∀ f, z f ∈ reciprocalTechnology r f) →
      (∀ i, 0 ≤ e i + ∑ f, z f i) → ∀ f, euclideanBundleNorm (z f) ≤ B := by
  rintro ⟨B, hB⟩
  let t : ℝ := max B 0 + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hBt : B < t := by have := le_max_left B 0; dsimp [t]; linarith
  have hag : ∀ i, 0 ≤ e i + ∑ f, reciprocalPlans r t f i := by
    intro i
    rw [reciprocalPlans_aggregate]
    exact add_nonneg (he i) (mul_nonneg (sub_nonneg.mpr hr) ht)
  have hnorm := coordinate_abs_le_euclideanBundleNorm (reciprocalPlans r t 0) 0
  change |(-t : ℝ)| ≤ euclideanBundleNorm (reciprocalPlans r t 0) at hnorm
  rw [abs_neg, abs_of_nonneg ht] at hnorm
  have hbound := hB (reciprocalPlans r t) (reciprocalPlans_feasible r ht) hag 0
  linarith

/-- The literal `1.1`-for-one perpetual-motion example on p. 345. -/
theorem perpetualMotion_11_tenths (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i) :
    ¬ ∃ B : ℝ, ∀ z : Fin 2 → Fin 2 → ℝ,
      (∀ f, z f ∈ reciprocalTechnology (11 / 10) f) →
      (∀ i, 0 ≤ e i + ∑ f, z f i) → ∀ f, euclideanBundleNorm (z f) ≤ B :=
  reciprocalTechnology_no_resource_bound (by norm_num) e he

/-- The literal one-for-one knife-edge example also violates the bound on individual plans. -/
theorem perpetualMotion_one_for_one (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i) :
    ¬ ∃ B : ℝ, ∀ z : Fin 2 → Fin 2 → ℝ,
      (∀ f, z f ∈ reciprocalTechnology 1 f) →
      (∀ i, 0 ≤ e i + ∑ f, z f i) → ∀ f, euclideanBundleNorm (z f) ≤ B :=
  reciprocalTechnology_no_resource_bound le_rfl e he

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Tarski's theorem fails on the rational unit interval

Kreps I, Appendix 8, p. 540. Rational sequences starting at zero and one bracket `π/4`.
The literal step map moves to the next sequence point on the same side of the cut.
It is monotone and has no fixed point. Averaging this map with the identity makes it
strictly increasing without introducing a fixed point.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- The two rational bracketing sequences specified in the source. -/
structure RationalBracketing (a : ℝ) where
  /-- Increasing rational approximants. -/
  lower : ℕ → ℚ
  /-- Decreasing rational approximants. -/
  upper : ℕ → ℚ
  /-- The lower sequence starts at zero. -/
  lower_zero : lower 0 = 0
  /-- The upper sequence starts at one. -/
  upper_zero : upper 0 = 1
  /-- The lower sequence is strictly increasing. -/
  lower_strictMono : StrictMono lower
  /-- The upper sequence is strictly decreasing. -/
  upper_strictAnti : StrictAnti upper
  /-- Every lower approximant remains below the cut. -/
  lower_lt : ∀ n, (lower n : ℝ) < a
  /-- Every upper approximant remains above the cut. -/
  lt_upper : ∀ n, a < (upper n : ℝ)
  /-- The lower sequence converges to the cut. -/
  lower_tendsto : Tendsto (fun n => (lower n : ℝ)) atTop (𝓝 a)
  /-- The upper sequence converges to the cut. -/
  upper_tendsto : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 a)

/-- Density of the rationals supplies the source's sequences with their exact initial values. -/
theorem rationalBracketing_exists {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Nonempty (RationalBracketing a) := by
  have hm : Monotone ((↑) : ℚ → ℝ) := fun _ _ h => Rat.cast_le.mpr h
  obtain ⟨l, hl, hla, hllim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt hm ha0
  obtain ⟨u, hu, hau, hulim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt hm ha1
  let low : ℕ → ℚ := fun n => Nat.casesOn n 0 l
  let up : ℕ → ℚ := fun n => Nat.casesOn n 1 u
  refine ⟨⟨low, up, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => exact_mod_cast (hla 0).1
    | succ n => exact hl (Nat.lt_succ_self n)
  · apply strictAnti_nat_of_succ_lt
    intro n
    cases n with
    | zero => exact_mod_cast (hau 0).2
    | succ n => exact hu (Nat.lt_succ_self n)
  · intro n
    cases n with
    | zero => simpa [low] using ha0
    | succ n => exact (hla n).2
  · intro n
    cases n with
    | zero => simpa [up] using ha1
    | succ n => exact (hau n).1
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [low, Function.comp_def] using hllim
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [up, Function.comp_def] using hulim

/-- Rational numbers in the closed unit interval. -/
abbrev RationalUnitInterval := Set.Icc (0 : ℚ) 1

/-- Both bracketing sequences stay in the rational unit interval. -/
theorem RationalBracketing.mem_interval {a : ℝ} (b : RationalBracketing a) (n : ℕ) :
    b.lower n ∈ Set.Icc (0 : ℚ) 1 ∧ b.upper n ∈ Set.Icc (0 : ℚ) 1 := by
  have hl0 : 0 ≤ b.lower n := by
    simpa only [b.lower_zero] using b.lower_strictMono.monotone (Nat.zero_le n)
  have hu1 : b.upper n ≤ 1 := by
    simpa only [b.upper_zero] using b.upper_strictAnti.antitone (Nat.zero_le n)
  have hcross : b.lower n < b.upper n := by exact_mod_cast (b.lower_lt n).trans (b.lt_upper n)
  exact ⟨⟨hl0, hcross.le.trans hu1⟩, ⟨hl0.trans hcross.le, hu1⟩⟩

/-- Every rational below the cut is overtaken by a lower approximant. -/
theorem RationalBracketing.exists_lower_above {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : (q : ℝ) < a) : ∃ n, q < b.lower n := by
  obtain ⟨n, hn⟩ := (b.lower_tendsto.eventually (eventually_gt_nhds hq)).exists
  exact ⟨n, Rat.cast_lt.mp hn⟩

/-- Every rational above the cut is passed by an upper approximant. -/
theorem RationalBracketing.exists_upper_below {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : a < (q : ℝ)) : ∃ n, b.upper n < q := by
  obtain ⟨n, hn⟩ := (b.upper_tendsto.eventually (eventually_lt_nhds hq)).exists
  exact ⟨n, Rat.cast_lt.mp hn⟩

/-- The next point of the lower sequence, exactly as specified on p. 540. -/
noncomputable def RationalBracketing.nextLower {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : (q : ℝ) < a) : ℚ := b.lower (Nat.find (b.exists_lower_above q hq))

/-- The next point of the upper sequence, exactly as specified on p. 540. -/
noncomputable def RationalBracketing.nextUpper {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : a < (q : ℝ)) : ℚ := b.upper (Nat.find (b.exists_upper_below q hq))

/-- The lower step moves strictly to the right. -/
theorem RationalBracketing.lt_nextLower {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : (q : ℝ) < a) : q < b.nextLower q hq :=
  Nat.find_spec (b.exists_lower_above q hq)

/-- The upper step moves strictly to the left. -/
theorem RationalBracketing.nextUpper_lt {a : ℝ} (b : RationalBracketing a)
    (q : ℚ) (hq : a < (q : ℝ)) : b.nextUpper q hq < q :=
  Nat.find_spec (b.exists_upper_below q hq)

/-- The least crossing index yields exactly the source's lower bracketing interval. -/
theorem RationalBracketing.nextLower_bracket {a : ℝ} (b : RationalBracketing a)
    (q : RationalUnitInterval) (hq : (q : ℚ) < a) :
    ∃ n, b.lower n ≤ q ∧ (q : ℚ) < b.lower (n + 1) ∧
      b.nextLower q hq = b.lower (n + 1) := by
  have hs := Nat.find_spec (b.exists_lower_above q hq)
  cases hi : Nat.find (b.exists_lower_above q hq) with
  | zero =>
    rw [hi, b.lower_zero] at hs
    exact (not_lt_of_ge q.property.1 hs).elim
  | succ n =>
    have hn : n < Nat.find (b.exists_lower_above q hq) := by rw [hi]; omega
    exact ⟨n, le_of_not_gt (Nat.find_min _ hn), hi ▸ hs, by simp only [nextLower, hi]⟩

/-- The least crossing index yields exactly the source's upper bracketing interval. -/
theorem RationalBracketing.nextUpper_bracket {a : ℝ} (b : RationalBracketing a)
    (q : RationalUnitInterval) (hq : a < (q : ℚ)) :
    ∃ n, (q : ℚ) ≤ b.upper n ∧ b.upper (n + 1) < q ∧
      b.nextUpper q hq = b.upper (n + 1) := by
  have hs := Nat.find_spec (b.exists_upper_below q hq)
  cases hi : Nat.find (b.exists_upper_below q hq) with
  | zero =>
    rw [hi, b.upper_zero] at hs
    exact (not_lt_of_ge q.property.2 hs).elim
  | succ n =>
    have hn : n < Nat.find (b.exists_upper_below q hq) := by rw [hi]; omega
    exact ⟨n, le_of_not_gt (Nat.find_min _ hn), hi ▸ hs, by simp only [nextUpper, hi]⟩

/-- An irrational cut cannot equal a rational input, so every nonlower input is above it. -/
theorem irrational_above_of_not_below {a : ℝ} (ha : Irrational a) (q : ℚ)
    (hq : ¬ (q : ℝ) < a) : a < (q : ℝ) :=
  lt_of_le_of_ne (le_of_not_gt hq) (fun he => ha ⟨q, he.symm⟩)

/-- The book's literal monotone step map on the rational unit interval. -/
noncomputable def irrationalStep {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : RationalUnitInterval := by
  classical
  exact if hq : (q : ℚ) < a then
    ⟨b.nextLower q hq, (b.mem_interval _).1⟩
  else
    ⟨b.nextUpper q (irrational_above_of_not_below ha q hq), (b.mem_interval _).2⟩

/-- Larger inputs have weakly larger least lower crossing indices. -/
theorem RationalBracketing.nextLower_mono {a : ℝ} (b : RationalBracketing a)
    {q r : ℚ} (hq : (q : ℝ) < a) (hr : (r : ℝ) < a) (hqr : q ≤ r) :
    b.nextLower q hq ≤ b.nextLower r hr :=
  b.lower_strictMono.monotone (Nat.find_mono fun _ hn => hqr.trans_lt hn)

/-- Larger inputs have weakly larger upper step values. -/
theorem RationalBracketing.nextUpper_mono {a : ℝ} (b : RationalBracketing a)
    {q r : ℚ} (hq : a < (q : ℝ)) (hr : a < (r : ℝ)) (hqr : q ≤ r) :
    b.nextUpper q hq ≤ b.nextUpper r hr :=
  b.upper_strictAnti.antitone (Nat.find_mono fun _ hn => hn.trans_le hqr)

/-- The step map is nondecreasing across each branch and across the irrational cut. -/
theorem irrationalStep_monotone {a : ℝ} (ha : Irrational a) (b : RationalBracketing a) :
    Monotone (irrationalStep ha b) := by
  intro q r hqr
  change (q : ℚ) ≤ r at hqr
  unfold irrationalStep
  split_ifs with hq hr hr
  · exact b.nextLower_mono hq hr hqr
  · change b.nextLower q hq ≤ b.nextUpper r (irrational_above_of_not_below ha r hr)
    exact_mod_cast ((b.lower_lt _).trans (b.lt_upper _)).le
  · exact (hq ((Rat.cast_le.mpr hqr).trans_lt hr)).elim
  · exact b.nextUpper_mono (irrational_above_of_not_below ha q hq)
      (irrational_above_of_not_below ha r hr) hqr

/-- Neither branch of the step map can fix its input. -/
theorem irrationalStep_no_fixedPoint {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : irrationalStep ha b q ≠ q := by
  intro hf
  have he := congrArg Subtype.val hf
  unfold irrationalStep at he
  split_ifs at he with hq
  · exact (ne_of_gt (b.lt_nextLower q hq)) he
  · exact (ne_of_lt (b.nextUpper_lt q (irrational_above_of_not_below ha q hq))) he

/-- The source's strictly increasing modification: average the step map with the identity. -/
noncomputable def strictIrrationalStep {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : RationalUnitInterval :=
  ⟨((q : ℚ) + (irrationalStep ha b q : ℚ)) / 2, by
    constructor <;> linarith [q.property.1, q.property.2,
      (irrationalStep ha b q).property.1, (irrationalStep ha b q).property.2]⟩

/-- Averaging any monotone step map with the identity makes the result strictly increasing. -/
theorem strictIrrationalStep_strictMono {a : ℝ} (ha : Irrational a) (b : RationalBracketing a) :
    StrictMono (strictIrrationalStep ha b) := by
  intro q r hqr
  have hf := irrationalStep_monotone ha b hqr.le
  change (q : ℚ) < r at hqr
  change (irrationalStep ha b q : ℚ) ≤ irrationalStep ha b r at hf
  change ((q : ℚ) + (irrationalStep ha b q : ℚ)) / 2 <
    ((r : ℚ) + (irrationalStep ha b r : ℚ)) / 2
  linarith

/-- The strictly increasing modification still has no fixed point. -/
theorem strictIrrationalStep_no_fixedPoint {a : ℝ} (ha : Irrational a) (b : RationalBracketing a)
    (q : RationalUnitInterval) : strictIrrationalStep ha b q ≠ q := by
  intro hf
  have he := congrArg Subtype.val hf
  change ((q : ℚ) + (irrationalStep ha b q : ℚ)) / 2 = q at he
  apply irrationalStep_no_fixedPoint ha b q
  apply Subtype.ext
  linarith

/-- The rational cut explicitly used to demonstrate the missing supremum on p. 540. -/
def rationalIntervalCut (a : ℝ) : Set RationalUnitInterval := {q | ((q : ℚ) : ℝ) ≤ a}

/-- The cut below a positive number contains the interval's minimum. -/
theorem rationalIntervalCut_nonempty {a : ℝ} (ha : 0 < a) :
    (rationalIntervalCut a).Nonempty := by
  refine ⟨⟨0, by constructor <;> norm_num⟩, ?_⟩
  change ((0 : ℚ) : ℝ) ≤ a
  simpa only [Rat.cast_zero] using ha.le

/-- An irrational cut inside the rational unit interval has no least upper bound there. -/
theorem rationalIntervalCut_no_lub {a : ℝ} (ha : Irrational a) (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ ∃ s : RationalUnitInterval, IsLUB (rationalIntervalCut a) s := by
  rintro ⟨s, hs⟩
  have hne : ((s : ℚ) : ℝ) ≠ a := fun he => ha ⟨s, he⟩
  rcases lt_or_gt_of_ne hne with hsa | has
  · obtain ⟨q, hsq, hqa⟩ := exists_rat_btwn hsa
    have hs0 : (0 : ℝ) ≤ (s : ℚ) := by exact_mod_cast s.property.1
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hs0.trans hsq.le)
    have hq1 : q ≤ (1 : ℚ) := by exact_mod_cast (hqa.trans ha1).le
    let q' : RationalUnitInterval := ⟨q, hq0, hq1⟩
    have hqs : q' ≤ s := hs.1 (show q' ∈ rationalIntervalCut a from hqa.le)
    exact not_le_of_gt (Rat.cast_lt.mp hsq) hqs
  · obtain ⟨q, haq, hqs⟩ := exists_rat_btwn has
    have hs1 : ((s : ℚ) : ℝ) ≤ 1 := by exact_mod_cast s.property.2
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (ha0.trans haq).le
    have hq1 : q ≤ (1 : ℚ) := by exact_mod_cast (hqs.le.trans hs1)
    let q' : RationalUnitInterval := ⟨q, hq0, hq1⟩
    have hsq : s ≤ q' := hs.2 (by
      intro r hr
      change (r : ℚ) ≤ q
      exact Rat.cast_le.mp (hr.trans haq.le))
    exact not_le_of_gt (Rat.cast_lt.mp hqs) hsq

/-- The source's exact irrational cut lies strictly between zero and one. -/
theorem pi_quarter_properties : Irrational (Real.pi / 4) ∧
    0 < Real.pi / 4 ∧ Real.pi / 4 < 1 := by
  refine ⟨?_, by positivity, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      (irrational_div_natCast_iff (x := Real.pi) (n := 4)).mpr ⟨by norm_num, irrational_pi⟩
  · linarith [Real.pi_lt_four]

/-- Fixed bracketing sequences for the literal `π/4` construction, derived from density. -/
noncomputable def piQuarterBracketing : RationalBracketing (Real.pi / 4) :=
  Classical.choice (rationalBracketing_exists pi_quarter_properties.2.1 pi_quarter_properties.2.2)

/-- The literal monotone fixed-point-free self-map requested in Appendix 8. -/
noncomputable def piQuarterStep : RationalUnitInterval → RationalUnitInterval :=
  irrationalStep pi_quarter_properties.1 piQuarterBracketing

/-- The `π/4` map is monotone and has no fixed point, despite the domain having both endpoints. -/
theorem piQuarterStep_properties : Monotone piQuarterStep ∧ ∀ q, piQuarterStep q ≠ q :=
  ⟨irrationalStep_monotone _ _, irrationalStep_no_fixedPoint _ _⟩

/-- The literal `π/4` cut is nonempty but has no supremum within the rational interval. -/
theorem piQuarterCut_no_supremum : (rationalIntervalCut (Real.pi / 4)).Nonempty ∧
    ¬ ∃ s : RationalUnitInterval, IsLUB (rationalIntervalCut (Real.pi / 4)) s :=
  ⟨rationalIntervalCut_nonempty pi_quarter_properties.2.1,
    rationalIntervalCut_no_lub pi_quarter_properties.1
      pi_quarter_properties.2.1 pi_quarter_properties.2.2⟩

/-- The strictly increasing modification suggested by the source, with no fixed point. -/
theorem piQuarter_strict_modification :
    ∃ f : RationalUnitInterval → RationalUnitInterval, StrictMono f ∧ ∀ q, f q ≠ q :=
  ⟨strictIrrationalStep pi_quarter_properties.1 piQuarterBracketing,
    strictIrrationalStep_strictMono _ _, strictIrrationalStep_no_fixedPoint _ _⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Brouwer as the singleton case of Kakutani

Kreps I, Appendix 8, pp. 535–536. This exports the reverse relationship using the
fully proved local Kakutani theorem. The final statement accepts a continuous self-map
of the exact compact convex subtype, as in Proposition A8.2.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A continuous ambient self-map gives a singleton correspondence satisfying all
Kakutani hypotheses, so its fixed point follows directly from that theorem. -/
theorem brouwer_from_singleton_kakutani {k : ℕ} {S : Set (Fin k → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    {f : (Fin k → ℝ) → Fin k → ℝ} (hf : ContinuousOn f S) (hm : Set.MapsTo f S S) :
    ∃ x ∈ S, f x = x := by
  have hu : UpperSemicontinuousCorrespondence S (fun x => {f x}) := by
    intro xs ys x y hxs hx hys hxl hyl
    have heq : ys = fun n => f (xs n) := funext fun n => Set.mem_singleton_iff.mp (hys n)
    rw [heq] at hyl
    have hfl := (hf x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxl, Eventually.of_forall hxs⟩)
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hyl hfl)
  obtain ⟨x, hx, hfix⟩ := proposition_A8_3 hne hc hv hu
    (fun x _ => Set.singleton_nonempty (f x)) (fun x _ => convex_singleton (f x))
    (fun x hx y hy => Set.mem_singleton_iff.mp hy ▸ hm hx)
  exact ⟨x, hx, (Set.mem_singleton_iff.mp hfix).symm⟩

/-- The source's exact subtype version of Brouwer is a corollary of Kakutani. -/
theorem brouwer_subtype_from_kakutani {k : ℕ} {S : Set (Fin k → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    {f : S → S} (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let g : (Fin k → ℝ) → Fin k → ℝ := fun x =>
    if hx : x ∈ S then (f ⟨x, hx⟩ : Fin k → ℝ) else x
  have hg : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp hf using 1
    ext x
    simp only [Set.domRestrict, Function.comp_apply, g, dite_eq_left x.property]
  have hmap : Set.MapsTo g S S := by
    intro x hx
    simpa only [g, dite_eq_left hx] using (f ⟨x, hx⟩).property
  obtain ⟨x, hx, heq⟩ := brouwer_from_singleton_kakutani hne hc hv hg hmap
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  simpa only [g, dite_eq_left hx] using heq

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 Robert Kirkby and KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, KrepsFoundations contributors
-/

/-!
# The literal ray construction in Figure A8.1

Kreps I, Appendix 8, p. 536. Starting at `y = f x`, the ray through `x` reaches the
unit sphere at the explicit quadratic root below. Its parameter is nonnegative beyond
`x`, the endpoint is on the sphere, boundary points are fixed, and the construction
is continuous whenever `x ≠ f x`. The final no-retraction result is derived from the
independently proved Brouwer theorem, rather than assumed.

The quadratic identities adapt the attributed local `FixedPoint/BrouwerBall.lean`,
originally Robert Kirkby's LeanEconomics proof at revision
`04deccaf63f7e95d0d23c50fed44c7ea69f57e5a`. Here they are exported for arbitrary pairs
of points and for continuous maps, without the upstream smooth approximation step.
-/

namespace Kreps.GeneralEquilibrium

open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared length of the direction from the ray's origin to its through-point. -/
noncomputable def rayQuadraticA (x y : E) : ℝ := ⟪x - y, x - y⟫

/-- Linear term in the sphere-intersection equation based at the through-point. -/
noncomputable def rayQuadraticB (x y : E) : ℝ := ⟪x, x - y⟫

/-- Constant term in the sphere-intersection equation. -/
noncomputable def rayQuadraticC (x : E) : ℝ := ⟪x, x⟫ - 1

/-- Discriminant of the ray/sphere intersection. -/
noncomputable def rayDiscriminant (x y : E) : ℝ :=
  rayQuadraticB x y ^ 2 - rayQuadraticA x y * rayQuadraticC x

/-- The outward root, measured from `x` along the direction `x-y`. -/
noncomputable def rayExtensionParameter (x y : E) : ℝ :=
  (-rayQuadraticB x y + Real.sqrt (rayDiscriminant x y)) / rayQuadraticA x y

/-- The point where the ray from `y` through `x` reaches the unit sphere. -/
noncomputable def ballRayEndpoint (x y : E) : E :=
  x + rayExtensionParameter x y • (x - y)

/-- Distinct ray points give a positive quadratic coefficient. -/
theorem rayQuadraticA_pos {x y : E} (hne : x ≠ y) : 0 < rayQuadraticA x y := by
  rw [rayQuadraticA, real_inner_self_eq_norm_sq]
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  positivity

/-- The identity relating the linear coefficient to the distances of the two ray points. -/
theorem rayQuadratic_identity (x y : E) :
    2 * rayQuadraticB x y = ‖x‖ ^ 2 - ‖y‖ ^ 2 + rayQuadraticA x y := by
  simp only [rayQuadraticB, rayQuadraticA, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- On the unit ball, the discriminant is nonnegative and at least the squared linear term. -/
theorem rayDiscriminant_bounds {x y : E} (hx : ‖x‖ ≤ 1) :
    0 ≤ rayDiscriminant x y ∧ rayQuadraticB x y ^ 2 ≤ rayDiscriminant x y := by
  have ha : 0 ≤ rayQuadraticA x y := real_inner_self_nonneg
  have hc : rayQuadraticC x ≤ 0 := by
    rw [rayQuadraticC, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x]
  have hprod := mul_nonpos_of_nonneg_of_nonpos ha hc
  dsimp [rayDiscriminant]
  constructor <;> nlinarith [sq_nonneg (rayQuadraticB x y)]

/-- The ray goes outward from `x`; it does not reverse toward `y`. -/
theorem rayExtensionParameter_nonneg {x y : E} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    0 ≤ rayExtensionParameter x y := by
  have hD := rayDiscriminant_bounds (y := y) hx
  have hs := Real.sq_sqrt hD.1
  have hs0 := Real.sqrt_nonneg (rayDiscriminant x y)
  have hb : rayQuadraticB x y ≤ Real.sqrt (rayDiscriminant x y) := by nlinarith
  exact div_nonneg (by linarith) (rayQuadraticA_pos hne).le

/-- The formula really lies on the ray from `y` through `x`, at or beyond `x`. -/
theorem ballRayEndpoint_on_ray {x y : E} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    ∃ t : ℝ, 1 ≤ t ∧ ballRayEndpoint x y = y + t • (x - y) := by
  refine ⟨1 + rayExtensionParameter x y, by linarith [rayExtensionParameter_nonneg hx hne], ?_⟩
  simp only [ballRayEndpoint, add_smul, one_smul]
  abel

/-- Substitution of the outward quadratic root gives a point exactly on the unit sphere. -/
theorem ballRayEndpoint_norm {x y : E} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    ‖ballRayEndpoint x y‖ = 1 := by
  have ha := rayQuadraticA_pos hne
  have hD := (rayDiscriminant_bounds (y := y) hx).1
  let s := Real.sqrt (rayDiscriminant x y)
  let l := rayExtensionParameter x y
  have hs2 : s ^ 2 = rayQuadraticB x y ^ 2 - rayQuadraticA x y * rayQuadraticC x :=
    Real.sq_sqrt hD
  have hl : l * rayQuadraticA x y = s - rayQuadraticB x y := by
    dsimp [l, rayExtensionParameter, s]
    field_simp
    ring
  have hinner : ⟪ballRayEndpoint x y, ballRayEndpoint x y⟫ =
      ⟪x, x⟫ + 2 * l * rayQuadraticB x y + l ^ 2 * rayQuadraticA x y := by
    simp only [ballRayEndpoint, rayQuadraticB, rayQuadraticA, l, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, real_inner_comm x (x - y)]
    simp only [RCLike.conj_to_real]
    ring
  have hkey : rayQuadraticA x y *
      (2 * l * rayQuadraticB x y + l ^ 2 * rayQuadraticA x y + rayQuadraticC x) = 0 := by
    linear_combination (l * rayQuadraticA x y + s + rayQuadraticB x y) * hl + hs2
  have hkey' := (mul_eq_zero.mp hkey).resolve_left ha.ne'
  have hnormsq : ‖ballRayEndpoint x y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    dsimp [rayQuadraticC] at hkey'
    linarith
  nlinarith [norm_nonneg (ballRayEndpoint x y)]

/-- If the through-point is already on the boundary and the origin is in the ball,
the outward ray endpoint is that through-point. -/
theorem ballRayEndpoint_boundary {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    ballRayEndpoint x y = x := by
  have hc : rayQuadraticC x = 0 := by simp [rayQuadraticC, hx]
  have hb : 0 ≤ rayQuadraticB x y := by
    have hr := rayQuadratic_identity x y
    have ha : 0 ≤ rayQuadraticA x y := real_inner_self_nonneg
    rw [hx] at hr
    nlinarith [norm_nonneg y]
  have hl : rayExtensionParameter x y = 0 := by
    simp only [rayExtensionParameter, rayDiscriminant, hc, mul_zero, sub_zero,
      Real.sqrt_sq hb, neg_add_cancel, zero_div]
  simp only [ballRayEndpoint, hl, zero_smul, add_zero]

/-- The ray map is continuous for a continuous map with no coincidences on the ball. -/
theorem ballRayEndpoint_continuous {f : E → E}
    (hf : ContinuousOn f (closedBall 0 1))
    (hne : ∀ x ∈ closedBall (0 : E) 1, f x ≠ x) :
    ContinuousOn (fun x => ballRayEndpoint x (f x)) (closedBall 0 1) := by
  have hu : ContinuousOn (fun x => x - f x) (closedBall 0 1) := continuousOn_id.sub hf
  have ha : ContinuousOn (fun x => ⟪x - f x, x - f x⟫) (closedBall 0 1) := hu.inner hu
  have hb : ContinuousOn (fun x => ⟪x, x - f x⟫) (closedBall 0 1) :=
    continuousOn_id.inner hu
  have hc : ContinuousOn (fun x : E => ⟪x, x⟫ - (1 : ℝ)) (closedBall 0 1) :=
    (continuousOn_id.inner continuousOn_id).sub continuousOn_const
  have hD := (hb.pow 2).sub (ha.mul hc)
  have hl := (hb.neg.add hD.sqrt).div ha (fun x hx => (rayQuadraticA_pos (hne x hx).symm).ne')
  exact continuousOn_id.add (hl.smul hu)

/-- There is no continuous retraction of a finite-dimensional ball onto its boundary.
This derives the obstruction independently from the proved Brouwer theorem. -/
theorem no_continuous_ball_retraction [FiniteDimensional ℝ E] {r : E → E}
    (hc : ContinuousOn r (closedBall 0 1))
    (hs : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1)
    (hi : ∀ x : E, ‖x‖ = 1 → r x = x) : False := by
  obtain ⟨x, hx, hfix⟩ := FixedPoint.brouwer_closedBall hc.neg (fun x hx => by
    rw [mem_closedBall_zero_iff]
    change ‖-r x‖ ≤ 1
    rw [norm_neg, hs x hx])
  change -r x = x at hfix
  have hxnorm : ‖x‖ = 1 := by
    calc
      ‖x‖ = ‖-r x‖ := congrArg norm hfix.symm
      _ = 1 := by rw [norm_neg, hs x hx]
  rw [hi x hxnorm] at hfix
  have hsmul : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hfix
  have hxzero : x = 0 := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  rw [hxzero, norm_zero] at hxnorm
  norm_num at hxnorm

/-- Figure A8.1's construction and contradiction, for the literal two-dimensional disk. -/
theorem figure_A8_1 {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContinuousOn f (closedBall 0 1)) (hm : Set.MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = x := by
  by_contra hn
  push Not at hn
  apply no_continuous_ball_retraction (ballRayEndpoint_continuous hf hn)
  · intro x hx
    exact ballRayEndpoint_norm (mem_closedBall_zero_iff.mp hx) (hn x hx).symm
  · intro x hx
    exact ballRayEndpoint_boundary hx
      (mem_closedBall_zero_iff.mp (hm (mem_closedBall_zero_iff.mpr hx.le)))

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Welfare and coalition blocking in the exchange exercises

Kreps I, Problem 14.1, p. 355. These native definitions specialize the coalition
and welfare notions used in Chapter 15 to economies without firms. Their logical
clauses agree with `ParetoEfficient` and `definition_15_7` there; no later chapter
is imported. Blocking permits weak gains for all members and a strict gain for one.
-/

namespace Kreps.GeneralEquilibrium

variable {H : Type*} [Fintype H] {k : ℕ}

/-- Pareto efficiency among all socially feasible allocations, including disposal. -/
def ExchangeEfficient (E : Economy H Empty k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ y, SociallyFeasible E y →
    (∀ h, E.utility h (x h) ≤ E.utility h (y h)) →
      ∀ h, E.utility h (y h) ≤ E.utility h (x h)

/-- A pure-exchange coalition can redistribute its own aggregate endowment. -/
def ExchangeCoalitionFeasible (E : Economy H Empty k) (S : Finset H)
    (y : H → Fin k → ℝ) : Prop :=
  (∀ h ∈ S, y h ∈ E.consumption h) ∧
    ∀ i, (∑ h ∈ S, y h i) ≤ ∑ h ∈ S, E.endowment h i

/-- The exchange core excludes every weakly improving coalition with a strict gainer. -/
def ExchangeCore (E : Economy H Empty k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ S : Finset H, S.Nonempty → ∀ y,
    ExchangeCoalitionFeasible E S y → (∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h)) →
      ∀ h ∈ S, E.utility h (y h) ≤ E.utility h (x h)

/-- The grand coalition makes every core allocation Pareto efficient. -/
theorem exchangeCore_efficient {E : Economy H Empty k} {x} (hx : ExchangeCore E x) :
    ExchangeEfficient E x := by
  refine ⟨hx.1, fun y hy hw h => ?_⟩
  obtain ⟨hy, z, hz, hc⟩ := hy
  exact hx.2 Finset.univ ⟨h, Finset.mem_univ _⟩ y
    ⟨fun j _ => hy j, by simpa using hc⟩ (fun j _ => hw j) h (Finset.mem_univ _)

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumers interested in different goods

Kreps I, Problem 14.1(b), p. 355. Each consumer owns ten units of each good and
cares only about the good with her own index. The unique efficient and core
allocation gives each consumer twenty units of her desired good. Equilibrium
prices are exactly the strictly positive multiples of `(1,1)`.
-/

namespace Kreps.GeneralEquilibrium

/-- The literal two-household special-good economy in Problem 14.1(b). -/
noncomputable def specialGoodsEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := fun h y => y h
  endowment := fun _ _ => 10
  endowment_mem := fun _ _ => by norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The southeast-corner allocation: all of each good goes to its interested consumer. -/
def specialGoodsAllocation (h i : Fin 2) : ℝ := if h = i then 20 else 0

/-- Alice's coordinates parameterize the literal twenty-by-twenty Edgeworth box. -/
def specialGoodsBoxAllocation (q : Fin 2 → ℝ) (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then q else fun i => 20 - q i

/-- Every point of the closed box gives a nonnegative no-waste allocation. -/
theorem specialGoods_box (q : Fin 2 → ℝ) :
    SociallyFeasible specialGoodsEconomy (specialGoodsBoxAllocation q) ↔
      q ∈ Set.Icc 0 (fun _ => 20) := by
  constructor
  · intro hx
    constructor
    · intro i
      simpa [specialGoodsEconomy, specialGoodsBoxAllocation] using hx.1 0 i
    · intro i
      have hh := hx.1 1 i
      change 0 ≤ specialGoodsBoxAllocation q 1 i at hh
      simp only [specialGoodsBoxAllocation, one_ne_zero, ite_false] at hh
      linarith
  · intro hq
    refine ⟨?_, Empty.elim, (fun f => nomatch f), ?_⟩
    · intro h i
      change 0 ≤ specialGoodsBoxAllocation q h i
      fin_cases h
      · exact hq.1 i
      · exact sub_nonneg.mpr (hq.2 i)
    · intro i
      norm_num [specialGoodsEconomy, specialGoodsBoxAllocation, Fin.sum_univ_two]

/-- In the box Alice has vertical indifference lines and Bob horizontal ones:
their utilities at Alice's box coordinate `q` are exactly `q₁` and `20-q₂`. -/
theorem specialGoods_box_utilities (q : Fin 2 → ℝ) :
    specialGoodsEconomy.utility 0 (specialGoodsBoxAllocation q 0) = q 0 ∧
      specialGoodsEconomy.utility 1 (specialGoodsBoxAllocation q 1) = 20 - q 1 := by
  simp [specialGoodsEconomy, specialGoodsBoxAllocation]

/-- The southeast-corner allocation uses precisely the available quantities. -/
theorem specialGoods_feasible : SociallyFeasible specialGoodsEconomy specialGoodsAllocation := by
  refine ⟨fun h i => ?_, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
  · dsimp [specialGoodsEconomy, specialGoodsAllocation]
    split_ifs <;> norm_num
  · fin_cases i <;> norm_num [specialGoodsAllocation, specialGoodsEconomy, Fin.sum_univ_two]

/-- No feasible allocation gives any consumer more than twenty of her desired good. -/
theorem specialGoods_feasible_bound {x : Fin 2 → Fin 2 → ℝ}
    (hx : SociallyFeasible specialGoodsEconomy x) (h : Fin 2) : x h h ≤ 20 := by
  obtain ⟨hm, z, hz, hc⟩ := hx
  have hc' := hc h
  norm_num [specialGoodsEconomy, Fin.sum_univ_two] at hc'
  fin_cases h
  · have hn := hm 1 0
    change 0 ≤ x 1 0 at hn
    change x 0 0 + x 1 0 ≤ 20 at hc'
    change x 0 0 ≤ 20
    linarith
  · have hn := hm 0 1
    change 0 ≤ x 0 1 at hn
    change x 0 1 + x 1 1 ≤ 20 at hc'
    change x 1 1 ≤ 20
    linarith

/-- If both consumers attain twenty, feasibility fixes every coordinate of the allocation. -/
theorem specialGoods_allocation_of_diagonal {x : Fin 2 → Fin 2 → ℝ}
    (hx : SociallyFeasible specialGoodsEconomy x) (hd : ∀ h, x h h = 20) :
    x = specialGoodsAllocation := by
  obtain ⟨hm, z, hz, hc⟩ := hx
  have h0 := hc 0
  have h1 := hc 1
  simp [specialGoodsEconomy, Fin.sum_univ_two] at h0 h1
  have hn01 : 0 ≤ x 0 1 := hm 0 1
  have hn10 : 0 ≤ x 1 0 := hm 1 0
  have hd0 := hd 0
  have hd1 := hd 1
  funext h i
  fin_cases h <;> fin_cases i <;> simp only [specialGoodsAllocation, ite_true, ite_false,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero] <;> linarith

/-- The entire Pareto-efficient set in the pathological Edgeworth box is one corner. -/
theorem specialGoods_efficient_iff (x : Fin 2 → Fin 2 → ℝ) :
    ExchangeEfficient specialGoodsEconomy x ↔ x = specialGoodsAllocation := by
  constructor
  · intro hx
    apply specialGoods_allocation_of_diagonal hx.1
    intro h
    apply le_antisymm (specialGoods_feasible_bound hx.1 h)
    have hh := hx.2 specialGoodsAllocation specialGoods_feasible
      (fun j => by simpa [specialGoodsEconomy, specialGoodsAllocation] using
        specialGoods_feasible_bound hx.1 j) h
    simpa [specialGoodsEconomy, specialGoodsAllocation] using hh
  · rintro rfl
    refine ⟨specialGoods_feasible, fun y hy _ h => ?_⟩
    simpa [specialGoodsEconomy, specialGoodsAllocation] using specialGoods_feasible_bound hy h

/-- A coalition cannot allocate more than twenty units of any good to one member. -/
theorem specialGoods_coalition_bound {S : Finset (Fin 2)} {y : Fin 2 → Fin 2 → ℝ}
    (hy : ExchangeCoalitionFeasible specialGoodsEconomy S y) {h : Fin 2} (hh : h ∈ S) :
    y h h ≤ 20 := by
  have hs : y h h ≤ ∑ j ∈ S, y j h :=
    Finset.single_le_sum (fun j hj => hy.1 j hj h) hh
  have hc := hy.2 h
  have hcard : S.card ≤ 2 := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hsum : (∑ j ∈ S, specialGoodsEconomy.endowment j h) ≤ 20 := by
    simp only [specialGoodsEconomy, Finset.sum_const, nsmul_eq_mul]
    have hn : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  exact hs.trans (hc.trans hsum)

/-- The complete core answer to Problem 14.1(b), without a no-disposal restriction. -/
theorem problem_14_1b_core (x : Fin 2 → Fin 2 → ℝ) :
    ExchangeCore specialGoodsEconomy x ↔ x = specialGoodsAllocation := by
  constructor
  · intro hx
    exact (specialGoods_efficient_iff x).mp (exchangeCore_efficient hx)
  · rintro rfl
    refine ⟨specialGoods_feasible, fun S _ y hy _ h hh => ?_⟩
    simpa [specialGoodsEconomy, specialGoodsAllocation] using specialGoods_coalition_bound hy hh

/-- Each household strictly desires its indexed good on the full nonnegative orthant. -/
theorem specialGoods_desirable (h : Fin 2) :
    StrictlyDesirableGood (specialGoodsEconomy.consumption h)
      (specialGoodsEconomy.utility h) h := by
  intro y hy t ht
  constructor
  · intro j
    change 0 ≤ y j + t * (Pi.single h (1 : ℝ) : Fin 2 → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht.le (by by_cases hj : j = h <;> simp [hj]))
  · simpa [specialGoodsEconomy] using lt_add_of_pos_right (y h) ht

/-- The literal economy's equilibrium prices are strictly positive in both goods. -/
theorem specialGoods_prices_positive {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) : ∀ i, 0 < p i :=
  fun i => proposition_14_5_part1 he (specialGoods_desirable i)

/-- At an equilibrium each consumer spends all wealth on her one desired good. -/
theorem specialGoods_demand_value {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) (h : Fin 2) :
    p h * x h h = 10 * (p 0 + p 1) := by
  have hp := specialGoods_prices_positive he
  let w := 10 * (p 0 + p 1)
  have hw : 0 < w := mul_pos (by norm_num) (add_pos (hp 0) (hp 1))
  let y : Fin 2 → ℝ := Pi.single h (w / p h)
  have hy : y ∈ specialGoodsEconomy.consumption h := by
    intro i
    dsimp [y]
    by_cases hi : i = h
    · subst i; simpa using (div_pos hw (hp h)).le
    · simp [hi]
  have hwealth : wealth specialGoodsEconomy p z h = w := by
    simp [wealth, specialGoodsEconomy, dotProduct, Fin.sum_univ_two, w]
    ring
  have hb : p ⬝ᵥ y ≤ wealth specialGoodsEconomy p z h := by
    rw [hwealth]
    dsimp [y]
    rw [dotProduct_single, mul_div_cancel₀ _ (hp h).ne']
  have ho := he.consumer_optimal h y hy hb
  change y h ≤ x h h at ho
  simp only [y, Pi.single_eq_same] at ho
  have hlow : w ≤ p h * x h h := by
    have hh := (div_le_iff₀ (hp h)).mp ho
    nlinarith
  have hbudget := he.budget h
  rw [hwealth] at hbudget
  have hupper : p h * x h h ≤ p ⬝ᵥ x h :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i).le (he.consumption_mem h i))
      (Finset.mem_univ h)
  exact le_antisymm (hupper.trans hbudget) hlow

/-- Market clearing forces the two prices to coincide. -/
theorem specialGoods_prices_equal {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) : p 0 = p 1 := by
  have hp := specialGoods_prices_positive he
  have h0 := specialGoods_demand_value he 0
  have h1 := specialGoods_demand_value he 1
  have hb0 := specialGoods_feasible_bound he.sociallyFeasible 0
  have hb1 := specialGoods_feasible_bound he.sociallyFeasible 1
  have hm0 := mul_le_mul_of_nonneg_left hb0 (hp 0).le
  have hm1 := mul_le_mul_of_nonneg_left hb1 (hp 1).le
  linarith

/-- Every equilibrium allocation is the southeast corner. -/
theorem specialGoods_equilibrium_allocation {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) : x = specialGoodsAllocation := by
  have hp := specialGoods_prices_positive he
  have heq := specialGoods_prices_equal he
  apply specialGoods_allocation_of_diagonal he.sociallyFeasible
  intro h
  have hd := specialGoods_demand_value he h
  have hc : p 0 = p h := by fin_cases h <;> simp [heq]
  rw [← heq, hc] at hd
  have hh : p h * x h h = p h * 20 := by linarith
  exact (mul_left_cancel₀ (hp h).ne' hh)

/-- The complete equilibrium characterization for the literal special-good economy. -/
theorem problem_14_1b_equilibrium (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (z : Empty → Fin 2 → ℝ) :
    WalrasianEquilibrium specialGoodsEconomy p x z ↔
      0 < p 0 ∧ p 1 = p 0 ∧ x = specialGoodsAllocation := by
  constructor
  · intro he
    exact ⟨specialGoods_prices_positive he 0, (specialGoods_prices_equal he).symm,
      specialGoods_equilibrium_allocation he⟩
  · rintro ⟨hp, heq, rfl⟩
    refine ⟨specialGoods_feasible.1, ?_, ?_, (fun f => nomatch f),
      (fun f => nomatch f), ?_⟩
    · intro h
      fin_cases h <;> simp [wealth, specialGoodsEconomy, specialGoodsAllocation,
        dotProduct, Fin.sum_univ_two, heq] <;> linarith
    · intro h y hy hb
      change y h ≤ specialGoodsAllocation h h
      simp only [specialGoodsAllocation, ite_true]
      have hbudget : p 0 * (y 0 + y 1) ≤ 20 * p 0 := by
        simp only [wealth, specialGoodsEconomy, dotProduct, Fin.sum_univ_two] at hb
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, heq] at hb
        nlinarith
      have hsum : y 0 + y 1 ≤ 20 := by nlinarith
      have hn0 : 0 ≤ y 0 := hy 0
      have hn1 : 0 ≤ y 1 := hy 1
      fin_cases h
      · change y 0 ≤ 20
        linarith
      · change y 1 ≤ 20
        linarith
    · intro i
      fin_cases i <;> norm_num [specialGoodsAllocation, specialGoodsEconomy, Fin.sum_univ_two]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Logarithmic demands for the literal exchange exercises

Kreps I, Problem 14.2, p. 355. Logarithms are evaluated on the strictly positive
consumption domain. The elementary tangent inequalities adapt the four lemmas in
Chapter 15's `LogSupport.lean`, revision `6bc0e45b7758f02d56449ad9ebf6c6b8572b4ddd`.
The expenditure-share calculation agrees with Chapter 3's positive logarithmic
demand formula; here it is expressed in the ambient coordinates of `Economy`.
-/

namespace Kreps.GeneralEquilibrium

variable {k : ℕ}

/-- The domain of the ordinary unshifted logarithmic utility in the exercise. -/
def positiveLogDomain (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 < x i}

/-- A weighted sum of ordinary logarithms, restricted to `positiveLogDomain`. -/
noncomputable def logExchangeUtility (a x : Fin k → ℝ) : ℝ :=
  ∑ i, a i * Real.log (x i)

/-- A positive logarithm lies below its tangent line. -/
theorem logExchange_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- The logarithmic tangent bound is strict away from its contact point. -/
theorem logExchange_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    Real.log b - Real.log a < (b - a) / a := by
  have hdiv : b / a ≠ 1 := fun he => hne ((div_eq_one_iff_eq ha.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- Weighted supporting inequalities prove global logarithmic optimality. -/
theorem logExchange_support {a x y : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hx : x ∈ positiveLogDomain k) (hy : y ∈ positiveLogDomain k)
    (hb : ∑ i, (a i / x i) * (y i - x i) ≤ 0) :
    logExchangeUtility a y ≤ logExchangeUtility a x := by
  have hh : ∑ i, a i * (Real.log (y i) - Real.log (x i)) ≤
      ∑ i, (a i / x i) * (y i - x i) := by
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (logExchange_tangent (hx i) (hy i)) (ha i).le using 1
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hh hb
  exact hh.trans hb |> sub_nonpos.mp

/-- The support is strict whenever a positive-weight coordinate differs. -/
theorem logExchange_support_strict {a x y : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    (hx : x ∈ positiveLogDomain k) (hy : y ∈ positiveLogDomain k)
    (hb : ∑ i, (a i / x i) * (y i - x i) ≤ 0) (hne : y ≠ x) :
    logExchangeUtility a y < logExchangeUtility a x := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := Function.ne_iff.mp hne
  have hh : ∑ i, a i * (Real.log (y i) - Real.log (x i)) <
      ∑ i, (a i / x i) * (y i - x i) := by
    apply Finset.sum_lt_sum
    · intro i _
      convert mul_le_mul_of_nonneg_left (logExchange_tangent (hx i) (hy i)) (ha i).le using 1
      ring
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      convert mul_lt_mul_of_pos_left (logExchange_tangent_strict (hx j) (hy j) hj)
        (ha j) using 1
      ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hh hb
  exact sub_neg.mp (hh.trans_le hb)

/-- Raising any positive-weight good raises logarithmic utility. -/
theorem logExchange_desirable {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (j : Fin k) :
    StrictlyDesirableGood (positiveLogDomain k) (logExchangeUtility a) j := by
  intro y hy t ht
  refine ⟨?_, ?_⟩
  · intro i
    change 0 < y i + t * (Pi.single j (1 : ℝ) : Fin k → ℝ) i
    exact add_pos_of_pos_of_nonneg (hy i)
      (mul_nonneg ht.le (by by_cases hi : i = j <;> simp [hi]))
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = j
      · subst i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (hy j) (le_add_of_nonneg_right ht.le)) (ha j).le
      · simp [hi]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (hy j) (lt_add_of_pos_right _ ht)) (ha j)

/-- The normalized expenditure-share bundle. -/
noncomputable def logShareBundle (a p : Fin k → ℝ) (w : ℝ) : Fin k → ℝ :=
  fun i => a i * w / p i

/-- Positive weights, wealth and prices put the share bundle in the logarithmic domain. -/
theorem logShareBundle_positive {a p : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w) :
    logShareBundle a p w ∈ positiveLogDomain k :=
  fun i => div_pos (mul_pos (ha i) hw) (hp i)

/-- Each coordinate receives exactly its utility weight's share of wealth. -/
theorem logShareBundle_value {a p : Fin k → ℝ} {w : ℝ} (hp : ∀ i, 0 < p i) (i : Fin k) :
    p i * logShareBundle a p w i = a i * w := by
  exact mul_div_cancel₀ _ (hp i).ne'

/-- Weights summing to one make the share bundle exhaust wealth. -/
theorem logShareBundle_budget {a p : Fin k → ℝ} {w : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, a i = 1) : p ⬝ᵥ logShareBundle a p w = w := by
  simp only [dotProduct, logShareBundle_value hp, ← Finset.sum_mul, hs, one_mul]

/-- The gradient at the share bundle is price divided by wealth. -/
theorem logShareBundle_gradient {a p : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w) (i : Fin k) :
    a i / logShareBundle a p w i = p i / w := by
  dsimp [logShareBundle]
  field_simp [(ha i).ne', (hp i).ne', hw.ne']

/-- Any affordable positive bundle lies below the share bundle's supporting hyperplane. -/
theorem logShareBundle_support {a p y : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hb : p ⬝ᵥ y ≤ w) :
    ∑ i, (a i / logShareBundle a p w i) * (y i - logShareBundle a p w i) ≤ 0 := by
  simp only [logShareBundle_gradient ha hp hw]
  have he : (∑ i, (p i / w) * (y i - logShareBundle a p w i)) =
      (p ⬝ᵥ y - p ⬝ᵥ logShareBundle a p w) / w := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, logShareBundle_budget hp hs]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hw.le

/-- The share bundle maximizes utility over the complete positive budget. -/
theorem logShareBundle_optimal {a p y : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hy : y ∈ positiveLogDomain k) (hb : p ⬝ᵥ y ≤ w) :
    logExchangeUtility a y ≤ logExchangeUtility a (logShareBundle a p w) :=
  logExchange_support ha (logShareBundle_positive ha hp hw) hy
    (logShareBundle_support ha hp hw hs hb)

/-- Every global optimizer is the explicit share bundle; no first-order condition is assumed. -/
theorem logShareBundle_unique {a p x : Fin k → ℝ} {w : ℝ}
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hs : ∑ i, a i = 1) (hx : x ∈ positiveLogDomain k) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y ∈ positiveLogDomain k, p ⬝ᵥ y ≤ w →
      logExchangeUtility a y ≤ logExchangeUtility a x) : x = logShareBundle a p w := by
  by_contra hn
  have hstrict := logExchange_support_strict ha (logShareBundle_positive ha hp hw) hx
    (logShareBundle_support ha hp hw hs hb) hn
  exact not_lt_of_ge
    (ho _ (logShareBundle_positive ha hp hw) (logShareBundle_budget hp hs).le) hstrict

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Alice and Bob's logarithmic exchange economy

Kreps I, Problem 14.2, p. 355. Alice's weights are `(0.4,0.6)` and Bob's are
`(0.5,0.5)`, with endowments `(10,10)` and `(5,10)`. The full equilibrium set,
including the positive price scale, is derived from primitive consumer optimality.
Ordinary logarithms are used only on their strictly positive consumption domain,
as in Chapter 3's positive logarithmic demand problem.
-/

namespace Kreps.GeneralEquilibrium

/-- The literal utility coefficients, represented by exact rational real numbers. -/
noncomputable def aliceBobWeights (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then ![2 / 5, 3 / 5] else ![1 / 2, 1 / 2]

/-- The unequal endowments specified in Problem 14.2. -/
def aliceBobEndowment (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then ![10, 10] else ![5, 10]

/-- Both logarithmic utility weights are positive. -/
theorem aliceBobWeights_positive (h i : Fin 2) : 0 < aliceBobWeights h i := by
  fin_cases h <;> fin_cases i <;> norm_num [aliceBobWeights]

/-- Each consumer's utility weights sum to one. -/
theorem aliceBobWeights_sum (h : Fin 2) : ∑ i, aliceBobWeights h i = 1 := by
  fin_cases h <;> norm_num [aliceBobWeights, Fin.sum_univ_two]

/-- The literal exchange economy with the true domain of its ordinary logarithms. -/
noncomputable def aliceBobEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => positiveLogDomain 2
  utility := fun h => logExchangeUtility (aliceBobWeights h)
  endowment := aliceBobEndowment
  endowment_mem := by
    intro h i
    fin_cases h <;> fin_cases i <;> norm_num [aliceBobEndowment]
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The unique equilibrium consumption allocation. -/
noncomputable def aliceBobAllocation (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then ![70 / 9, 210 / 17] else ![65 / 9, 130 / 17]

/-- Logarithmic monotonicity forces every equilibrium price to be strictly positive. -/
theorem aliceBob_prices_positive {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) : ∀ i, 0 < p i := by
  intro i
  exact proposition_14_5_part1 he (h := 0)
    (logExchange_desirable (aliceBobWeights_positive 0) i)

/-- Positive prices give strictly positive wealth to both endowed consumers. -/
theorem aliceBob_wealth_positive {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (z : Empty → Fin 2 → ℝ) (h : Fin 2) : 0 < wealth aliceBobEconomy p z h := by
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases h <;> norm_num [wealth, aliceBobEconomy, aliceBobEndowment, dotProduct,
    Fin.sum_univ_two] <;> positivity

/-- Equilibrium optimality implies the full expenditure-share demand formula. -/
theorem aliceBob_equilibrium_demand {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) (h : Fin 2) :
    x h = logShareBundle (aliceBobWeights h) p (wealth aliceBobEconomy p z h) :=
  logShareBundle_unique (aliceBobWeights_positive h) (aliceBob_prices_positive he)
    (aliceBob_wealth_positive (aliceBob_prices_positive he) z h)
    (aliceBobWeights_sum h) (he.consumption_mem h) (he.budget h) (he.consumer_optimal h)

/-- The four equilibrium expenditure equations, prior to imposing market clearing. -/
theorem aliceBob_equilibrium_values {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) (h i : Fin 2) :
    p i * x h i = aliceBobWeights h i * wealth aliceBobEconomy p z h := by
  rw [aliceBob_equilibrium_demand he h]
  exact logShareBundle_value (aliceBob_prices_positive he) i

/-- Both market inequalities force the unique relative price, `p₁/p₂ = 18/17`. -/
theorem aliceBob_equilibrium_price_ratio {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) : 17 * p 0 = 18 * p 1 := by
  have hp := aliceBob_prices_positive he
  have h00 := aliceBob_equilibrium_values he 0 0
  have h10 := aliceBob_equilibrium_values he 1 0
  have h01 := aliceBob_equilibrium_values he 0 1
  have h11 := aliceBob_equilibrium_values he 1 1
  norm_num [aliceBobWeights, wealth, aliceBobEconomy, aliceBobEndowment,
    dotProduct, Fin.sum_univ_two] at h00 h10 h01 h11
  have hc0 : x 0 0 + x 1 0 ≤ 15 := by
    have hh := he.clearing 0
    norm_num [aliceBobEconomy, aliceBobEndowment, Fin.sum_univ_two] at hh
    exact hh
  have hc1 : x 0 1 + x 1 1 ≤ 20 := by
    have hh := he.clearing 1
    norm_num [aliceBobEconomy, aliceBobEndowment, Fin.sum_univ_two] at hh
    exact hh
  have hm0 := mul_le_mul_of_nonneg_left hc0 (hp 0).le
  have hm1 := mul_le_mul_of_nonneg_left hc1 (hp 1).le
  nlinarith

/-- The equilibrium allocation is fixed, independently of the positive price scale. -/
theorem aliceBob_equilibrium_allocation {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) : x = aliceBobAllocation := by
  have hp := aliceBob_prices_positive he
  have hr := aliceBob_equilibrium_price_ratio he
  funext h i
  have hv := aliceBob_equilibrium_values he h i
  apply mul_left_cancel₀ (hp i).ne'
  fin_cases h <;> fin_cases i <;>
    norm_num [aliceBobWeights, wealth, aliceBobEconomy, aliceBobEndowment,
      dotProduct, Fin.sum_univ_two] at hv
  · change p 0 * x 0 0 = p 0 * (70 / 9)
    nlinarith
  · change p 1 * x 0 1 = p 1 * (210 / 17)
    nlinarith
  · change p 0 * x 1 0 = p 0 * (65 / 9)
    nlinarith
  · change p 1 * x 1 1 = p 1 * (130 / 17)
    nlinarith

/-- At the representative prices `(18,17)`, the explicit allocation is equilibrium. -/
theorem aliceBob_representative_equilibrium (z : Empty → Fin 2 → ℝ) :
    WalrasianEquilibrium aliceBobEconomy ![18, 17] aliceBobAllocation z := by
  have hp : ∀ i : Fin 2, 0 < (![18, 17] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hd (h : Fin 2) : aliceBobAllocation h =
      logShareBundle (aliceBobWeights h) ![18, 17] (wealth aliceBobEconomy ![18, 17] z h) := by
    funext i
    fin_cases h <;> fin_cases i <;> norm_num [aliceBobAllocation, aliceBobWeights,
      logShareBundle, wealth, aliceBobEconomy, aliceBobEndowment, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h
    rw [hd h]
    exact logShareBundle_positive (aliceBobWeights_positive h) hp
      (aliceBob_wealth_positive hp z h)
  · intro h
    rw [hd h]
    exact (logShareBundle_budget hp (aliceBobWeights_sum h)).le
  · intro h y hy hb
    change logExchangeUtility (aliceBobWeights h) y ≤
      logExchangeUtility (aliceBobWeights h) (aliceBobAllocation h)
    rw [hd h]
    exact logShareBundle_optimal (aliceBobWeights_positive h) hp
      (aliceBob_wealth_positive hp z h) (aliceBobWeights_sum h) hy hb
  · intro i
    fin_cases i <;> norm_num [aliceBobAllocation, aliceBobEconomy, aliceBobEndowment,
      Fin.sum_univ_two]

/-- **Problem 14.2:** every equilibrium, and every positive price rescaling of the solution. -/
theorem problem_14_2 (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (z : Empty → Fin 2 → ℝ) :
    WalrasianEquilibrium aliceBobEconomy p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![18 * t, 17 * t] ∧ x = aliceBobAllocation := by
  constructor
  · intro he
    refine ⟨p 0 / 18, div_pos (aliceBob_prices_positive he 0) (by norm_num), ?_,
      aliceBob_equilibrium_allocation he⟩
    have hr := aliceBob_equilibrium_price_ratio he
    funext i
    fin_cases i
    · change p 0 = 18 * (p 0 / 18)
      ring
    · change p 1 = 17 * (p 0 / 18)
      linarith
  · rintro ⟨t, ht, rfl, rfl⟩
    have he := proposition_14_4a (aliceBob_representative_equilibrium z) ht
    convert he using 1
    funext i
    fin_cases i <;> simp <;> ring

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strictly concave preferences for the Edgeworth examples

Kreps I, Problem 14.1(a), p. 355. Two negative exponential terms give continuous,
strictly increasing and strictly concave utilities when the nonnegative linear
features jointly distinguish bundles. These general supporting inequalities are
used to certify the literal boundary and interior efficiency constructions.
-/

namespace Kreps.GeneralEquilibrium

variable {k : ℕ}

/-- A positive weighted sum of two negative exponentials of linear consumption features. -/
noncomputable def twoExpUtility (a b : Fin k → ℝ) (c : ℝ) (x : Fin k → ℝ) : ℝ :=
  -Real.exp (-(a ⬝ᵥ x)) - c * Real.exp (-(b ⬝ᵥ x))

/-- The two-feature utility is continuous on the entire commodity space. -/
theorem twoExpUtility_continuous (a b : Fin k → ℝ) (c : ℝ) :
    Continuous (twoExpUtility a b c) := by unfold twoExpUtility; fun_prop

/-- An exponential term obeys its global supporting-line inequality. -/
theorem negativeExp_support (s t : ℝ) :
    -Real.exp (-s) + Real.exp (-t) ≤ Real.exp (-t) * (s - t) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s))
    (Real.exp_pos (-t)).le
  have he : Real.exp (-t) * Real.exp (t - s) = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  nlinarith

/-- Both feature gradients support the complete utility, without a local approximation. -/
theorem twoExpUtility_support (a b : Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x y : Fin k → ℝ) :
    twoExpUtility a b c y - twoExpUtility a b c x ≤
      Real.exp (-(a ⬝ᵥ x)) * (a ⬝ᵥ (y - x)) +
        c * Real.exp (-(b ⬝ᵥ x)) * (b ⬝ᵥ (y - x)) := by
  have ha := negativeExp_support (a ⬝ᵥ y) (a ⬝ᵥ x)
  have hb := mul_le_mul_of_nonneg_left (negativeExp_support (b ⬝ᵥ y) (b ⬝ᵥ x)) hc
  simp only [twoExpUtility, dotProduct_sub]
  nlinarith

/-- Distinguishing linear features make the utility strictly concave. -/
theorem twoExpUtility_strictConcave (a b : Fin k → ℝ) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ x y : Fin k → ℝ, a ⬝ᵥ x = a ⬝ᵥ y → b ⬝ᵥ x = b ⬝ᵥ y → x = y) :
    StrictConcaveOn ℝ Set.univ (twoExpUtility a b c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy s t hs ht hst
  have ha := convexOn_exp.2 (Set.mem_univ (-(a ⬝ᵥ x)))
    (Set.mem_univ (-(a ⬝ᵥ y))) hs.le ht.le hst
  have hb := convexOn_exp.2 (Set.mem_univ (-(b ⬝ᵥ x)))
    (Set.mem_univ (-(b ⬝ᵥ y))) hs.le ht.le hst
  have hlin (v : Fin k → ℝ) : -(v ⬝ᵥ (s • x + t • y)) =
      s * -(v ⬝ᵥ x) + t * -(v ⬝ᵥ y) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  simp only [smul_eq_mul] at ha hb
  simp only [twoExpUtility, hlin, smul_eq_mul]
  by_cases he : a ⬝ᵥ x = a ⬝ᵥ y
  · have hn : -(b ⬝ᵥ x) ≠ -(b ⬝ᵥ y) := by
      intro hh
      exact hxy (hsep x y he (neg_injective hh))
    have hh := strictConvexOn_exp.2 (Set.mem_univ (-(b ⬝ᵥ x)))
      (Set.mem_univ (-(b ⬝ᵥ y))) hn hs ht hst
    simp only [smul_eq_mul] at hh
    have hh' := mul_lt_mul_of_pos_left hh hc
    nlinarith
  · have hh := strictConvexOn_exp.2 (Set.mem_univ (-(a ⬝ᵥ x)))
      (Set.mem_univ (-(a ⬝ᵥ y))) (fun hh => he (neg_injective hh)) hs ht hst
    simp only [smul_eq_mul] at hh
    have hb' := mul_le_mul_of_nonneg_left hb hc.le
    nlinarith

/-- Nonnegative features preserve the bundle order in their utility values. -/
theorem twoExpUtility_monotone {a b : Fin k → ℝ} {c : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) :
    Monotone (twoExpUtility a b c) := by
  intro x y hxy
  have ha' : a ⬝ᵥ x ≤ a ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxy i) (ha i))
  have hb' : b ⬝ᵥ x ≤ b ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxy i) (hb i))
  have hea := Real.exp_le_exp.mpr (neg_le_neg ha')
  have heb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb')) hc
  dsimp [twoExpUtility]
  linarith

/-- Strict bundle improvement strictly raises utility when the nonnegative features
assign a positive coefficient to every good. -/
theorem twoExpUtility_strictMono {a b : Fin k → ℝ} {c : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 < c)
    (hcover : ∀ i, 0 < a i ∨ 0 < b i) : StrictMono (twoExpUtility a b c) := by
  intro x y hxy
  have hle : x ≤ y := hxy.le
  obtain ⟨j, hj⟩ : ∃ j, x j < y j := by
    by_contra hn
    push Not at hn
    exact hxy.ne (le_antisymm hle hn)
  have ha' : a ⬝ᵥ x ≤ a ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha i))
  have hb' : b ⬝ᵥ x ≤ b ⬝ᵥ y :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hb i))
  rcases hcover j with haj | hbj
  · have hs : a ⬝ᵥ x < a ⬝ᵥ y := Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj haj⟩
    have hea := Real.exp_lt_exp.mpr (neg_lt_neg hs)
    have heb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb')) hc.le
    dsimp [twoExpUtility]
    linarith
  · have hs : b ⬝ᵥ x < b ⬝ᵥ y := Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hb i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj hbj⟩
    have hea := Real.exp_le_exp.mpr (neg_le_neg ha')
    have heb := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hs)) hc
    dsimp [twoExpUtility]
    linarith

/-- Strict concavity yields the exact strict quasi-concavity inequality for preferences. -/
theorem strictConcave_strictPreferenceMix {u : (Fin k → ℝ) → ℝ}
    (hu : StrictConcaveOn ℝ Set.univ u) {x y : Fin k → ℝ} (hxy : x ≠ y)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    min (u x) (u y) < u (t • x + (1 - t) • y) := by
  have hh : t • u x + (1 - t) • u y < u (t • x + (1 - t) • y) :=
    hu.2 (Set.mem_univ x) (Set.mem_univ y) hxy ht (by linarith) (by ring)
  have hm0 := mul_le_mul_of_nonneg_left (min_le_left (u x) (u y)) ht.le
  have hm1 := mul_le_mul_of_nonneg_left (min_le_right (u x) (u y))
    (show 0 ≤ 1 - t by linarith)
  simp only [smul_eq_mul] at hh
  nlinarith

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Unit Edgeworth boxes and global welfare certificates

Kreps I, Problem 14.1(a), p. 355. The economy has one aggregate unit of each good
and nonnegative consumption. Global supporting inequalities certify efficiency,
including boundary allocations, without assuming an interior tangency condition.
-/

namespace Kreps.GeneralEquilibrium

/-- A two-person exchange economy with equal half-unit endowments and prescribed utilities. -/
noncomputable def unitBoxEconomy (u : Fin 2 → (Fin 2 → ℝ) → ℝ) :
    Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := u
  endowment := fun _ _ => 1 / 2
  endowment_mem := fun _ _ => by norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The first consumer's bundle locates a no-waste allocation in the unit box. -/
def unitBoxAllocation (q : Fin 2 → ℝ) (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then q else fun i => 1 - q i

/-- Feasibility in this economy is exactly coordinate nonnegativity and the unit resource bound. -/
theorem unitBox_feasible_iff (u : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    SociallyFeasible (unitBoxEconomy u) x ↔
      (∀ h i, 0 ≤ x h i) ∧ ∀ i, x 0 i + x 1 i ≤ 1 := by
  constructor
  · rintro ⟨hm, z, hz, hc⟩
    refine ⟨hm, fun i => ?_⟩
    have hh := hc i
    norm_num [unitBoxEconomy, Fin.sum_univ_two] at hh
    exact hh
  · rintro ⟨hm, hc⟩
    refine ⟨hm, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
    simpa [unitBoxEconomy, Fin.sum_univ_two] using hc i

/-- Every closed-box coordinate defines a feasible allocation without waste. -/
theorem unitBoxAllocation_feasible (u : Fin 2 → (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ Set.Icc 0 1) : SociallyFeasible (unitBoxEconomy u) (unitBoxAllocation q) := by
  apply (unitBox_feasible_iff u _).mpr
  constructor
  · intro h i
    fin_cases h
    · exact hq.1 i
    · exact sub_nonneg.mpr (hq.2 i)
  · intro i
    simp [unitBoxAllocation]

/-- A positive weighted global welfare maximum is Pareto efficient. -/
theorem unitBox_efficiency_of_welfare {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → Fin 2 → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : SociallyFeasible (unitBoxEconomy u) x)
    (hw : ∀ y, SociallyFeasible (unitBoxEconomy u) y →
      a * (u 0 (y 0) - u 0 (x 0)) + (u 1 (y 1) - u 1 (x 1)) ≤ 0) :
    ExchangeEfficient (unitBoxEconomy u) x := by
  refine ⟨hx, fun y hy hg h => ?_⟩
  have hw' := hw y hy
  have h0 : 0 ≤ u 0 (y 0) - u 0 (x 0) := sub_nonneg.mpr (hg 0)
  have h1 : 0 ≤ u 1 (y 1) - u 1 (x 1) := sub_nonneg.mpr (hg 1)
  have hm := mul_nonneg ha.le h0
  have hu0 : u 0 (y 0) ≤ u 0 (x 0) := by
    have hh : a * (u 0 (y 0) - u 0 (x 0)) ≤ 0 := by linarith
    apply sub_nonpos.mp
    by_contra hn
    exact not_lt_of_ge hh (mul_pos ha (lt_of_not_ge hn))
  have hu1 : u 1 (y 1) ≤ u 1 (x 1) := by linarith
  fin_cases h
  · exact hu0
  · exact hu1

/-- Two consumers with equal positive-weighted supporting gradients share a global
supporting price and therefore form an efficient no-waste allocation. -/
theorem unitBox_efficiency_of_common_support {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    {q p : Fin 2 → ℝ} {a : ℝ} (ha : 0 < a) (hq : q ∈ Set.Icc 0 1)
    (hp : ∀ i, 0 ≤ p i)
    (h0 : ∀ y, 0 ≤ y → a * (u 0 y - u 0 q) ≤ p ⬝ᵥ (y - q))
    (h1 : ∀ y, 0 ≤ y → u 1 y - u 1 (fun i => 1 - q i) ≤
      p ⬝ᵥ (y - (fun i => 1 - q i))) :
    ExchangeEfficient (unitBoxEconomy u) (unitBoxAllocation q) := by
  apply unitBox_efficiency_of_welfare ha (unitBoxAllocation_feasible u hq)
  intro y hy
  obtain ⟨hy, hc⟩ := (unitBox_feasible_iff u y).mp hy
  have hu0 := h0 (y 0) (hy 0)
  have hu1 := h1 (y 1) (hy 1)
  have hb : p ⬝ᵥ (y 0 - q) + p ⬝ᵥ (y 1 - (fun i => 1 - q i)) ≤ 0 := by
    have he : p ⬝ᵥ (y 0 - q) + p ⬝ᵥ (y 1 - (fun i => 1 - q i)) =
        ∑ i, p i * (y 0 i + y 1 i - 1) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, Pi.sub_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i)
      (sub_nonpos.mpr (hc i)))
  change a * (u 0 (y 0) - u 0 q) + (u 1 (y 1) - u 1 (fun i => 1 - q i)) ≤ 0
  linarith

/-- A pair of global supporting gradients certifies the southeast corner whenever
the first consumer's willingness to exchange good two for good one is at least the second's. -/
theorem unitBox_corner_of_support {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    {g0 g1 : Fin 2 → ℝ} (hg00 : 0 < g0 0) (hg10 : 0 < g1 0) (hg11 : 0 ≤ g1 1)
    (hr : g1 0 * g0 1 ≤ g1 1 * g0 0)
    (h0 : ∀ y, 0 ≤ y → u 0 y - u 0 ![1, 0] ≤ g0 0 * (y 0 - 1) + g0 1 * y 1)
    (h1 : ∀ y, 0 ≤ y → u 1 y - u 1 ![0, 1] ≤ g1 0 * y 0 + g1 1 * (y 1 - 1)) :
    ExchangeEfficient (unitBoxEconomy u) (unitBoxAllocation ![1, 0]) := by
  let a := g1 0 / g0 0
  have ha : 0 < a := div_pos hg10 hg00
  have ha0 : a * g0 0 = g1 0 := div_mul_cancel₀ _ hg00.ne'
  have ha1 : a * g0 1 ≤ g1 1 := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ hg00]
    exact hr
  apply unitBox_efficiency_of_common_support ha
    (by constructor <;> intro i <;> fin_cases i <;> norm_num)
    (p := g1) (by
      intro i
      fin_cases i
      · exact hg10.le
      · exact hg11)
  · intro y hy
    have hh := mul_le_mul_of_nonneg_left (h0 y hy) ha.le
    have hm := mul_le_mul_of_nonneg_right ha1 (hy 1)
    have he : a * (g0 0 * (y 0 - 1) + g0 1 * y 1) =
        g1 0 * (y 0 - 1) + (a * g0 1) * y 1 := by rw [← ha0]; ring
    rw [he] at hh
    norm_num [dotProduct, Fin.sum_univ_two]
    linarith
  · intro y hy
    have hh := h1 y hy
    have hv : (fun i : Fin 2 => 1 - (![1, 0] : Fin 2 → ℝ) i) = ![0, 1] := by
      funext i
      fin_cases i <;> norm_num
    rw [hv]
    convert hh using 1
    simp [dotProduct, Fin.sum_univ_two]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strictly convex preferences with only boundary-efficient divisions

Kreps I, Problem 14.1(a), first request, p. 355. Consumers have strictly increasing,
strictly concave negative-exponential utility and opposite favored goods. Every
efficient no-waste division lies on the south or east edge of the unit box. The
southeast corner is proved efficient, so the example is not vacuous.
-/

namespace Kreps.GeneralEquilibrium

/-- Two consumers with opposite favored goods and a strictly positive lesser-good weight. -/
noncomputable def boundaryOnlyUtility (h : Fin 2) : (Fin 2 → ℝ) → ℝ :=
  if h = 0 then twoExpUtility ![1, 0] ![0, 1] (Real.exp (-2))
  else twoExpUtility ![0, 1] ![1, 0] (Real.exp (-2))

/-- Both preferences in the boundary example are strictly concave on the full space. -/
theorem boundaryOnly_strictConcave (h : Fin 2) :
    StrictConcaveOn ℝ Set.univ (boundaryOnlyUtility h) := by
  fin_cases h
  · apply twoExpUtility_strictConcave _ _ (Real.exp_pos _)
    intro x y h0 h1
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · apply twoExpUtility_strictConcave _ _ (Real.exp_pos _)
    intro x y h1 h0
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1

/-- Both preferences are strictly increasing for the coordinatewise bundle order. -/
theorem boundaryOnly_strictMono (h : Fin 2) : StrictMono (boundaryOnlyUtility h) := by
  fin_cases h <;> apply twoExpUtility_strictMono
  all_goals first
    | exact Real.exp_pos _
    | intro i; fin_cases i <;> norm_num

/-- Both utilities are continuous on the full nonnegative consumption domain. -/
theorem boundaryOnly_continuous (h : Fin 2) : Continuous (boundaryOnlyUtility h) := by
  fin_cases h <;> exact twoExpUtility_continuous _ _ _

/-- The southeast corner is a globally efficient allocation in the boundary example. -/
theorem boundaryOnly_corner_efficient :
    ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation ![1, 0]) := by
  have hc : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
  apply unitBox_efficiency_of_common_support (a := 1) (p := fun _ => Real.exp (-1))
    (by norm_num) (by constructor <;> intro i <;> fin_cases i <;> norm_num)
    (fun _ => (Real.exp_pos _).le)
  · intro y hy
    have hh := twoExpUtility_support (![1, 0] : Fin 2 → ℝ) ![0, 1]
      (Real.exp_pos (-2)).le ![1, 0] y
    have hm := mul_le_mul_of_nonneg_right hc (hy 1)
    norm_num [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two] at hh ⊢
    nlinarith
  · intro y hy
    have hh := twoExpUtility_support (![0, 1] : Fin 2 → ℝ) ![1, 0]
      (Real.exp_pos (-2)).le ![0, 1] y
    have hm := mul_le_mul_of_nonneg_right hc (hy 0)
    norm_num [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two] at hh ⊢
    nlinarith

/-- A small swap toward the favored good strictly improves the separable exponential utility. -/
theorem boundaryExp_swap_gain {d v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hd : d + t ≤ 1) :
    -Real.exp (-d) - Real.exp (-2) * Real.exp (-v) <
      -Real.exp (-(d + t)) - Real.exp (-2) * Real.exp (-(v - t)) := by
  have he1 : Real.exp t * Real.exp (-(d + t)) = Real.exp (-d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp t * Real.exp (-v) = Real.exp (-(v - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsmall : Real.exp (-2) * Real.exp (-v) < Real.exp (-1) := by
    rw [← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  have hlarge : Real.exp (-1) ≤ Real.exp (-(d + t)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hf := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
    (sub_pos.mpr (hsmall.trans_le hlarge))
  have he : (-Real.exp (-(d + t)) - Real.exp (-2) * Real.exp (-(v - t))) -
      (-Real.exp (-d) - Real.exp (-2) * Real.exp (-v)) =
      (Real.exp t - 1) * (Real.exp (-(d + t)) - Real.exp (-2) * Real.exp (-v)) := by
    linear_combination -he1 + Real.exp (-2) * he2
  exact sub_pos.mp (he.symm ▸ hf)

/-- If both consumers hold a positive amount of their lesser good, an explicit feasible
bilateral swap strictly benefits both; no first-order condition is used. -/
theorem boundaryOnly_improvement {x : Fin 2 → Fin 2 → ℝ}
    (hx : SociallyFeasible (unitBoxEconomy boundaryOnlyUtility) x)
    (h01 : 0 < x 0 1) (h10 : 0 < x 1 0) :
    ∃ y, SociallyFeasible (unitBoxEconomy boundaryOnlyUtility) y ∧
      ∀ h, boundaryOnlyUtility h (x h) < boundaryOnlyUtility h (y h) := by
  obtain ⟨hn, hc⟩ := (unitBox_feasible_iff _ _).mp hx
  let t := min (x 0 1) (x 1 0) / 2
  have ht : 0 < t := div_pos (lt_min h01 h10) (by norm_num)
  have ht01 : t ≤ x 0 1 := by
    have hh := min_le_left (x 0 1) (x 1 0)
    dsimp [t]
    linarith
  have ht10 : t ≤ x 1 0 := by
    have hh := min_le_right (x 0 1) (x 1 0)
    dsimp [t]
    linarith
  let y : Fin 2 → Fin 2 → ℝ := ![![x 0 0 + t, x 0 1 - t], ![x 1 0 - t, x 1 1 + t]]
  have hy : SociallyFeasible (unitBoxEconomy boundaryOnlyUtility) y := by
    apply (unitBox_feasible_iff _ _).mpr
    constructor
    · intro h i
      fin_cases h <;> fin_cases i
      · exact add_nonneg (hn 0 0) ht.le
      · exact sub_nonneg.mpr ht01
      · exact sub_nonneg.mpr ht10
      · exact add_nonneg (hn 1 1) ht.le
    · intro i
      fin_cases i
      · change (x 0 0 + t) + (x 1 0 - t) ≤ 1
        linarith [hc 0]
      · change (x 0 1 - t) + (x 1 1 + t) ≤ 1
        linarith [hc 1]
  refine ⟨y, hy, fun h => ?_⟩
  fin_cases h
  · have hh := boundaryExp_swap_gain ht (hn 0 1)
      (show x 0 0 + t ≤ 1 by linarith [hc 0])
    simpa [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two, y] using hh
  · have hh := boundaryExp_swap_gain ht (hn 1 0)
      (show x 1 1 + t ≤ 1 by linarith [hc 1])
    simpa [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two, y] using hh

/-- Every efficient division lies on the south or east boundary of the Edgeworth box. -/
theorem boundaryOnly_efficient_boundary {q : Fin 2 → ℝ} (hq : q ∈ Set.Icc 0 1)
    (he : ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation q)) :
    q 1 = 0 ∨ q 0 = 1 := by
  by_contra hn
  push Not at hn
  have h01 : 0 < unitBoxAllocation q 0 1 := lt_of_le_of_ne (hq.1 1) hn.1.symm
  have h10 : 0 < unitBoxAllocation q 1 0 := sub_pos.mpr (lt_of_le_of_ne (hq.2 0) hn.2)
  obtain ⟨y, hy, hh⟩ := boundaryOnly_improvement he.1 h01 h10
  have hbad := he.2 y hy (fun h => (hh h).le) 0
  exact not_lt_of_ge hbad (hh 0)

/-- **Problem 14.1(a), first request:** an explicit continuous, strictly increasing,
strictly concave example with nonempty efficiency set entirely on the box boundary. -/
theorem problem_14_1a_boundary :
    (∀ h, Continuous (boundaryOnlyUtility h) ∧ StrictMono (boundaryOnlyUtility h) ∧
      StrictConcaveOn ℝ Set.univ (boundaryOnlyUtility h)) ∧
    ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation ![1, 0]) ∧
    ∀ q ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation q) →
        q 1 = 0 ∨ q 0 = 1 :=
  ⟨fun h => ⟨boundaryOnly_continuous h, boundaryOnly_strictMono h, boundaryOnly_strictConcave h⟩,
    boundaryOnly_corner_efficient, fun _ hq he => boundaryOnly_efficient_boundary hq he⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A corner and an interior efficient division in the same economy

Kreps I, Problem 14.1(a), second question, p. 355. The answer is yes. The explicit
negative-exponential preferences below are globally continuous, strictly increasing,
and strictly concave. Both the southeast corner and the interior division located
at `(log 2 / 3, log 2 / 3)` in the unit box are globally Pareto efficient.
-/

namespace Kreps.GeneralEquilibrium

/-- A small positive curvature parameter with an exact exponential value. -/
noncomputable def mixedCurvature : ℝ := Real.log (21 / 20)

/-- The curvature is positive and its exponential is exactly `21/20`. -/
theorem mixedCurvature_properties : 0 < mixedCurvature ∧ Real.exp mixedCurvature = 21 / 20 :=
  ⟨Real.log_pos (by norm_num), Real.exp_log (by norm_num)⟩

/-- Nonhomothetic exponential utilities for the mixed boundary/interior example. -/
noncomputable def mixedBoxUtility (h : Fin 2) : (Fin 2 → ℝ) → ℝ :=
  if h = 0 then twoExpUtility ![1, 0] ![2, 2] 1
  else twoExpUtility ![mixedCurvature, 0] ![0, mixedCurvature] (1 / 2)

/-- The feature rows distinguish bundles, giving both consumers strictly concave utility. -/
theorem mixedBox_strictConcave (h : Fin 2) :
    StrictConcaveOn ℝ Set.univ (mixedBoxUtility h) := by
  have he := mixedCurvature_properties.1
  fin_cases h
  · apply twoExpUtility_strictConcave _ _ (by norm_num : (0 : ℝ) < 1)
    intro x y h0 h1
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · change x 1 = y 1
      linarith
  · apply twoExpUtility_strictConcave _ _ (by norm_num : (0 : ℝ) < 1 / 2)
    intro x y h0 h1
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0.resolve_right he.ne'
    · exact h1.resolve_right he.ne'

/-- The mixed example's utilities are strictly increasing in the bundle order. -/
theorem mixedBox_strictMono (h : Fin 2) : StrictMono (mixedBoxUtility h) := by
  have he := mixedCurvature_properties.1
  fin_cases h <;> apply twoExpUtility_strictMono
  all_goals norm_num
  all_goals first | exact he.le | exact he

/-- The mixed example's utilities are continuous, including the boundary of the orthant. -/
theorem mixedBox_continuous (h : Fin 2) : Continuous (mixedBoxUtility h) := by
  fin_cases h <;> exact twoExpUtility_continuous _ _ _

/-- Alice's two-coordinate supporting gradient. -/
noncomputable def mixedGradientA (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-x 0) + 2 * Real.exp (-(2 * x 0 + 2 * x 1)),
    2 * Real.exp (-(2 * x 0 + 2 * x 1))]

/-- Bob's two-coordinate supporting gradient. -/
noncomputable def mixedGradientB (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![mixedCurvature * Real.exp (-(mixedCurvature * x 0)),
    (mixedCurvature / 2) * Real.exp (-(mixedCurvature * x 1))]

/-- Alice's displayed gradient gives a global supporting inequality. -/
theorem mixed_support_A (x y : Fin 2 → ℝ) :
    mixedBoxUtility 0 y - mixedBoxUtility 0 x ≤ mixedGradientA x ⬝ᵥ (y - x) := by
  have hh := twoExpUtility_support (![1, 0] : Fin 2 → ℝ) ![2, 2] zero_le_one x y
  norm_num [mixedBoxUtility, twoExpUtility, mixedGradientA, dotProduct,
    Fin.sum_univ_two] at hh ⊢
  nlinarith

/-- Bob's displayed gradient gives a global supporting inequality. -/
theorem mixed_support_B (x y : Fin 2 → ℝ) :
    mixedBoxUtility 1 y - mixedBoxUtility 1 x ≤ mixedGradientB x ⬝ᵥ (y - x) := by
  have hh := twoExpUtility_support (![mixedCurvature, 0] : Fin 2 → ℝ)
    ![0, mixedCurvature] (show (0 : ℝ) ≤ 1 / 2 by norm_num) x y
  norm_num [mixedBoxUtility, twoExpUtility, mixedGradientB, dotProduct,
    Fin.sum_univ_two] at hh ⊢
  nlinarith

/-- A simple exact exponential bound used in the corner's supporting-price comparison. -/
theorem exp_one_gt_nine_quarters : (9 / 4 : ℝ) < Real.exp 1 := by
  have hh := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  nlinarith [Real.exp_pos (1 / 2)]

/-- At the southeast corner Alice's gradient ratio is greater than `21/10`. -/
theorem mixed_corner_gradient_A :
    (21 / 10 : ℝ) * mixedGradientA ![1, 0] 1 ≤ mixedGradientA ![1, 0] 0 := by
  have he : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hh := mul_le_mul_of_nonneg_right exp_one_gt_nine_quarters.le (Real.exp_pos (-2)).le
  norm_num [mixedGradientA]
  nlinarith [Real.exp_pos (-2)]

/-- Bob's gradient ratio at the southeast corner is exactly `21/10`. -/
theorem mixed_corner_gradient_B :
    mixedGradientB ![0, 1] 0 = (21 / 10 : ℝ) * mixedGradientB ![0, 1] 1 := by
  have he := Real.exp_add mixedCurvature (-mixedCurvature)
  rw [add_neg_cancel, Real.exp_zero, mixedCurvature_properties.2] at he
  norm_num [mixedGradientB]
  nlinarith [congrArg (fun r : ℝ => mixedCurvature * r) he]

/-- The southeast corner is efficient even though the same economy also has an interior
efficient division. -/
theorem mixedBox_corner_efficient :
    ExchangeEfficient (unitBoxEconomy mixedBoxUtility) (unitBoxAllocation ![1, 0]) := by
  have he := mixedCurvature_properties.1
  have hb : 0 ≤ mixedGradientB ![0, 1] 1 := by
    dsimp [mixedGradientB]
    positivity
  apply unitBox_corner_of_support (g0 := mixedGradientA ![1, 0])
    (g1 := mixedGradientB ![0, 1]) (by dsimp [mixedGradientA]; positivity)
    (by simpa [mixedGradientB] using he) hb
  · rw [mixed_corner_gradient_B]
    have hh := mul_le_mul_of_nonneg_left mixed_corner_gradient_A hb
    nlinarith
  · intro y _
    simpa [dotProduct, Fin.sum_univ_two] using mixed_support_A ![1, 0] y
  · intro y _
    simpa [dotProduct, Fin.sum_univ_two] using mixed_support_B ![0, 1] y

/-- The first consumer's diagonal coordinate at the explicit interior efficient division. -/
noncomputable def mixedInteriorCoordinate : ℝ := Real.log 2 / 3

/-- The coordinate is strictly inside the box and has the required exponential identity. -/
theorem mixedInterior_properties : 0 < mixedInteriorCoordinate ∧ mixedInteriorCoordinate < 1 ∧
    Real.exp (3 * mixedInteriorCoordinate) = 2 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < 3 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  refine ⟨by dsimp [mixedInteriorCoordinate]; positivity,
    by dsimp [mixedInteriorCoordinate]; linarith, ?_⟩
  have he : 3 * mixedInteriorCoordinate = Real.log 2 := by dsimp [mixedInteriorCoordinate]; ring
  rw [he, Real.exp_log (by norm_num)]

/-- Alice's gradient ratio at the interior division is exactly two. -/
theorem mixedInterior_gradient_A :
    mixedGradientA (fun _ => mixedInteriorCoordinate) 0 =
      2 * mixedGradientA (fun _ => mixedInteriorCoordinate) 1 := by
  have he : Real.exp (-mixedInteriorCoordinate) =
      2 * Real.exp (-(2 * mixedInteriorCoordinate + 2 * mixedInteriorCoordinate)) := by
    calc
      _ = Real.exp (3 * mixedInteriorCoordinate +
          -(2 * mixedInteriorCoordinate + 2 * mixedInteriorCoordinate)) := by
        congr 1
        ring
      _ = Real.exp (3 * mixedInteriorCoordinate) *
          Real.exp (-(2 * mixedInteriorCoordinate + 2 * mixedInteriorCoordinate)) :=
        Real.exp_add _ _
      _ = _ := by rw [mixedInterior_properties.2.2]
  dsimp [mixedGradientA]
  linarith

/-- Bob's gradient ratio at any equal-coordinate bundle is exactly two. -/
theorem mixedInterior_gradient_B :
    mixedGradientB (fun _ => 1 - mixedInteriorCoordinate) 0 =
      2 * mixedGradientB (fun _ => 1 - mixedInteriorCoordinate) 1 := by
  dsimp [mixedGradientB]
  ring

/-- The explicit diagonal division is globally efficient and gives both consumers both goods. -/
theorem mixedBox_interior_efficient :
    ExchangeEfficient (unitBoxEconomy mixedBoxUtility)
      (unitBoxAllocation (fun _ => mixedInteriorCoordinate)) := by
  let q : Fin 2 → ℝ := fun _ => mixedInteriorCoordinate
  let g0 := mixedGradientA q
  let g1 := mixedGradientB (fun i => 1 - q i)
  have hg0 : 0 < g0 1 := by dsimp [g0, mixedGradientA]; positivity
  have hg1 : ∀ i, 0 < g1 i := by
    have he := mixedCurvature_properties.1
    intro i
    fin_cases i <;> dsimp [g1, mixedGradientB] <;> positivity
  let a := g1 1 / g0 1
  have ha : 0 < a := div_pos (hg1 1) hg0
  have he1 : a * g0 1 = g1 1 := div_mul_cancel₀ _ hg0.ne'
  have he0 : a * g0 0 = g1 0 := by
    have h0 := mixedInterior_gradient_A
    have h1 := mixedInterior_gradient_B
    change g0 0 = 2 * g0 1 at h0
    change g1 0 = 2 * g1 1 at h1
    rw [h0, h1]
    nlinarith
  apply unitBox_efficiency_of_common_support ha
    (q := q) (p := g1)
    ⟨fun _ => mixedInterior_properties.1.le, fun _ => mixedInterior_properties.2.1.le⟩
    (fun i => (hg1 i).le)
  · intro y _
    have hh := mul_le_mul_of_nonneg_left (mixed_support_A q y) ha.le
    have heq : a * (mixedGradientA q ⬝ᵥ (y - q)) = g1 ⬝ᵥ (y - q) := by
      change a * (g0 ⬝ᵥ (y - q)) = _
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
      linear_combination (y 0 - q 0) * he0 + (y 1 - q 1) * he1
    rwa [heq] at hh
  · intro y _
    exact mixed_support_B (fun i => 1 - q i) y

/-- **Problem 14.1(a), second question:** strictly increasing, strictly convex preferences
can have both the southeast corner and a fully interior Pareto-efficient division. -/
theorem problem_14_1a_mixed :
    (∀ h, Continuous (mixedBoxUtility h) ∧ StrictMono (mixedBoxUtility h) ∧
      StrictConcaveOn ℝ Set.univ (mixedBoxUtility h)) ∧
    ExchangeEfficient (unitBoxEconomy mixedBoxUtility) (unitBoxAllocation ![1, 0]) ∧
    ∃ q : Fin 2 → ℝ, (∀ i, 0 < q i ∧ q i < 1) ∧
      ExchangeEfficient (unitBoxEconomy mixedBoxUtility) (unitBoxAllocation q) :=
  ⟨fun h => ⟨mixedBox_continuous h, mixedBox_strictMono h, mixedBox_strictConcave h⟩,
    mixedBox_corner_efficient, fun _ => mixedInteriorCoordinate,
    (fun _ => ⟨mixedInterior_properties.1, mixedInterior_properties.2.1⟩),
    mixedBox_interior_efficient⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The logarithmic production examples on their full consumption domain

Kreps I, Problems 14.3--14.5, pp. 355--356. Good three gives no utility and initial
endowments can contain zero of both consumption goods. As in Chapter 3's
`CobbDouglasDemand` and `PositiveLogDemand`, the ordinary logarithmic preferences
are represented by the equivalent Cobb-Douglas product on the positive region,
with continuous zero utility at the boundary. The log transformation is used only
after positivity has been proved; Lean's arbitrary value of `log 0` is never used.
-/

namespace Kreps.GeneralEquilibrium

/-- Cobb-Douglas utility from two outputs, with an irrelevant third input commodity. -/
noncomputable def twoOutputUtility (a : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ a * (x 1) ^ (1 - a)

/-- Positive exponent weights give a continuous full-domain utility representation. -/
theorem twoOutputUtility_continuous {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Continuous (twoOutputUtility a) := by
  exact ((Real.continuous_rpow_const ha.le).comp (continuous_apply 0)).mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - a)).comp (continuous_apply 1))

/-- Utility is nonnegative on the nonnegative consumption orthant. -/
theorem twoOutputUtility_nonneg (a : ℝ) {x : Fin 3 → ℝ} (hx : 0 ≤ x) :
    0 ≤ twoOutputUtility a x :=
  mul_nonneg (Real.rpow_nonneg (hx 0) a) (Real.rpow_nonneg (hx 1) (1 - a))

/-- Strictly positive quantities of both outputs give strictly positive utility. -/
theorem twoOutputUtility_pos (a : ℝ) {x : Fin 3 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    0 < twoOutputUtility a x :=
  mul_pos (Real.rpow_pos_of_pos h0 a) (Real.rpow_pos_of_pos h1 (1 - a))

/-- A zero quantity of the first output gives zero utility. -/
theorem twoOutputUtility_zero_first {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ} (hx : x 0 = 0) :
    twoOutputUtility a x = 0 := by
  simp [twoOutputUtility, hx, Real.zero_rpow ha.ne']

/-- A zero quantity of the second output gives zero utility. -/
theorem twoOutputUtility_zero_second {a : ℝ} (ha1 : a < 1) {x : Fin 3 → ℝ} (hx : x 1 = 0) :
    twoOutputUtility a x = 0 := by
  simp [twoOutputUtility, hx, Real.zero_rpow (show 1 - a ≠ 0 by linarith)]

/-- Positive utility excludes both output-coordinate boundaries. -/
theorem twoOutputUtility_positive_iff {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {x : Fin 3 → ℝ} (hx : 0 ≤ x) :
    0 < twoOutputUtility a x ↔ 0 < x 0 ∧ 0 < x 1 := by
  constructor
  · intro hu
    constructor
    · by_contra hn
      have he : x 0 = 0 := le_antisymm (le_of_not_gt hn) (hx 0)
      rw [twoOutputUtility_zero_first ha he] at hu
      exact lt_irrefl 0 hu
    · by_contra hn
      have he : x 1 = 0 := le_antisymm (le_of_not_gt hn) (hx 1)
      rw [twoOutputUtility_zero_second ha1 he] at hu
      exact lt_irrefl 0 hu
  · exact fun h => twoOutputUtility_pos a h.1 h.2

/-- On the positive output region, this is exactly the source's logarithmic preference. -/
theorem twoOutputUtility_log (a : ℝ) {x : Fin 3 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    Real.log (twoOutputUtility a x) = a * Real.log (x 0) + (1 - a) * Real.log (x 1) := by
  rw [twoOutputUtility, Real.log_mul (Real.rpow_pos_of_pos h0 a).ne'
    (Real.rpow_pos_of_pos h1 (1 - a)).ne', Real.log_rpow h0, Real.log_rpow h1]

/-- The positive-domain logarithm preserves every utility comparison in both directions. -/
theorem twoOutputUtility_log_order (a : ℝ) {x y : Fin 3 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hy0 : 0 < y 0) (hy1 : 0 < y 1) :
    twoOutputUtility a x ≤ twoOutputUtility a y ↔
      a * Real.log (x 0) + (1 - a) * Real.log (x 1) ≤
        a * Real.log (y 0) + (1 - a) * Real.log (y 1) := by
  rw [← Real.log_le_log_iff (twoOutputUtility_pos a hx0 hx1) (twoOutputUtility_pos a hy0 hy1),
    twoOutputUtility_log a hx0 hx1, twoOutputUtility_log a hy0 hy1]

/-- Both output preferences are nondecreasing; the third good is irrelevant. -/
theorem twoOutputUtility_monotone {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    MonotoneOn (twoOutputUtility a) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul (Real.rpow_le_rpow (hx 0) (hxy 0) ha.le)
    (Real.rpow_le_rpow (hx 1) (hxy 1) (by linarith))
    (Real.rpow_nonneg (hx 1) (1 - a)) (Real.rpow_nonneg (hy 0) a)

/-- At a positive output bundle, increasing the first output strictly raises utility. -/
theorem twoOutputUtility_raise_first {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1) {t : ℝ} (ht : 0 < t) :
    twoOutputUtility a x < twoOutputUtility a (x + Pi.single 0 t) := by
  have hh := mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow hx0 (lt_add_of_pos_right _ ht) ha)
    (Real.rpow_pos_of_pos hx1 (1 - a))
  simpa [twoOutputUtility] using hh

/-- At a positive output bundle, increasing the second output strictly raises utility. -/
theorem twoOutputUtility_raise_second {a : ℝ} (ha1 : a < 1) {x : Fin 3 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 ≤ x 1) {t : ℝ} (ht : 0 < t) :
    twoOutputUtility a x < twoOutputUtility a (x + Pi.single 1 t) := by
  have hh := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx1 (lt_add_of_pos_right _ ht) (show 0 < 1 - a by linarith))
    (Real.rpow_pos_of_pos hx0 a)
  simpa [twoOutputUtility] using hh

/-- Every bundle admits a strictly better bundle on the full orthant, including zero boundaries. -/
theorem twoOutputUtility_insatiable {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    GloballyInsatiableOn (Set.Ici 0) (twoOutputUtility a) := by
  intro x hx
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  let y : Fin 3 → ℝ := ![x 0 + 1, x 1 + 1, x 2]
  have hy : 0 ≤ y := by
    intro i
    fin_cases i
    · exact add_nonneg (hx 0) zero_le_one
    · exact add_nonneg (hx 1) zero_le_one
    · exact hx 2
  refine ⟨y, hy, ?_⟩
  have hypos : 0 < twoOutputUtility a y :=
    twoOutputUtility_pos a (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  by_cases h0 : x 0 = 0
  · rwa [twoOutputUtility_zero_first ha h0]
  by_cases h1 : x 1 = 0
  · rwa [twoOutputUtility_zero_second ha1 h1]
  have hfirst := twoOutputUtility_raise_first ha (hx 0)
    (lt_of_le_of_ne hx1 (Ne.symm h1)) zero_lt_one
  apply hfirst.trans_le
  apply twoOutputUtility_monotone ha ha1
  · intro i
    change 0 ≤ x i + (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) i
    exact add_nonneg (hx i) (by by_cases hi : i = 0 <;> simp [hi])
  · exact hy
  · intro i
    fin_cases i <;> dsimp [y] <;> simp

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Consumer demands in the three-good production examples

Kreps I, Problems 14.3--14.5, pp. 355--356. At positive wealth and positive prices,
the consumer spends the two utility weights on the output goods and consumes
none of the input good. Positivity, global optimality and uniqueness are derived
on the full nonnegative orthant, with the logarithmic bridge used only inside it.
-/

namespace Kreps.GeneralEquilibrium

/-- Positive wealth admits a strictly positive output bundle even when output prices vanish. -/
theorem twoOutput_affordable_positive {p : Fin 3 → ℝ} {w : ℝ}
    (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) (hw : 0 < w) :
    ∃ y : Fin 3 → ℝ, 0 ≤ y ∧ p ⬝ᵥ y ≤ w ∧ 0 < y 0 ∧ 0 < y 1 := by
  let t := w / (p 0 + p 1 + 1)
  have hd : 0 < p 0 + p 1 + 1 := by linarith
  have ht : 0 < t := div_pos hw hd
  have he : t * (p 0 + p 1 + 1) = w := div_mul_cancel₀ _ hd.ne'
  refine ⟨![t, t, 0], ?_, ?_, ht, ht⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact ht.le
    · exact le_rfl
  · simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, add_zero]
    change p 0 * t + (p 1 * t + p 2 * 0) ≤ w
    rw [mul_zero, add_zero]
    nlinarith

/-- Every optimum at positive wealth consumes strictly positive quantities of both outputs. -/
theorem twoOutput_optimizer_positive {a w : ℝ} {p x : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) (hw : 0 < w)
    (hx : 0 ≤ x)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → twoOutputUtility a y ≤ twoOutputUtility a x) :
    0 < x 0 ∧ 0 < x 1 := by
  obtain ⟨y, hy, hb, hy0, hy1⟩ := twoOutput_affordable_positive hp0 hp1 hw
  exact (twoOutputUtility_positive_iff ha ha1 hx).mp
    ((twoOutputUtility_pos a hy0 hy1).trans_le (ho y hy hb))

/-- The expenditure-share demand consumes no utility-irrelevant input commodity. -/
noncomputable def twoOutputDemand (a : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : Fin 3 → ℝ :=
  ![a * w / p 0, (1 - a) * w / p 1, 0]

/-- The demand formula is nonnegative, with both outputs strictly positive. -/
theorem twoOutputDemand_feasible {a w : ℝ} {p : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : ∀ i, 0 < p i) (hw : 0 < w) :
    0 ≤ twoOutputDemand a p w ∧ 0 < twoOutputDemand a p w 0 ∧
      0 < twoOutputDemand a p w 1 := by
  have h0 : 0 < a * w / p 0 := div_pos (mul_pos ha hw) (hp 0)
  have h1 : 0 < (1 - a) * w / p 1 := div_pos (mul_pos (by linarith) hw) (hp 1)
  refine ⟨?_, h0, h1⟩
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact le_rfl

/-- The demand formula exhausts the consumer's wealth. -/
theorem twoOutputDemand_budget {a w : ℝ} {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) :
    p ⬝ᵥ twoOutputDemand a p w = w := by
  simp only [twoOutputDemand, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, add_zero]
  change p 0 * (a * w / p 0) + (p 1 * ((1 - a) * w / p 1) + p 2 * 0) = w
  rw [mul_zero, add_zero]
  rw [mul_div_cancel₀ _ (hp 0).ne', mul_div_cancel₀ _ (hp 1).ne']
  ring

/-- Discarding nonnegative spending on good three leaves an affordable two-output bundle. -/
theorem twoOutput_budget_project {p x : Fin 3 → ℝ} {w : ℝ}
    (hp2 : 0 ≤ p 2) (hx2 : 0 ≤ x 2) (hb : p ⬝ᵥ x ≤ w) :
    (![p 0, p 1] : Fin 2 → ℝ) ⬝ᵥ ![x 0, x 1] ≤ w := by
  have hh := mul_nonneg hp2 hx2
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hb ⊢
  linarith

/-- Positive-price share demands globally maximize the continuous product utility,
including comparisons against zero-boundary bundles. -/
theorem twoOutputDemand_optimal {a w : ℝ} {p y : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hy : 0 ≤ y) (hb : p ⬝ᵥ y ≤ w) :
    twoOutputUtility a y ≤ twoOutputUtility a (twoOutputDemand a p w) := by
  have hc := twoOutputDemand_feasible ha ha1 hp hw
  by_cases h0 : y 0 = 0
  · rw [twoOutputUtility_zero_first ha h0]
    exact (twoOutputUtility_pos a hc.2.1 hc.2.2).le
  by_cases h1 : y 1 = 0
  · rw [twoOutputUtility_zero_second ha1 h1]
    exact (twoOutputUtility_pos a hc.2.1 hc.2.2).le
  have hy0 : 0 < y 0 := lt_of_le_of_ne (hy 0) (Ne.symm h0)
  have hy1 : 0 < y 1 := lt_of_le_of_ne (hy 1) (Ne.symm h1)
  apply (twoOutputUtility_log_order a hy0 hy1 hc.2.1 hc.2.2).mpr
  have hh := logShareBundle_optimal (a := ![a, 1 - a]) (p := ![p 0, p 1]) (w := w)
    (y := ![y 0, y 1]) (by
      intro i
      fin_cases i
      · exact ha
      · exact sub_pos.mpr ha1)
    (by
      intro i
      fin_cases i
      · exact hp 0
      · exact hp 1) hw
    (by simp [Fin.sum_univ_two])
    (by
      intro i
      fin_cases i
      · exact hy0
      · exact hy1)
    (twoOutput_budget_project (hp 2).le (hy 2) hb)
  simpa [logExchangeUtility, Fin.sum_univ_two, logShareBundle, twoOutputDemand] using hh

/-- Global utility maximization uniquely determines the two-output expenditure shares
and zero input consumption. -/
theorem twoOutputDemand_unique {a w : ℝ} {p x : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hx : 0 ≤ x) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → twoOutputUtility a y ≤ twoOutputUtility a x) :
    x = twoOutputDemand a p w := by
  have hxpos := twoOutput_optimizer_positive ha ha1 (hp 0).le (hp 1).le hw hx ho
  have heq : (![x 0, x 1] : Fin 2 → ℝ) = logShareBundle ![a, 1 - a] ![p 0, p 1] w := by
    apply logShareBundle_unique
      (by
        intro i
        fin_cases i
        · exact ha
        · exact sub_pos.mpr ha1)
      (by
        intro i
        fin_cases i
        · exact hp 0
        · exact hp 1) hw
      (by simp [Fin.sum_univ_two])
      (by
        intro i
        fin_cases i
        · exact hxpos.1
        · exact hxpos.2)
      (twoOutput_budget_project (hp 2).le (hx 2) hb)
    intro y hy hb'
    have hy' : 0 ≤ (![y 0, y 1, 0] : Fin 3 → ℝ) := by
      intro i
      fin_cases i
      · exact (hy 0).le
      · exact (hy 1).le
      · exact le_rfl
    have hb'' : p ⬝ᵥ ![y 0, y 1, 0] ≤ w := by
      simpa [dotProduct, Fin.sum_univ_succ] using hb'
    have hh := (twoOutputUtility_log_order a (x := ![y 0, y 1, 0]) (hy 0) (hy 1)
      hxpos.1 hxpos.2).mp (ho _ hy' hb'')
    simpa [logExchangeUtility, Fin.sum_univ_two] using hh
  have h0 : x 0 = a * w / p 0 := by
    simpa [logShareBundle] using congrFun heq 0
  have h1 : x 1 = (1 - a) * w / p 1 := by
    simpa [logShareBundle] using congrFun heq 1
  have h2 : x 2 = 0 := by
    have hproj : p 0 * x 0 + p 1 * x 1 = w := by
      rw [h0, h1, mul_div_cancel₀ _ (hp 0).ne', mul_div_cancel₀ _ (hp 1).ne']
      ring
    have hn : 0 ≤ x 2 := hx 2
    have hm : p 2 * x 2 ≤ 0 := by
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.isValue, add_zero] at hb
      linarith
    apply le_antisymm _ hn
    by_contra hh
    exact not_lt_of_ge hm (mul_pos (hp 2) (lt_of_not_ge hh))
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Common primitives of the literal production exercises

Kreps I, Problems 14.3--14.5, pp. 355--356. Two consumers own two firms, with
continuous Cobb-Douglas representations of the source's logarithmic preferences.
Price positivity and output interiority are derived from primitive technology,
endowments and optimality, rather than imposed on an equilibrium definition.
-/

namespace Kreps.GeneralEquilibrium

/-- Alice's first-good weight is `0.4`; Bob's is `0.5`. -/
noncomputable def productionUtilityWeight (h : Fin 2) : ℝ := if h = 0 then 2 / 5 else 1 / 2

/-- Both output weights are strictly between zero and one. -/
theorem productionUtilityWeight_bounds (h : Fin 2) :
    0 < productionUtilityWeight h ∧ productionUtilityWeight h < 1 := by
  fin_cases h <;> norm_num [productionUtilityWeight]

/-- The native economy for two technologies, endowments and a whole-firm owner assignment. -/
noncomputable def twoFirmEconomy (Z : Fin 2 → Set (Fin 3 → ℝ))
    (hZ : ∀ f, 0 ∈ Z f) (e : Fin 2 → Fin 3 → ℝ) (he : ∀ h, 0 ≤ e h)
    (owner : Fin 2 → Fin 2) : Economy (Fin 2) (Fin 2) 3 where
  consumption := fun _ => Set.Ici 0
  utility := fun h => twoOutputUtility (productionUtilityWeight h)
  endowment := e
  endowment_mem := he
  production := Z
  production_nonempty := fun f => ⟨0, hZ f⟩
  share := fun h f => if h = owner f then 1 else 0
  share_nonneg := fun h f => by split_ifs <;> norm_num
  share_sum := fun f => by simp

/-- A production input can be increased to raise one specified output while fixing the rest. -/
def ProductiveInputFor (Z : Set (Fin 3 → ℝ)) (j : Fin 3) : Prop :=
  ∀ y ∈ Z, ∃ y' ∈ Z, 0 < y' j - y j ∧ y' 2 - y 2 < 0 ∧
    ∀ l, l ≠ j → l ≠ 2 → y' l = y l

variable {Z : Fin 2 → Set (Fin 3 → ℝ)} {hZ : ∀ f, 0 ∈ Z f}
  {e : Fin 2 → Fin 3 → ℝ} {he : ∀ h, 0 ≤ e h} {owner : Fin 2 → Fin 2}

/-- Every equilibrium price in the production examples is nonnegative. -/
theorem twoFirm_prices_nonnegative {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z) : ∀ i, 0 ≤ p i := by
  have ha := productionUtilityWeight_bounds 0
  exact proposition_14_4d_consumer hw (h := 0) rfl
    (twoOutputUtility_insatiable ha.1 ha.2) (twoOutputUtility_monotone ha.1 ha.2)

/-- Global insatiability excludes the identically zero equilibrium price. -/
theorem twoFirm_prices_nonzero {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z) : p ≠ 0 := by
  have ha := productionUtilityWeight_bounds 0
  exact proposition_14_4c hw (h := 0) (twoOutputUtility_insatiable ha.1 ha.2)

/-- The productive input has a positive equilibrium price, even before output-price positivity. -/
theorem twoFirm_input_price_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (h0 : ProductiveInputFor (Z 0) 0) (h1 : ProductiveInputFor (Z 1) 1) : 0 < p 2 := by
  have hp := twoFirm_prices_nonnegative hw
  by_cases hp0 : 0 < p 0
  · exact proposition_14_5_part2 hw (f := 0) (by decide) hp0 h0
  by_cases hp1 : 0 < p 1
  · exact proposition_14_5_part2 hw (f := 1) (by decide) hp1 h1
  by_contra hp2
  apply twoFirm_prices_nonzero hw
  funext i
  fin_cases i
  · exact le_antisymm (le_of_not_gt hp0) (hp 0)
  · exact le_antisymm (le_of_not_gt hp1) (hp 1)
  · exact le_antisymm (le_of_not_gt hp2) (hp 2)

/-- Positive input endowment gives positive equilibrium wealth when the input price is positive. -/
theorem twoFirm_wealth_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp2 : 0 < p 2) {h : Fin 2} (he2 : 0 < e h 2) :
    0 < wealth (twoFirmEconomy Z hZ e he owner) p z h := by
  have hp := twoFirm_prices_nonnegative hw
  have hpart : p 2 * e h 2 ≤ p ⬝ᵥ e h := Finset.single_le_sum
    (fun i _ => mul_nonneg (hp i) (he h i)) (Finset.mem_univ _)
  have hb := endowment_affordable hw hZ h
  exact (mul_pos hp2 he2).trans_le (hpart.trans hb)

/-- Positive wealth excludes zero consumption of either output at every equilibrium. -/
theorem twoFirm_outputs_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp2 : 0 < p 2) {h : Fin 2} (he2 : 0 < e h 2) : 0 < x h 0 ∧ 0 < x h 1 := by
  have ha := productionUtilityWeight_bounds h
  have hp := twoFirm_prices_nonnegative hw
  exact twoOutput_optimizer_positive ha.1 ha.2 (hp 0) (hp 1)
    (twoFirm_wealth_positive hw hp2 he2) (hw.consumption_mem h) (hw.consumer_optimal h)

/-- A positive output bundle makes a nonpositively priced output incompatible with optimality. -/
theorem twoFirm_output_prices_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp2 : 0 < p 2) (he2 : 0 < e 0 2) : 0 < p 0 ∧ 0 < p 1 := by
  have ha := productionUtilityWeight_bounds 0
  have hx := hw.consumption_mem 0
  have hxpos := twoFirm_outputs_positive hw hp2 he2
  have hmem (j : Fin 3) : x 0 + Pi.single j 1 ∈
      (twoFirmEconomy Z hZ e he owner).consumption 0 := by
    intro i
    change 0 ≤ x 0 i + (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i
    exact add_nonneg (hx i) (by by_cases hi : i = j <;> simp [hi])
  have hbudget (j : Fin 3) (hj : p j ≤ 0) :
      p ⬝ᵥ (x 0 + Pi.single j 1) ≤ wealth (twoFirmEconomy Z hZ e he owner) p z 0 := by
    rw [dotProduct_add, dotProduct_single, mul_one]
    exact (add_le_of_nonpos_right hj).trans (hw.budget 0)
  constructor
  · by_contra hn
    have hh := hw.consumer_optimal 0 _ (hmem 0) (hbudget 0 (le_of_not_gt hn))
    exact not_lt_of_ge hh (twoOutputUtility_raise_first ha.1 hxpos.1.le hxpos.2 zero_lt_one)
  · by_contra hn
    have hh := hw.consumer_optimal 0 _ (hmem 1) (hbudget 1 (le_of_not_gt hn))
    exact not_lt_of_ge hh (twoOutputUtility_raise_second ha.2 hxpos.1 hxpos.2.le zero_lt_one)

/-- Primitive input productivity and a positive input endowment force all three prices positive. -/
theorem twoFirm_prices_positive {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (h0 : ProductiveInputFor (Z 0) 0) (h1 : ProductiveInputFor (Z 1) 1)
    (he2 : 0 < e 0 2) : ∀ i, 0 < p i := by
  have hp2 := twoFirm_input_price_positive hw h0 h1
  have hpp := twoFirm_output_prices_positive hw hp2 he2
  intro i
  fin_cases i
  · exact hpp.1
  · exact hpp.2
  · exact hp2

/-- Once prices are derived positive, primitive consumer optimization gives the unique demands. -/
theorem twoFirm_equilibrium_demand {p x z}
    (hw : WalrasianEquilibrium (twoFirmEconomy Z hZ e he owner) p x z)
    (hp : ∀ i, 0 < p i) {h : Fin 2} (he2 : 0 < e h 2) :
    x h = twoOutputDemand (productionUtilityWeight h) p
      (wealth (twoFirmEconomy Z hZ e he owner) p z h) := by
  have ha := productionUtilityWeight_bounds h
  exact twoOutputDemand_unique ha.1 ha.2 hp (twoFirm_wealth_positive hw (hp 2) he2)
    (hw.consumption_mem h) (hw.budget h) (hw.consumer_optimal h)

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Literal linear technologies and equilibrium identities

Kreps I, Problems 14.3--14.4, pp. 355--356. One firm turns the third good into
three units of good one; the other turns it into four units of good two. The
native technologies permit discarding their own output and keep the other output
unchanged. Optimality yields zero profits and the unit-cost inequalities.
-/

namespace Kreps.GeneralEquilibrium

/-- The two literal linear technologies, with the input represented as a negative netput. -/
def linearExampleTechnology (f : Fin 2) : Set (Fin 3 → ℝ) :=
  if f = 0 then {z | z 1 = 0 ∧ z 2 ≤ 0 ∧ z 0 ≤ -3 * z 2}
  else {z | z 0 = 0 ∧ z 2 ≤ 0 ∧ z 1 ≤ -4 * z 2}

/-- Inactivity is feasible for both literal firms. -/
theorem linearExample_zero (f : Fin 2) : 0 ∈ linearExampleTechnology f := by
  fin_cases f <;> norm_num [linearExampleTechnology]

/-- Both literal technologies are closed sets. -/
theorem linearExample_closed (f : Fin 2) : IsClosed (linearExampleTechnology f) := by
  fin_cases f
  · exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 0) (by fun_prop)))
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 1) (by fun_prop)))

/-- Every nonnegative rescaling of a feasible production plan remains feasible. -/
theorem linearExample_constantReturns (f : Fin 2) {y : Fin 3 → ℝ}
    (hy : y ∈ linearExampleTechnology f) {t : ℝ} (ht : 0 ≤ t) :
    t • y ∈ linearExampleTechnology f := by
  fin_cases f
  · change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ -3 * y 2 at hy
    change t * y 1 = 0 ∧ t * y 2 ≤ 0 ∧ t * y 0 ≤ -3 * (t * y 2)
    refine ⟨by rw [hy.1, mul_zero], mul_nonpos_of_nonneg_of_nonpos ht hy.2.1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hy.2.2 ht]
  · change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ -4 * y 2 at hy
    change t * y 0 = 0 ∧ t * y 2 ≤ 0 ∧ t * y 1 ≤ -4 * (t * y 2)
    refine ⟨by rw [hy.1, mul_zero], mul_nonpos_of_nonneg_of_nonpos ht hy.2.1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hy.2.2 ht]

/-- An extra input unit always raises the first firm's feasible output by three units. -/
theorem linearExample_productive_first : ProductiveInputFor (linearExampleTechnology 0) 0 := by
  intro y hy
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ -3 * y 2 at hy
  refine ⟨![y 0 + 3, y 1, y 2 - 1], ?_, by norm_num, by norm_num, ?_⟩
  · change y 1 = 0 ∧ y 2 - 1 ≤ 0 ∧ y 0 + 3 ≤ -3 * (y 2 - 1)
    exact ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  · intro l hl0 hl2
    fin_cases l <;> simp_all

/-- An extra input unit always raises the second firm's feasible output by four units. -/
theorem linearExample_productive_second : ProductiveInputFor (linearExampleTechnology 1) 1 := by
  intro y hy
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ -4 * y 2 at hy
  refine ⟨![y 0, y 1 + 4, y 2 - 1], ?_, by norm_num, by norm_num, ?_⟩
  · change y 0 = 0 ∧ y 2 - 1 ≤ 0 ∧ y 1 + 4 ≤ -4 * (y 2 - 1)
    exact ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  · intro l hl1 hl2
    fin_cases l <;> simp_all

/-- Identical endowments interpolate the two literal linear-production exercises. -/
def linearExampleEndowment (b : ℝ) (_h : Fin 2) : Fin 3 → ℝ := ![b, b, 5]

/-- Nonnegative initial output holdings give admissible endowments. -/
theorem linearExampleEndowment_nonnegative {b : ℝ} (hb : 0 ≤ b) (h : Fin 2) :
    0 ≤ linearExampleEndowment b h := by
  intro i
  fin_cases i
  · exact hb
  · exact hb
  · norm_num [linearExampleEndowment]

/-- The common primitive economy for Problems 14.3 and 14.4; ownership may be arbitrary. -/
noncomputable def linearExampleEconomy (b : ℝ) (hb : 0 ≤ b) (owner : Fin 2 → Fin 2) :
    Economy (Fin 2) (Fin 2) 3 :=
  twoFirmEconomy linearExampleTechnology linearExample_zero (linearExampleEndowment b)
    (linearExampleEndowment_nonnegative hb) owner

/-- All three prices are derived strictly positive in every equilibrium of this family. -/
theorem linearExample_prices {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) : ∀ i, 0 < p i :=
  twoFirm_prices_positive hw linearExample_productive_first linearExample_productive_second
    (by norm_num [linearExampleEndowment])

/-- Constant returns make every equilibrium firm profit zero, regardless of ownership. -/
theorem linearExample_profits {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (f : Fin 2) :
    p ⬝ᵥ z f = 0 :=
  constantReturns_equilibrium_profit_zero hw f
    (fun _ hy _ ht => linearExample_constantReturns f hy ht)

/-- Zero profits reduce both consumers' wealth to their common endowment value. -/
theorem linearExample_wealth {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (h : Fin 2) :
    wealth (linearExampleEconomy b hb owner) p z h = b * p 0 + b * p 1 + 5 * p 2 := by
  simp only [wealth, linearExample_profits hw, mul_zero, Finset.sum_const_zero, add_zero]
  change p ⬝ᵥ ![b, b, 5] = _
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- Profit optimality supplies both unit-cost inequalities. -/
theorem linearExample_unit_costs {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    3 * p 0 ≤ p 2 ∧ 4 * p 1 ≤ p 2 := by
  have h0 := hw.firm_optimal 0 ![3, 0, -1] (by norm_num [linearExampleEconomy,
    twoFirmEconomy, linearExampleTechnology])
  have h1 := hw.firm_optimal 1 ![0, 4, -1] (by norm_num [linearExampleEconomy,
    twoFirmEconomy, linearExampleTechnology])
  rw [linearExample_profits hw] at h0 h1
  norm_num [dotProduct, Fin.sum_univ_succ] at h0 h1
  constructor <;> linarith

/-- Consumers' primitive optimality gives the share demands at their common wealth. -/
theorem linearExample_consumer_demand {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (h : Fin 2) :
    x h = twoOutputDemand (productionUtilityWeight h) p (b * p 0 + b * p 1 + 5 * p 2) := by
  have hh := twoFirm_equilibrium_demand hw (linearExample_prices hw)
    (h := h) (by norm_num [linearExampleEndowment])
  change x h = twoOutputDemand (productionUtilityWeight h) p
    (wealth (linearExampleEconomy b hb owner) p z h) at hh
  rwa [linearExample_wealth hw] at hh

/-- Exact expenditure exhaustion implies exact clearing at positive prices.
This elementary version requires no separate local-insatiability hypothesis. -/
theorem exact_clearing_of_exhaustion {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}
    {E : Economy H F k} {p x z} (hw : WalrasianEquilibrium E p x z)
    (hp : ∀ i, 0 < p i) (hs : ∀ h, p ⬝ᵥ x h = wealth E p z h) (i : Fin k) :
    (∑ h, x h i) = (∑ h, E.endowment h i) + ∑ f, z f i := by
  have hval : p ⬝ᵥ excessSupply E x z = 0 := by
    rw [value_excessSupply]
    simp only [hs]
    rw [aggregate_wealth]
    ring
  have hz : p i * excessSupply E x z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hp j).le (excessSupply_nonneg hw j))).mp hval i (Finset.mem_univ _)
  have hh := (mul_eq_zero.mp hz).resolve_left (hp i).ne'
  exact (sub_eq_zero.mp hh).symm

/-- The linear examples' share demands exhaust wealth and therefore clear every good exactly. -/
theorem linearExample_exact_clearing {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) (i : Fin 3) :
    x 0 i + x 1 i = 2 * linearExampleEndowment b 0 i + z 0 i + z 1 i := by
  have hh := exact_clearing_of_exhaustion hw (linearExample_prices hw) (fun h => by
    rw [linearExample_consumer_demand hw, twoOutputDemand_budget (linearExample_prices hw),
      linearExample_wealth hw]) i
  simpa [linearExampleEconomy, twoFirmEconomy, Fin.sum_univ_two, linearExampleEndowment,
    two_mul, add_assoc] using hh

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Necessity in the linear-production equilibrium calculations

Kreps I, Problems 14.3--14.4, pp. 355--356. A common endowment `(b,b,5)` with
`0 ≤ b ≤ 5` covers both exercises. Primitive optimality forces both firms active,
the relative prices `(4,3,12)`, and the displayed unique consumption and production
allocations. No activity or unit-cost equality is assumed.
-/

namespace Kreps.GeneralEquilibrium

/-- The unique consumption allocation in the common linear-production family. -/
noncomputable def linearExampleAllocation (b : ℝ) (h : Fin 2) : Fin 3 → ℝ :=
  if h = 0 then ![(7 * b + 60) / 10, (7 * b + 60) / 5, 0]
  else ![(7 * b + 60) / 8, (7 * b + 60) / 6, 0]

/-- The unique firm netput plans in the common linear-production family. -/
noncomputable def linearExampleProduction (b : ℝ) (f : Fin 2) : Fin 3 → ℝ :=
  if f = 0 then ![(540 - 17 * b) / 40, 0, -(540 - 17 * b) / 120]
  else ![0, (660 + 17 * b) / 30, -(660 + 17 * b) / 120]

/-- The four expenditure identities following from the two literal utility coefficients. -/
theorem linearExample_expenditures {b : ℝ} {hb : 0 ≤ b} {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    p 0 * x 0 0 = (2 / 5) * (b * p 0 + b * p 1 + 5 * p 2) ∧
    p 1 * x 0 1 = (3 / 5) * (b * p 0 + b * p 1 + 5 * p 2) ∧
    p 0 * x 1 0 = (1 / 2) * (b * p 0 + b * p 1 + 5 * p 2) ∧
    p 1 * x 1 1 = (1 / 2) * (b * p 0 + b * p 1 + 5 * p 2) := by
  have hp := linearExample_prices hw
  rw [linearExample_consumer_demand hw 0, linearExample_consumer_demand hw 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [twoOutputDemand, productionUtilityWeight]
  all_goals field_simp [(hp 0).ne', (hp 1).ne']

/-- The initial endowments are too small to support consumer demands with either firm inactive. -/
theorem linearExample_firms_active {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    z 0 2 < 0 ∧ z 1 2 < 0 := by
  have hp := linearExample_prices hw
  have hv := linearExample_expenditures hw
  have hcost := linearExample_unit_costs hw
  have hz0 := hw.production_mem 0
  have hz1 := hw.production_mem 1
  change z 0 1 = 0 ∧ z 0 2 ≤ 0 ∧ z 0 0 ≤ -3 * z 0 2 at hz0
  change z 1 0 = 0 ∧ z 1 2 ≤ 0 ∧ z 1 1 ≤ -4 * z 1 2 at hz1
  have hc0 := linearExample_exact_clearing hw 0
  have hc1 := linearExample_exact_clearing hw 1
  change x 0 0 + x 1 0 = 2 * b + z 0 0 + z 1 0 at hc0
  change x 0 1 + x 1 1 = 2 * b + z 0 1 + z 1 1 at hc1
  constructor
  · by_contra hn
    have hzero : z 0 2 = 0 := le_antisymm hz0.2.1 (le_of_not_gt hn)
    rw [hzero] at hz0
    have hs : x 0 0 + x 1 0 ≤ 2 * b := by linarith [hz0.2.2, hz1.1]
    have hm := mul_le_mul_of_nonneg_left hs (hp 0).le
    have hbp := mul_le_mul_of_nonneg_right hb5 (hp 0).le
    have hbn := mul_nonneg hb (hp 1).le
    nlinarith [hp 0, hv.1, hv.2.2.1, hcost.1]
  · by_contra hn
    have hzero : z 1 2 = 0 := le_antisymm hz1.2.1 (le_of_not_gt hn)
    rw [hzero] at hz1
    have hs : x 0 1 + x 1 1 ≤ 2 * b := by linarith [hz0.1, hz1.2.2]
    have hm := mul_le_mul_of_nonneg_left hs (hp 1).le
    have hbp := mul_le_mul_of_nonneg_right hb5 (hp 1).le
    have hbn := mul_nonneg hb (hp 0).le
    nlinarith [hp 1, hv.2.1, hv.2.2.2, hcost.2]

/-- Active linear firms force equality of input cost and output revenue per input unit. -/
theorem linearExample_price_equalities {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    p 2 = 3 * p 0 ∧ p 2 = 4 * p 1 := by
  have hp := linearExample_prices hw
  have hactive := linearExample_firms_active hb5 hw
  have hcost := linearExample_unit_costs hw
  have hz0 := hw.production_mem 0
  have hz1 := hw.production_mem 1
  change z 0 1 = 0 ∧ z 0 2 ≤ 0 ∧ z 0 0 ≤ -3 * z 0 2 at hz0
  change z 1 0 = 0 ∧ z 1 2 ≤ 0 ∧ z 1 1 ≤ -4 * z 1 2 at hz1
  have hpr0 := linearExample_profits hw 0
  have hpr1 := linearExample_profits hw 1
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hz0.1, hz1.1, mul_zero, zero_add] at hpr0 hpr1
  constructor
  · apply le_antisymm _ hcost.1
    by_contra hn
    have hm := mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge hn)) hactive.1
    have hs := mul_le_mul_of_nonneg_left hz0.2.2 (hp 0).le
    nlinarith
  · apply le_antisymm _ hcost.2
    by_contra hn
    have hm := mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge hn)) hactive.2
    have hs := mul_le_mul_of_nonneg_left hz1.2.2 (hp 1).le
    nlinarith

/-- Every equilibrium price is a positive rescaling of `(4,3,12)`. -/
theorem linearExample_price_ray {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] := by
  have hp := linearExample_prices hw
  have he := linearExample_price_equalities hb5 hw
  refine ⟨p 2 / 12, div_pos (hp 2) (by norm_num), ?_⟩
  funext i
  fin_cases i
  · change p 0 = 4 * (p 2 / 12)
    linarith [he.1]
  · change p 1 = 3 * (p 2 / 12)
    linarith [he.2]
  · change p 2 = 12 * (p 2 / 12)
    ring

/-- Substituting the derived relative prices uniquely fixes both consumers' bundles. -/
theorem linearExample_allocation_unique {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    x = linearExampleAllocation b := by
  obtain ⟨t, ht, he⟩ := linearExample_price_ray hb5 hw
  funext h i
  rw [linearExample_consumer_demand hw, he]
  fin_cases h <;> fin_cases i <;>
    norm_num [twoOutputDemand, productionUtilityWeight, linearExampleAllocation]
  all_goals field_simp [ht.ne']
  all_goals ring

/-- Exact clearing and zero profits uniquely fix the two production plans. -/
theorem linearExample_production_unique {b : ℝ} {hb : 0 ≤ b} (hb5 : b ≤ 5)
    {owner : Fin 2 → Fin 2} {p x z}
    (hw : WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z) :
    z = linearExampleProduction b := by
  have hp := linearExample_prices hw
  have hprice := linearExample_price_equalities hb5 hw
  have hx := linearExample_allocation_unique hb5 hw
  have hz0 := hw.production_mem 0
  have hz1 := hw.production_mem 1
  change z 0 1 = 0 ∧ z 0 2 ≤ 0 ∧ z 0 0 ≤ -3 * z 0 2 at hz0
  change z 1 0 = 0 ∧ z 1 2 ≤ 0 ∧ z 1 1 ≤ -4 * z 1 2 at hz1
  have hc0 := linearExample_exact_clearing hw 0
  have hc1 := linearExample_exact_clearing hw 1
  rw [hx] at hc0 hc1
  norm_num [linearExampleAllocation, linearExampleEndowment, hz0.1, hz1.1] at hc0 hc1
  have hout0 : z 0 0 = (540 - 17 * b) / 40 := by linarith
  have hout1 : z 1 1 = (660 + 17 * b) / 30 := by linarith
  have hpr0 := linearExample_profits hw 0
  have hpr1 := linearExample_profits hw 1
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hz0.1, hz1.1, mul_zero, zero_add] at hpr0 hpr1
  have hin0 : z 0 2 = -(540 - 17 * b) / 120 := by
    apply mul_left_cancel₀ (hp 0).ne'
    rw [hprice.1, hout0] at hpr0
    nlinarith
  have hin1 : z 1 2 = -(660 + 17 * b) / 120 := by
    apply mul_left_cancel₀ (hp 1).ne'
    rw [hprice.2, hout1] at hpr1
    nlinarith
  funext f i
  fin_cases f <;> fin_cases i
  · exact hout0
  · exact hz0.1
  · exact hin0
  · exact hz1.1
  · exact hout1
  · exact hin1

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complete answers to the literal linear-production exercises

Kreps I, Problems 14.3--14.4, pp. 355--356. Every equilibrium and its positive
price rescalings are characterized. The result holds for every whole-firm owner
assignment, and therefore includes the requested reversal of shareholdings.
-/

namespace Kreps.GeneralEquilibrium

/-- The displayed production plans satisfy the two literal technologies. -/
theorem linearExampleProduction_feasible {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5) (f : Fin 2) :
    linearExampleProduction b f ∈ linearExampleTechnology f := by
  fin_cases f <;> norm_num [linearExampleProduction, linearExampleTechnology]
  all_goals constructor <;> linarith

/-- At the representative prices both displayed firms earn exactly zero profit. -/
theorem linearExampleProduction_profit (b : ℝ) (f : Fin 2) :
    (![4, 3, 12] : Fin 3 → ℝ) ⬝ᵥ linearExampleProduction b f = 0 := by
  fin_cases f <;> norm_num [linearExampleProduction, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Every feasible production plan has nonpositive profit at the representative prices. -/
theorem linearExampleProduction_optimal (f : Fin 2) {y : Fin 3 → ℝ}
    (hy : y ∈ linearExampleTechnology f) : (![4, 3, 12] : Fin 3 → ℝ) ⬝ᵥ y ≤ 0 := by
  fin_cases f
  · change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ -3 * y 2 at hy
    norm_num [dotProduct, Fin.sum_univ_succ, hy.1]
    linarith [hy.2.2]
  · change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ -4 * y 2 at hy
    norm_num [dotProduct, Fin.sum_univ_succ, hy.1]
    linarith [hy.2.2]

/-- Wealth at the displayed production plans equals the common endowment value. -/
theorem linearExample_representative_wealth {b : ℝ} (hb : 0 ≤ b)
    (owner : Fin 2 → Fin 2) (h : Fin 2) :
    wealth (linearExampleEconomy b hb owner) ![4, 3, 12] (linearExampleProduction b) h =
      7 * b + 60 := by
  simp only [wealth, linearExampleProduction_profit, mul_zero, Finset.sum_const_zero, add_zero]
  change (![4, 3, 12] : Fin 3 → ℝ) ⬝ᵥ ![b, b, 5] = _
  norm_num [dotProduct, Fin.sum_univ_succ]
  ring

/-- At representative prices the displayed allocation is exactly the global consumer demand. -/
theorem linearExample_representative_demand (b : ℝ) (h : Fin 2) :
    linearExampleAllocation b h =
      twoOutputDemand (productionUtilityWeight h) ![4, 3, 12] (7 * b + 60) := by
  funext i
  fin_cases h <;> fin_cases i <;>
    norm_num [linearExampleAllocation, twoOutputDemand, productionUtilityWeight] <;> ring

/-- The displayed consumption and production quantities exactly exhaust aggregate resources. -/
theorem linearExample_representative_clearing (b : ℝ) (i : Fin 3) :
    linearExampleAllocation b 0 i + linearExampleAllocation b 1 i =
      2 * linearExampleEndowment b 0 i +
        linearExampleProduction b 0 i + linearExampleProduction b 1 i := by
  fin_cases i <;> norm_num [linearExampleAllocation, linearExampleEndowment,
    linearExampleProduction] <;> ring

/-- The representative equilibrium satisfies all consumer and firm optimization clauses. -/
theorem linearExample_representative_equilibrium {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5)
    (owner : Fin 2 → Fin 2) :
    WalrasianEquilibrium (linearExampleEconomy b hb owner) ![4, 3, 12]
      (linearExampleAllocation b) (linearExampleProduction b) := by
  have hp : ∀ i : Fin 3, 0 < (![4, 3, 12] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hw : 0 < 7 * b + 60 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [linearExample_representative_demand]
    have ha := productionUtilityWeight_bounds h
    exact (twoOutputDemand_feasible ha.1 ha.2 hp hw).1
  · intro h
    rw [linearExample_representative_demand, twoOutputDemand_budget hp,
      linearExample_representative_wealth]
  · intro h y hy hb'
    have ha := productionUtilityWeight_bounds h
    rw [linearExample_representative_wealth] at hb'
    change twoOutputUtility (productionUtilityWeight h) y ≤
      twoOutputUtility (productionUtilityWeight h) (linearExampleAllocation b h)
    rw [linearExample_representative_demand]
    exact twoOutputDemand_optimal ha.1 ha.2 hp hw hy hb'
  · exact linearExampleProduction_feasible hb hb5
  · intro f y hy
    rw [linearExampleProduction_profit]
    exact linearExampleProduction_optimal f hy
  · intro i
    have hh := linearExample_representative_clearing b i
    change (∑ h, linearExampleAllocation b h i) ≤
      (∑ h, linearExampleEndowment b h i) + ∑ f, linearExampleProduction b f i
    simpa [Fin.sum_univ_two, linearExampleEndowment, two_mul, add_assoc] using hh.le

/-- Every equilibrium in the family, with existence and all positive price scales included. -/
theorem linearExample_equilibrium_iff {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5)
    (owner : Fin 2 → Fin 2) (p : Fin 3 → ℝ) (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] ∧
        x = linearExampleAllocation b ∧ z = linearExampleProduction b := by
  constructor
  · intro hw
    obtain ⟨t, ht, hp⟩ := linearExample_price_ray hb5 hw
    exact ⟨t, ht, hp, linearExample_allocation_unique hb5 hw,
      linearExample_production_unique hb5 hw⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    have hh := proposition_14_4a (linearExample_representative_equilibrium hb hb5 owner) ht
    convert hh using 1
    funext i
    fin_cases i <;> simp <;> ring

/-- Zero profits make every whole-firm ownership assignment give exactly the same equilibria. -/
theorem linearExample_ownership_invariant {b : ℝ} (hb : 0 ≤ b) (hb5 : b ≤ 5)
    (owner owner' : Fin 2 → Fin 2) (p : Fin 3 → ℝ) (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy b hb owner) p x z ↔
      WalrasianEquilibrium (linearExampleEconomy b hb owner') p x z := by
  rw [linearExample_equilibrium_iff hb hb5, linearExample_equilibrium_iff hb hb5]

/-- **Problem 14.3:** all equilibria for `(0,0,5)` endowments and either ownership assignment. -/
theorem problem_14_3 (owner : Fin 2 → Fin 2) (p : Fin 3 → ℝ)
    (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy 0 (by norm_num) owner) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] ∧
        x = ![![6, 12, 0], ![15 / 2, 10, 0]] ∧
        z = ![![27 / 2, 0, -9 / 2], ![0, 22, -11 / 2]] := by
  have hx : linearExampleAllocation 0 = ![![6, 12, 0], ![15 / 2, 10, 0]] := by
    funext h i
    fin_cases h <;> fin_cases i <;> norm_num [linearExampleAllocation]
  have hz : linearExampleProduction 0 = ![![27 / 2, 0, -9 / 2], ![0, 22, -11 / 2]] := by
    funext f i
    fin_cases f <;> fin_cases i <;> norm_num [linearExampleProduction]
  simpa only [hx, hz] using linearExample_equilibrium_iff
    (b := 0) (by norm_num) (by norm_num) owner p x z

/-- **Problem 14.4:** all equilibria after both endowments change to `(5,5,5)`. -/
theorem problem_14_4 (owner : Fin 2 → Fin 2) (p : Fin 3 → ℝ)
    (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (linearExampleEconomy 5 (by norm_num) owner) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![4 * t, 3 * t, 12 * t] ∧
        x = ![![19 / 2, 19, 0], ![95 / 8, 95 / 6, 0]] ∧
        z = ![![91 / 8, 0, -91 / 24], ![0, 149 / 6, -149 / 24]] := by
  have hx : linearExampleAllocation 5 = ![![19 / 2, 19, 0], ![95 / 8, 95 / 6, 0]] := by
    funext h i
    fin_cases h <;> fin_cases i <;> norm_num [linearExampleAllocation]
  have hz : linearExampleProduction 5 = ![![91 / 8, 0, -91 / 24], ![0, 149 / 6, -149 / 24]] := by
    funext f i
    fin_cases f <;> fin_cases i <;> norm_num [linearExampleProduction]
  simpa only [hx, hz] using linearExample_equilibrium_iff
    (b := 5) (by norm_num) (by norm_num) owner p x z

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The literal cube-root and square-root technologies

Kreps I, Problem 14.5, p. 356. Visual inspection is essential: the first exponent
is `1/3`, whereas the second is `1/2`. The technologies below preserve those
distinct powers. Root identities and explicit productive-input improvements are
proved from their nonnegative domains.
-/

namespace Kreps.GeneralEquilibrium

/-- The two nonlinear technologies in Problem 14.5, with negative input netputs. -/
noncomputable def nonlinearExampleTechnology (f : Fin 2) : Set (Fin 3 → ℝ) :=
  if f = 0 then {z | z 1 = 0 ∧ z 2 ≤ 0 ∧ z 0 ≤ 3 * (-z 2) ^ (1 / 3 : ℝ)}
  else {z | z 0 = 0 ∧ z 2 ≤ 0 ∧ z 1 ≤ 2 * Real.sqrt (-z 2)}

/-- The square-root notation in the second technology is exactly the printed real exponent. -/
theorem nonlinear_second_power (s : ℝ) : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s

/-- The nonnegative cube root has the original input as its third power. -/
theorem nonnegative_cube_root_cubed {s : ℝ} (hs : 0 ≤ s) : (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
  simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 3) hs (by norm_num)

/-- Cubing a nonnegative quantity and taking the literal cube root recovers it. -/
theorem nonnegative_cube_root_cube {s : ℝ} (hs : 0 ≤ s) : (s ^ 3) ^ (1 / 3 : ℝ) = s := by
  simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (n := 3) hs (by norm_num)

/-- Both nonlinear firms can do nothing. -/
theorem nonlinearExample_zero (f : Fin 2) : 0 ∈ nonlinearExampleTechnology f := by
  fin_cases f <;> norm_num [nonlinearExampleTechnology]

/-- Both literal production sets are closed. -/
theorem nonlinearExample_closed (f : Fin 2) : IsClosed (nonlinearExampleTechnology f) := by
  fin_cases f
  · exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 0) (continuous_const.mul
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
            (continuous_apply 2).neg))))
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 1) (by fun_prop)))

/-- Every first-firm plan is improved in output by increasing its nonnegative cube-root input. -/
theorem nonlinearExample_productive_first :
    ProductiveInputFor (nonlinearExampleTechnology 0) 0 := by
  intro y hy
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ 3 * (-y 2) ^ (1 / 3 : ℝ) at hy
  let r := (-y 2) ^ (1 / 3 : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg (neg_nonneg.mpr hy.2.1) _
  have hr3 : r ^ 3 = -y 2 := nonnegative_cube_root_cubed (neg_nonneg.mpr hy.2.1)
  refine ⟨![3 * (r + 1), 0, -(r + 1) ^ 3], ?_, ?_, ?_, ?_⟩
  · change 0 = 0 ∧ -(r + 1) ^ 3 ≤ 0 ∧
      3 * (r + 1) ≤ 3 * (-(-(r + 1) ^ 3)) ^ (1 / 3 : ℝ)
    rw [neg_neg, nonnegative_cube_root_cube (by linarith : 0 ≤ r + 1)]
    exact ⟨rfl, neg_nonpos.mpr (pow_nonneg (by linarith) 3), le_rfl⟩
  · change 0 < 3 * (r + 1) - y 0
    have hh : y 0 ≤ 3 * r := hy.2.2
    linarith
  · change -(r + 1) ^ 3 - y 2 < 0
    nlinarith [sq_nonneg r]
  · intro l hl0 hl2
    fin_cases l <;> simp_all

/-- Every second-firm plan is improved in output by increasing its square-root input. -/
theorem nonlinearExample_productive_second :
    ProductiveInputFor (nonlinearExampleTechnology 1) 1 := by
  intro y hy
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ 2 * Real.sqrt (-y 2) at hy
  let r := Real.sqrt (-y 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = -y 2 := Real.sq_sqrt (neg_nonneg.mpr hy.2.1)
  refine ⟨![0, 2 * (r + 1), -(r + 1) ^ 2], ?_, ?_, ?_, ?_⟩
  · change 0 = 0 ∧ -(r + 1) ^ 2 ≤ 0 ∧
      2 * (r + 1) ≤ 2 * Real.sqrt (-(-(r + 1) ^ 2))
    rw [neg_neg, Real.sqrt_sq (by linarith : 0 ≤ r + 1)]
    exact ⟨rfl, neg_nonpos.mpr (sq_nonneg _), le_rfl⟩
  · change 0 < 2 * (r + 1) - y 1
    have hh : y 1 ≤ 2 * r := hy.2.2
    linarith
  · change -(r + 1) ^ 2 - y 2 < 0
    nlinarith
  · intro l hl1 hl2
    fin_cases l <;> simp_all

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Global profit bounds for the root technologies

Kreps I, Problem 14.5, p. 356. Writing input as a cube or a square reduces profit
maximization to exact polynomial factorizations. The resulting global bounds and
equality characterizations replace any unproved first-order sufficiency assertion.
-/

namespace Kreps.GeneralEquilibrium

/-- The first firm's profit gap factors into a negative squared deviation. -/
theorem cubic_profit_gap (c r u : ℝ) :
    (3 * (c * r ^ 2) * u - c * u ^ 3) - 2 * c * r ^ 3 =
      -(c * (u + 2 * r)) * (u - r) ^ 2 := by ring

/-- The cube-root technology's candidate globally maximizes profit over every nonnegative input. -/
theorem cubic_profit_bound {c r u : ℝ} (hc : 0 < c) (hr : 0 < r) (hu : 0 ≤ u) :
    3 * (c * r ^ 2) * u - c * u ^ 3 ≤ 2 * c * r ^ 3 := by
  have hm : 0 < c * (u + 2 * r) := mul_pos hc (by linarith)
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (sq_nonneg (u - r))
  rw [← cubic_profit_gap] at hh
  exact sub_nonpos.mp hh

/-- Equality in the cubic profit bound holds only at the candidate input root. -/
theorem cubic_profit_eq_iff {c r u : ℝ} (hc : 0 < c) (hr : 0 < r) (hu : 0 ≤ u) :
    3 * (c * r ^ 2) * u - c * u ^ 3 = 2 * c * r ^ 3 ↔ u = r := by
  constructor
  · intro he
    have hg := cubic_profit_gap c r u
    rw [he, sub_self] at hg
    have hm : -(c * (u + 2 * r)) ≠ 0 := neg_ne_zero.mpr
      (mul_pos hc (show 0 < u + 2 * r by linarith)).ne'
    have hs := (mul_eq_zero.mp hg.symm).resolve_left hm
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    ring

/-- The second firm's profit gap is a negative square. -/
theorem quadratic_profit_gap (c r u : ℝ) :
    (2 * (c * r) * u - c * u ^ 2) - c * r ^ 2 = -c * (u - r) ^ 2 := by ring

/-- The square-root technology's candidate globally maximizes profit. -/
theorem quadratic_profit_bound {c r u : ℝ} (hc : 0 < c) :
    2 * (c * r) * u - c * u ^ 2 ≤ c * r ^ 2 := by
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg (u - r))
  rw [← quadratic_profit_gap] at hh
  exact sub_nonpos.mp hh

/-- Equality in the quadratic profit bound holds only at the candidate input root. -/
theorem quadratic_profit_eq_iff {c r u : ℝ} (hc : 0 < c) :
    2 * (c * r) * u - c * u ^ 2 = c * r ^ 2 ↔ u = r := by
  constructor
  · intro he
    have hg := quadratic_profit_gap c r u
    rw [he, sub_self] at hg
    have hs := (mul_eq_zero.mp hg.symm).resolve_left (neg_ne_zero.mpr hc.ne')
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    ring

/-- The first firm's frontier plan parameterized by the cube root of input. -/
def cubeRootPlan (r : ℝ) : Fin 3 → ℝ := ![3 * r, 0, -r ^ 3]

/-- The second firm's frontier plan parameterized by the square root of input. -/
def squareRootPlan (s : ℝ) : Fin 3 → ℝ := ![0, 2 * s, -s ^ 2]

/-- Every nonnegative cube-root parameter gives a feasible first-firm frontier plan. -/
theorem cubeRootPlan_mem {r : ℝ} (hr : 0 ≤ r) : cubeRootPlan r ∈ nonlinearExampleTechnology 0 := by
  change 0 = 0 ∧ -r ^ 3 ≤ 0 ∧ 3 * r ≤ 3 * (-(-r ^ 3)) ^ (1 / 3 : ℝ)
  rw [neg_neg, nonnegative_cube_root_cube hr]
  exact ⟨rfl, neg_nonpos.mpr (pow_nonneg hr 3), le_rfl⟩

/-- Every nonnegative square-root parameter gives a feasible second-firm frontier plan. -/
theorem squareRootPlan_mem {s : ℝ} (hs : 0 ≤ s) :
    squareRootPlan s ∈ nonlinearExampleTechnology 1 := by
  change 0 = 0 ∧ -s ^ 2 ≤ 0 ∧ 2 * s ≤ 2 * Real.sqrt (-(-s ^ 2))
  rw [neg_neg, Real.sqrt_sq hs]
  exact ⟨rfl, neg_nonpos.mpr (sq_nonneg s), le_rfl⟩

/-- The cube-root candidate earns twice the value of its input at its supporting relative price. -/
theorem cubeRootPlan_profit {p : Fin 3 → ℝ} {r : ℝ} (hp : p 0 = p 2 * r ^ 2) :
    p ⬝ᵥ cubeRootPlan r = 2 * p 2 * r ^ 3 := by
  simp [cubeRootPlan, dotProduct, Fin.sum_univ_succ, hp]
  ring

/-- The square-root candidate earns the value of its input at its supporting relative price. -/
theorem squareRootPlan_profit {p : Fin 3 → ℝ} {s : ℝ} (hp : p 1 = p 2 * s) :
    p ⬝ᵥ squareRootPlan s = p 2 * s ^ 2 := by
  simp [squareRootPlan, dotProduct, Fin.sum_univ_succ, hp]
  ring

/-- The cube-root candidate maximizes profit on the exact literal technology. -/
theorem cubeRootPlan_optimal {p : Fin 3 → ℝ} {r : ℝ}
    (hp2 : 0 < p 2) (hr : 0 < r) (hp : p 0 = p 2 * r ^ 2)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 0) :
    p ⬝ᵥ y ≤ p ⬝ᵥ cubeRootPlan r := by
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ 3 * (-y 2) ^ (1 / 3 : ℝ) at hy
  let u := (-y 2) ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (neg_nonneg.mpr hy.2.1) _
  have hu3 : u ^ 3 = -y 2 := nonnegative_cube_root_cubed (neg_nonneg.mpr hy.2.1)
  have hb := cubic_profit_bound hp2 hr hu
  have hp0 : 0 < p 0 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp0.le
  rw [cubeRootPlan_profit hp]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add]
  change p 0 * y 0 + p 2 * y 2 ≤ 2 * p 2 * r ^ 3
  change p 0 * y 0 ≤ p 0 * (3 * u) at houtput
  rw [hp] at houtput ⊢
  nlinarith [congrArg (fun v : ℝ => p 2 * v) hu3]

/-- The square-root candidate maximizes profit on the exact literal technology. -/
theorem squareRootPlan_optimal {p : Fin 3 → ℝ} {s : ℝ}
    (hp2 : 0 < p 2) (hs : 0 < s) (hp : p 1 = p 2 * s)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 1) :
    p ⬝ᵥ y ≤ p ⬝ᵥ squareRootPlan s := by
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ 2 * Real.sqrt (-y 2) at hy
  let u := Real.sqrt (-y 2)
  have hu2 : u ^ 2 = -y 2 := Real.sq_sqrt (neg_nonneg.mpr hy.2.1)
  have hb := quadratic_profit_bound (r := s) (u := u) hp2
  have hp1 : 0 < p 1 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp1.le
  rw [squareRootPlan_profit hp]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add]
  change p 1 * y 1 + p 2 * y 2 ≤ p 2 * s ^ 2
  change p 1 * y 1 ≤ p 1 * (2 * u) at houtput
  rw [hp] at houtput ⊢
  nlinarith [congrArg (fun v : ℝ => p 2 * v) hu2]

/-- Equality with the first firm's maximal profit determines its entire production plan. -/
theorem cubeRootPlan_unique {p : Fin 3 → ℝ} {r : ℝ}
    (hp2 : 0 < p 2) (hr : 0 < r) (hp : p 0 = p 2 * r ^ 2)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 0)
    (ho : p ⬝ᵥ cubeRootPlan r ≤ p ⬝ᵥ y) : y = cubeRootPlan r := by
  have he := le_antisymm (cubeRootPlan_optimal hp2 hr hp hy) ho
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ 3 * (-y 2) ^ (1 / 3 : ℝ) at hy
  let u := (-y 2) ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (neg_nonneg.mpr hy.2.1) _
  have hu3 : u ^ 3 = -y 2 := nonnegative_cube_root_cubed (neg_nonneg.mpr hy.2.1)
  have hp0 : 0 < p 0 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp0.le
  change p 0 * y 0 ≤ p 0 * (3 * u) at houtput
  rw [cubeRootPlan_profit hp] at he
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add] at he
  change p 0 * y 0 + p 2 * y 2 = 2 * p 2 * r ^ 3 at he
  have heq : 3 * (p 2 * r ^ 2) * u - p 2 * u ^ 3 = 2 * p 2 * r ^ 3 := by
    apply le_antisymm (cubic_profit_bound hp2 hr hu)
    rw [hp] at houtput he
    nlinarith [congrArg (fun v : ℝ => p 2 * v) hu3]
  have hur := (cubic_profit_eq_iff hp2 hr hu).mp heq
  have h2 : y 2 = -r ^ 3 := by rw [hur] at hu3; linarith
  have h0 : y 0 = 3 * r := by
    rw [h2, hp] at he
    have hh : p 0 * y 0 = p 0 * (3 * r) := by rw [hp]; nlinarith [he]
    exact mul_left_cancel₀ hp0.ne' hh
  funext i
  fin_cases i
  · exact h0
  · exact hy.1
  · exact h2

/-- Equality with the second firm's maximal profit determines its entire production plan. -/
theorem squareRootPlan_unique {p : Fin 3 → ℝ} {s : ℝ}
    (hp2 : 0 < p 2) (hs : 0 < s) (hp : p 1 = p 2 * s)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 1)
    (ho : p ⬝ᵥ squareRootPlan s ≤ p ⬝ᵥ y) : y = squareRootPlan s := by
  have he := le_antisymm (squareRootPlan_optimal hp2 hs hp hy) ho
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ 2 * Real.sqrt (-y 2) at hy
  let u := Real.sqrt (-y 2)
  have hu2 : u ^ 2 = -y 2 := Real.sq_sqrt (neg_nonneg.mpr hy.2.1)
  have hp1 : 0 < p 1 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp1.le
  change p 1 * y 1 ≤ p 1 * (2 * u) at houtput
  rw [squareRootPlan_profit hp] at he
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add] at he
  change p 1 * y 1 + p 2 * y 2 = p 2 * s ^ 2 at he
  have heq : 2 * (p 2 * s) * u - p 2 * u ^ 2 = p 2 * s ^ 2 := by
    apply le_antisymm (quadratic_profit_bound hp2)
    rw [hp] at houtput he
    nlinarith [congrArg (fun v : ℝ => p 2 * v) hu2]
  have hus := (quadratic_profit_eq_iff hp2).mp heq
  have h2 : y 2 = -s ^ 2 := by rw [hus] at hu2; linarith
  have h1 : y 1 = 2 * s := by
    rw [h2, hp] at he
    have hh : p 1 * y 1 = p 1 * (2 * s) := by rw [hp]; nlinarith [he]
    exact mul_left_cancel₀ hp1.ne' hh
  funext i
  fin_cases i
  · exact hy.1
  · exact h1
  · exact h2

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium identities for the nonlinear production exercise

Kreps I, Problem 14.5, p. 356. All households start with five input units and no
outputs. Firm ownership may be reversed. Prices, profit-maximizing plans, wealth,
consumer demands and exact resource exhaustion are derived from equilibrium.
-/

namespace Kreps.GeneralEquilibrium

/-- Original ownership assigns firm one to Alice; reversal exchanges the two firms. -/
def nonlinearExampleOwner (reverse : Bool) (f : Fin 2) : Fin 2 :=
  if reverse then 1 - f else f

/-- The literal nonlinear economy with either of the requested ownership assignments. -/
noncomputable def nonlinearExampleEconomy (reverse : Bool) : Economy (Fin 2) (Fin 2) 3 :=
  twoFirmEconomy nonlinearExampleTechnology nonlinearExample_zero (linearExampleEndowment 0)
    (linearExampleEndowment_nonnegative (by norm_num)) (nonlinearExampleOwner reverse)

/-- Equilibrium implies strict positivity of all three prices, including the input price. -/
theorem nonlinearExample_prices {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) : ∀ i, 0 < p i :=
  twoFirm_prices_positive hw nonlinearExample_productive_first nonlinearExample_productive_second
    (by norm_num [linearExampleEndowment])

/-- Both consumers have strictly positive wealth because their input endowments have value. -/
theorem nonlinearExample_wealth_positive {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) (h : Fin 2) :
    0 < wealth (nonlinearExampleEconomy reverse) p z h :=
  twoFirm_wealth_positive hw (nonlinearExample_prices hw 2)
    (by norm_num [linearExampleEndowment])

/-- The two profit-maximizing plans are uniquely determined by the relative output prices. -/
theorem nonlinearExample_production {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ p 0 = p 2 * r ^ 2 ∧ p 1 = p 2 * s ∧
      z 0 = cubeRootPlan r ∧ z 1 = squareRootPlan s := by
  have hp := nonlinearExample_prices hw
  let r := Real.sqrt (p 0 / p 2)
  let s := p 1 / p 2
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (hp 0) (hp 2))
  have hs : 0 < s := div_pos (hp 1) (hp 2)
  have hp0 : p 0 = p 2 * r ^ 2 := by
    rw [show r ^ 2 = p 0 / p 2 from Real.sq_sqrt (div_pos (hp 0) (hp 2)).le]
    field_simp [(hp 2).ne']
  have hp1 : p 1 = p 2 * s := by dsimp [s]; field_simp [(hp 2).ne']
  refine ⟨r, s, hr, hs, hp0, hp1, ?_, ?_⟩
  · exact cubeRootPlan_unique (hp 2) hr hp0 (hw.production_mem 0)
      (hw.firm_optimal 0 _ (cubeRootPlan_mem hr.le))
  · exact squareRootPlan_unique (hp 2) hs hp1 (hw.production_mem 1)
      (hw.firm_optimal 1 _ (squareRootPlan_mem hs.le))

/-- The two households' wealth formulas include exactly their respective firm profits. -/
theorem nonlinearExample_wealth (reverse : Bool) (p : Fin 3 → ℝ)
    (z : Fin 2 → Fin 3 → ℝ) :
    wealth (nonlinearExampleEconomy reverse) p z 0 =
      5 * p 2 + (if reverse then p ⬝ᵥ z 1 else p ⬝ᵥ z 0) ∧
    wealth (nonlinearExampleEconomy reverse) p z 1 =
      5 * p 2 + (if reverse then p ⬝ᵥ z 0 else p ⬝ᵥ z 1) := by
  cases reverse <;>
    norm_num [wealth, nonlinearExampleEconomy, twoFirmEconomy, nonlinearExampleOwner,
      linearExampleEndowment, dotProduct, Fin.sum_univ_succ] <;> ring_nf

/-- Global utility maximization fixes expenditure shares and zero consumption of the input. -/
theorem nonlinearExample_consumer_demand {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) (h : Fin 2) :
    x h = twoOutputDemand (productionUtilityWeight h) p
      (wealth (nonlinearExampleEconomy reverse) p z h) :=
  twoFirm_equilibrium_demand hw (nonlinearExample_prices hw)
    (by norm_num [linearExampleEndowment])

/-- Every market clears exactly, because the derived demands exhaust wealth at positive prices. -/
theorem nonlinearExample_exact_clearing {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) (i : Fin 3) :
    x 0 i + x 1 i = 2 * linearExampleEndowment 0 0 i + z 0 i + z 1 i := by
  have hh := exact_clearing_of_exhaustion hw (nonlinearExample_prices hw) (fun h => by
    rw [nonlinearExample_consumer_demand hw, twoOutputDemand_budget (nonlinearExample_prices hw)]) i
  simpa [nonlinearExampleEconomy, twoFirmEconomy, Fin.sum_univ_two, linearExampleEndowment,
    two_mul, add_assoc] using hh

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Unique quantities in the nonlinear production economy

Kreps I, Problem 14.5, p. 356. Exact market clearing and the derived expenditure
shares determine the input split: `95/27,175/27` under original ownership, and
`85/24,155/24` after reversal. No price normalization is assumed in this derivation.
-/

namespace Kreps.GeneralEquilibrium

/-- Input used by the first firm, with the original or reversed ownership. -/
noncomputable def nonlinearFirstInput (reverse : Bool) : ℝ :=
  if reverse then 85 / 24 else 95 / 27

/-- Input used by the second firm, with the original or reversed ownership. -/
noncomputable def nonlinearSecondInput (reverse : Bool) : ℝ :=
  if reverse then 155 / 24 else 175 / 27

/-- Both derived inputs are positive and exactly exhaust the ten available units. -/
theorem nonlinear_inputs (reverse : Bool) :
    0 < nonlinearFirstInput reverse ∧ 0 < nonlinearSecondInput reverse ∧
      nonlinearFirstInput reverse + nonlinearSecondInput reverse = 10 := by
  cases reverse <;> norm_num [nonlinearFirstInput, nonlinearSecondInput]

/-- The first firm's cube-root input parameter. -/
noncomputable def nonlinearFirstRoot (reverse : Bool) : ℝ :=
  nonlinearFirstInput reverse ^ (1 / 3 : ℝ)

/-- The second firm's square-root input parameter. -/
noncomputable def nonlinearSecondRoot (reverse : Bool) : ℝ :=
  Real.sqrt (nonlinearSecondInput reverse)

/-- The root parameters are positive and have precisely the stated powers. -/
theorem nonlinear_roots (reverse : Bool) :
    0 < nonlinearFirstRoot reverse ∧ 0 < nonlinearSecondRoot reverse ∧
      nonlinearFirstRoot reverse ^ 3 = nonlinearFirstInput reverse ∧
      nonlinearSecondRoot reverse ^ 2 = nonlinearSecondInput reverse := by
  have hi := nonlinear_inputs reverse
  exact ⟨Real.rpow_pos_of_pos hi.1 _, Real.sqrt_pos.mpr hi.2.1,
    nonnegative_cube_root_cubed hi.1.le, Real.sq_sqrt hi.2.1.le⟩

/-- Resource exhaustion determines the sum of input powers for any equilibrium. -/
theorem nonlinearExample_input_sum {reverse : Bool} {p x z} {r s : ℝ}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z)
    (hz0 : z 0 = cubeRootPlan r) (hz1 : z 1 = squareRootPlan s) :
    r ^ 3 + s ^ 2 = 10 := by
  have hx0 : x 0 2 = 0 := by
    rw [nonlinearExample_consumer_demand hw]
    rfl
  have hx1 : x 1 2 = 0 := by
    rw [nonlinearExample_consumer_demand hw]
    rfl
  have hh := nonlinearExample_exact_clearing hw 2
  rw [hx0, hx1, hz0, hz1] at hh
  norm_num [linearExampleEndowment, cubeRootPlan, squareRootPlan] at hh
  linarith

/-- Alice and Bob spend their literal utility shares on the first output. -/
theorem nonlinearExample_first_expenditures {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    p 0 * x 0 0 = (2 / 5) * wealth (nonlinearExampleEconomy reverse) p z 0 ∧
    p 0 * x 1 0 = (1 / 2) * wealth (nonlinearExampleEconomy reverse) p z 1 := by
  have hp := nonlinearExample_prices hw
  constructor
  · rw [nonlinearExample_consumer_demand hw]
    norm_num [twoOutputDemand, productionUtilityWeight]
    field_simp [(hp 0).ne']
  · rw [nonlinearExample_consumer_demand hw]
    norm_num [twoOutputDemand, productionUtilityWeight]
    field_simp [(hp 0).ne']

/-- The equilibrium input split follows from aggregate supply and actual profit ownership. -/
theorem nonlinearExample_inputs_unique {reverse : Bool} {p x z} {r s : ℝ}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z)
    (hp0 : p 0 = p 2 * r ^ 2) (hp1 : p 1 = p 2 * s)
    (hz0 : z 0 = cubeRootPlan r) (hz1 : z 1 = squareRootPlan s) :
    r ^ 3 = nonlinearFirstInput reverse ∧ s ^ 2 = nonlinearSecondInput reverse := by
  have hp := nonlinearExample_prices hw
  have hsum := nonlinearExample_input_sum hw hz0 hz1
  have hw0 := (nonlinearExample_wealth reverse p z).1
  have hw1 := (nonlinearExample_wealth reverse p z).2
  rw [hz0, hz1, cubeRootPlan_profit hp0, squareRootPlan_profit hp1] at hw0 hw1
  have hex := nonlinearExample_first_expenditures hw
  rw [hw0, hw1] at hex
  have hclear := nonlinearExample_exact_clearing hw 0
  rw [hz0, hz1] at hclear
  norm_num [linearExampleEndowment, cubeRootPlan, squareRootPlan] at hclear
  have hvalue := congrArg (fun v : ℝ => p 0 * v) hclear
  have hresource := congrArg (fun v : ℝ => p 2 * v) hsum
  have ha : p 2 * r ^ 3 = p 2 * nonlinearFirstInput reverse := by
    rw [mul_add, hex.1, hex.2, hp0] at hvalue
    cases reverse
    · norm_num at hvalue
      change p 2 * r ^ 3 = p 2 * (95 / 27)
      linear_combination -(10 / 27 : ℝ) * hvalue + (5 / 27 : ℝ) * hresource
    · norm_num at hvalue
      change p 2 * r ^ 3 = p 2 * (85 / 24)
      linear_combination -(5 / 12 : ℝ) * hvalue + (1 / 6 : ℝ) * hresource
  have ha' := mul_left_cancel₀ (hp 2).ne' ha
  refine ⟨ha', ?_⟩
  have hi := (nonlinear_inputs reverse).2.2
  linarith

/-- The uniquely determined positive input roots equal the explicit real roots. -/
theorem nonlinearExample_roots_unique {reverse : Bool} {p x z} {r s : ℝ}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z)
    (hr : 0 < r) (hs : 0 < s) (hp0 : p 0 = p 2 * r ^ 2) (hp1 : p 1 = p 2 * s)
    (hz0 : z 0 = cubeRootPlan r) (hz1 : z 1 = squareRootPlan s) :
    r = nonlinearFirstRoot reverse ∧ s = nonlinearSecondRoot reverse := by
  have hi := nonlinearExample_inputs_unique hw hp0 hp1 hz0 hz1
  constructor
  · change r = nonlinearFirstInput reverse ^ (1 / 3 : ℝ)
    rw [← hi.1, nonnegative_cube_root_cube hr.le]
  · change s = Real.sqrt (nonlinearSecondInput reverse)
    rw [← hi.2, Real.sqrt_sq hs.le]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Explicit equilibrium candidate for the nonlinear production economy

Kreps I, Problem 14.5, p. 356. The first output price is the square of the first
input's cube root; the second output price is the second input's square root.
The input price is normalized to one here solely to display a representative.
-/

namespace Kreps.GeneralEquilibrium

/-- Representative prices for the nonlinear exercise. -/
noncomputable def nonlinearExamplePrice (reverse : Bool) : Fin 3 → ℝ :=
  ![nonlinearFirstRoot reverse ^ 2, nonlinearSecondRoot reverse, 1]

/-- The two uniquely determined frontier production plans. -/
noncomputable def nonlinearExampleProduction (reverse : Bool) : Fin 2 → Fin 3 → ℝ :=
  ![cubeRootPlan (nonlinearFirstRoot reverse), squareRootPlan (nonlinearSecondRoot reverse)]

/-- Explicit consumer allocations, including the requested reversal of ownership. -/
noncomputable def nonlinearExampleAllocation (reverse : Bool) : Fin 2 → Fin 3 → ℝ :=
  let r := nonlinearFirstRoot reverse
  let s := nonlinearSecondRoot reverse
  if reverse then ![![(22 / 17) * r, (33 / 31) * s, 0], ![(29 / 17) * r, (29 / 31) * s, 0]]
  else ![![(26 / 19) * r, (39 / 35) * s, 0], ![(31 / 19) * r, (31 / 35) * s, 0]]

/-- Representative prices are strictly positive. -/
theorem nonlinearExamplePrice_positive (reverse : Bool) :
    ∀ i, 0 < nonlinearExamplePrice reverse i := by
  have hr := nonlinear_roots reverse
  intro i
  fin_cases i
  · exact sq_pos_of_pos hr.1
  · exact hr.2.1
  · exact zero_lt_one

/-- The representative production plans belong to the exact nonlinear technologies. -/
theorem nonlinearExampleProduction_feasible (reverse : Bool) (f : Fin 2) :
    nonlinearExampleProduction reverse f ∈ nonlinearExampleTechnology f := by
  have hr := nonlinear_roots reverse
  fin_cases f
  · exact cubeRootPlan_mem hr.1.le
  · exact squareRootPlan_mem hr.2.1.le

/-- The displayed plans globally maximize both firms' profits. -/
theorem nonlinearExampleProduction_optimal (reverse : Bool) (f : Fin 2) {y : Fin 3 → ℝ}
    (hy : y ∈ nonlinearExampleTechnology f) :
    nonlinearExamplePrice reverse ⬝ᵥ y ≤
      nonlinearExamplePrice reverse ⬝ᵥ nonlinearExampleProduction reverse f := by
  have hr := nonlinear_roots reverse
  fin_cases f
  · exact cubeRootPlan_optimal zero_lt_one hr.1 (by simp [nonlinearExamplePrice]) hy
  · exact squareRootPlan_optimal zero_lt_one hr.2.1 (by simp [nonlinearExamplePrice]) hy

/-- Representative profits equal twice the first input and once the second input. -/
theorem nonlinearExampleProduction_profits (reverse : Bool) :
    nonlinearExamplePrice reverse ⬝ᵥ nonlinearExampleProduction reverse 0 =
      2 * nonlinearFirstInput reverse ∧
    nonlinearExamplePrice reverse ⬝ᵥ nonlinearExampleProduction reverse 1 =
      nonlinearSecondInput reverse := by
  have hr := nonlinear_roots reverse
  constructor
  · change nonlinearExamplePrice reverse ⬝ᵥ cubeRootPlan (nonlinearFirstRoot reverse) = _
    rw [cubeRootPlan_profit (by simp [nonlinearExamplePrice]), hr.2.2.1]
    simp [nonlinearExamplePrice]
  · change nonlinearExamplePrice reverse ⬝ᵥ squareRootPlan (nonlinearSecondRoot reverse) = _
    rw [squareRootPlan_profit (by simp [nonlinearExamplePrice]), hr.2.2.2]
    simp [nonlinearExamplePrice]

/-- The representative wealth levels depend on who owns each of the positive firm profits. -/
theorem nonlinearExample_representative_wealth (reverse : Bool) :
    wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
        (nonlinearExampleProduction reverse) 0 =
      5 + (if reverse then nonlinearSecondInput reverse else 2 * nonlinearFirstInput reverse) ∧
    wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
        (nonlinearExampleProduction reverse) 1 =
      5 + (if reverse then 2 * nonlinearFirstInput reverse else nonlinearSecondInput reverse) := by
  have hh := nonlinearExample_wealth reverse (nonlinearExamplePrice reverse)
    (nonlinearExampleProduction reverse)
  rw [(nonlinearExampleProduction_profits reverse).1,
    (nonlinearExampleProduction_profits reverse).2] at hh
  simpa [nonlinearExamplePrice] using hh

/-- Every displayed household has positive wealth. -/
theorem nonlinearExample_representative_wealth_positive (reverse : Bool) (h : Fin 2) :
    0 < wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleProduction reverse) h := by
  have hh := nonlinearExample_representative_wealth reverse
  fin_cases h
  · change 0 < wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleProduction reverse) 0
    rw [hh.1]
    cases reverse <;> norm_num [nonlinearFirstInput, nonlinearSecondInput]
  · change 0 < wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleProduction reverse) 1
    rw [hh.2]
    cases reverse <;> norm_num [nonlinearFirstInput, nonlinearSecondInput]

/-- The displayed quantities equal the global share demands at their actual endogenous wealth. -/
theorem nonlinearExample_representative_demand (reverse : Bool) (h : Fin 2) :
    nonlinearExampleAllocation reverse h = twoOutputDemand (productionUtilityWeight h)
      (nonlinearExamplePrice reverse)
      (wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
        (nonlinearExampleProduction reverse) h) := by
  have hr := nonlinear_roots reverse
  have hwealth := nonlinearExample_representative_wealth reverse
  have hr0 := hr.1.ne'
  have hs0 := hr.2.1.ne'
  funext i
  fin_cases h
  · change nonlinearExampleAllocation reverse 0 i =
      twoOutputDemand (productionUtilityWeight 0) (nonlinearExamplePrice reverse)
        (wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
          (nonlinearExampleProduction reverse) 0) i
    rw [hwealth.1]
    fin_cases i <;> cases reverse <;>
      norm_num [nonlinearExampleAllocation, twoOutputDemand, nonlinearExamplePrice,
        productionUtilityWeight, nonlinearFirstInput, nonlinearSecondInput] at *
    all_goals field_simp
    all_goals nlinarith [hr.2.2.1, hr.2.2.2]
  · change nonlinearExampleAllocation reverse 1 i =
      twoOutputDemand (productionUtilityWeight 1) (nonlinearExamplePrice reverse)
        (wealth (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
          (nonlinearExampleProduction reverse) 1) i
    rw [hwealth.2]
    fin_cases i <;> cases reverse <;>
      norm_num [nonlinearExampleAllocation, twoOutputDemand, nonlinearExamplePrice,
        productionUtilityWeight, nonlinearFirstInput, nonlinearSecondInput] at *
    all_goals field_simp
    all_goals nlinarith [hr.2.2.1, hr.2.2.2]

/-- The displayed quantities exactly exhaust aggregate endowments and production. -/
theorem nonlinearExample_representative_clearing (reverse : Bool) (i : Fin 3) :
    nonlinearExampleAllocation reverse 0 i + nonlinearExampleAllocation reverse 1 i =
      2 * linearExampleEndowment 0 0 i + nonlinearExampleProduction reverse 0 i +
        nonlinearExampleProduction reverse 1 i := by
  have hr := nonlinear_roots reverse
  fin_cases i
  · cases reverse <;> norm_num [nonlinearExampleAllocation, linearExampleEndowment,
      nonlinearExampleProduction, cubeRootPlan, squareRootPlan] <;> ring
  · cases reverse <;> norm_num [nonlinearExampleAllocation, linearExampleEndowment,
      nonlinearExampleProduction, cubeRootPlan, squareRootPlan] <;> ring
  · cases reverse <;> norm_num [nonlinearExampleAllocation, linearExampleEndowment,
      nonlinearExampleProduction, cubeRootPlan, squareRootPlan, nonlinearFirstInput,
      nonlinearSecondInput] at hr ⊢ <;> linarith [hr.2.2.1, hr.2.2.2]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complete answer to the nonlinear production exercise

Kreps I, Problem 14.5, p. 356. The explicit allocation and production plans form
an equilibrium; every equilibrium has those quantities and a positive rescaling
of the representative prices. Unlike the preceding constant-returns exercises,
reversing ownership changes production because the firms earn positive profits.
-/

namespace Kreps.GeneralEquilibrium

/-- The nonlinear representative satisfies every primitive equilibrium condition. -/
theorem nonlinearExample_representative_equilibrium (reverse : Bool) :
    WalrasianEquilibrium (nonlinearExampleEconomy reverse) (nonlinearExamplePrice reverse)
      (nonlinearExampleAllocation reverse) (nonlinearExampleProduction reverse) := by
  have hp := nonlinearExamplePrice_positive reverse
  have hw := nonlinearExample_representative_wealth_positive reverse
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [nonlinearExample_representative_demand]
    have ha := productionUtilityWeight_bounds h
    exact (twoOutputDemand_feasible ha.1 ha.2 hp (hw h)).1
  · intro h
    rw [nonlinearExample_representative_demand, twoOutputDemand_budget hp]
  · intro h y hy hb
    have ha := productionUtilityWeight_bounds h
    change twoOutputUtility (productionUtilityWeight h) y ≤
      twoOutputUtility (productionUtilityWeight h) (nonlinearExampleAllocation reverse h)
    rw [nonlinearExample_representative_demand]
    exact twoOutputDemand_optimal ha.1 ha.2 hp (hw h) hy hb
  · exact nonlinearExampleProduction_feasible reverse
  · exact fun f _ hy => nonlinearExampleProduction_optimal reverse f hy
  · intro i
    have hh := nonlinearExample_representative_clearing reverse i
    change (∑ h, nonlinearExampleAllocation reverse h i) ≤
      (∑ h, linearExampleEndowment 0 h i) + ∑ f, nonlinearExampleProduction reverse f i
    simpa [Fin.sum_univ_two, linearExampleEndowment, two_mul, add_assoc] using hh.le

/-- Every equilibrium has the displayed production plans and the derived positive price ray. -/
theorem nonlinearExample_price_production_unique {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    p = p 2 • nonlinearExamplePrice reverse ∧ z = nonlinearExampleProduction reverse := by
  obtain ⟨r, s, hr, hs, hp0, hp1, hz0, hz1⟩ := nonlinearExample_production hw
  obtain ⟨rfl, rfl⟩ := nonlinearExample_roots_unique hw hr hs hp0 hp1 hz0 hz1
  constructor
  · funext i
    fin_cases i
    · exact hp0
    · exact hp1
    · simp [nonlinearExamplePrice]
  · funext f
    fin_cases f
    · exact hz0
    · exact hz1

/-- Equilibrium consumption is unique even before prices have been normalized. -/
theorem nonlinearExample_allocation_unique {reverse : Bool} {p x z}
    (hw : WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z) :
    x = nonlinearExampleAllocation reverse := by
  have hp2 := nonlinearExample_prices hw 2
  obtain ⟨hp, hz⟩ := nonlinearExample_price_production_unique hw
  have hn := proposition_14_4a hw (inv_pos.mpr hp2)
  have hnprice : (p 2)⁻¹ • p = nonlinearExamplePrice reverse := by
    calc
      (p 2)⁻¹ • p = (p 2)⁻¹ • (p 2 • nonlinearExamplePrice reverse) := congrArg _ hp
      _ = nonlinearExamplePrice reverse := by rw [smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
  rw [hnprice, hz] at hn
  funext h
  rw [nonlinearExample_consumer_demand hn, nonlinearExample_representative_demand]

/-- All equilibria of the nonlinear economy, including every positive price rescaling. -/
theorem nonlinearExample_equilibrium_iff (reverse : Bool) (p : Fin 3 → ℝ)
    (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = t • nonlinearExamplePrice reverse ∧
        x = nonlinearExampleAllocation reverse ∧ z = nonlinearExampleProduction reverse := by
  constructor
  · intro hw
    have hh := nonlinearExample_price_production_unique hw
    exact ⟨p 2, nonlinearExample_prices hw 2, hh.1,
      nonlinearExample_allocation_unique hw, hh.2⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    exact proposition_14_4a (nonlinearExample_representative_equilibrium reverse) ht

/-- **Problem 14.5:** exact global equilibria for the original and the reversed ownership.
The definitions display all quantities; their input powers are respectively
`95/27,175/27` and `85/24,155/24`, with actual cube and square roots. -/
theorem problem_14_5 (reverse : Bool) (p : Fin 3 → ℝ) (x z : Fin 2 → Fin 3 → ℝ) :
    WalrasianEquilibrium (nonlinearExampleEconomy reverse) p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = t • nonlinearExamplePrice reverse ∧
        x = nonlinearExampleAllocation reverse ∧ z = nonlinearExampleProduction reverse :=
  nonlinearExample_equilibrium_iff reverse p x z

/-- Reversing ownership changes equilibrium production in the nonlinear exercise. -/
theorem nonlinearExample_ownership_changes_production :
    nonlinearExampleProduction true ≠ nonlinearExampleProduction false := by
  intro he
  have hh := congrFun (congrFun he 0) 2
  change -nonlinearFirstRoot true ^ 3 = -nonlinearFirstRoot false ^ 3 at hh
  rw [(nonlinear_roots true).2.2.1, (nonlinear_roots false).2.2.1] at hh
  norm_num [nonlinearFirstInput] at hh

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The general Edgeworth-box coordinates and joint budget line

Kreps I, §14.3, Figures 14.1--14.2, pp. 335--338. The box represents precisely
nonnegative divisions without waste. Reflection in the aggregate endowment gives
Bob's coordinates. The two endowment budget lines coincide under this reflection;
opposite excess demands follow from budget exhaustion at positive prices.
-/

namespace Kreps.GeneralEquilibrium

/-- A general two-person, two-good pure-exchange economy on the full orthant. -/
def edgeworthEconomy (e : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h)
    (u : Fin 2 → (Fin 2 → ℝ) → ℝ) : Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := u
  endowment := e
  endowment_mem := he
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The aggregate endowment, locating Bob's origin in Alice's coordinates. -/
def edgeworthTotal (e : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ := e 0 + e 1

/-- Reflection gives the second consumer everything not assigned to the first. -/
def edgeworthAllocation (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![q, edgeworthTotal e - q]

/-- Reflection through the aggregate endowment is its own inverse. -/
theorem edgeworth_reflection_involutive (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    edgeworthTotal e - (edgeworthTotal e - q) = q := by abel

/-- Both initial endowments have the same location in the superimposed coordinate systems. -/
theorem edgeworth_endowment_location (e : Fin 2 → Fin 2 → ℝ) :
    edgeworthTotal e - e 1 = e 0 ∧ edgeworthAllocation e (e 0) = e := by
  constructor
  · simp [edgeworthTotal]
  · funext h
    fin_cases h <;> simp [edgeworthAllocation, edgeworthTotal]

/-- The reflected allocation is nonnegative exactly when its first bundle lies in the box. -/
theorem edgeworth_nonnegative_iff (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    (∀ h, 0 ≤ edgeworthAllocation e q h) ↔ q ∈ Set.Icc 0 (edgeworthTotal e) := by
  constructor
  · intro hh
    exact ⟨hh 0, sub_nonneg.mp (hh 1)⟩
  · rintro ⟨h0, h1⟩ h
    fin_cases h
    · exact h0
    · exact sub_nonneg.mpr h1

/-- Reflection allocates every unit of every good without waste. -/
theorem edgeworth_allocation_no_waste (e : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ) :
    edgeworthAllocation e q 0 + edgeworthAllocation e q 1 = edgeworthTotal e := by
  change q + (edgeworthTotal e - q) = _
  abel

/-- Every allocation without waste is represented by its first consumer's bundle. -/
theorem edgeworth_no_waste_iff (e : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    x 0 + x 1 = edgeworthTotal e ↔ x = edgeworthAllocation e (x 0) := by
  constructor
  · intro hh
    funext h
    fin_cases h
    · rfl
    · change x 1 = edgeworthTotal e - x 0
      rw [← hh]
      abel
  · intro hh
    calc
      x 0 + x 1 = edgeworthAllocation e (x 0) 0 + edgeworthAllocation e (x 0) 1 :=
        congrArg (fun y : Fin 2 → Fin 2 → ℝ => y 0 + y 1) hh
      _ = _ := edgeworth_allocation_no_waste e (x 0)

/-- General social feasibility permits disposal and therefore is larger than the box diagram. -/
theorem edgeworth_feasible_iff (e : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h)
    (u : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    SociallyFeasible (edgeworthEconomy e he u) x ↔
      (∀ h, 0 ≤ x h) ∧ x 0 + x 1 ≤ edgeworthTotal e := by
  constructor
  · rintro ⟨hm, z, hz, hc⟩
    refine ⟨hm, fun i => ?_⟩
    simpa [edgeworthEconomy, edgeworthTotal, Fin.sum_univ_two] using hc i
  · rintro ⟨hm, hc⟩
    refine ⟨hm, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
    simpa [edgeworthEconomy, edgeworthTotal, Fin.sum_univ_two] using hc i

/-- Every box point is a socially feasible allocation with exact resource exhaustion. -/
theorem edgeworth_box_feasible (e : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h)
    (u : Fin 2 → (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ Set.Icc 0 (edgeworthTotal e)) :
    SociallyFeasible (edgeworthEconomy e he u) (edgeworthAllocation e q) :=
  (edgeworth_feasible_iff e he u _).mpr
    ⟨(edgeworth_nonnegative_iff e q).mpr hq, (edgeworth_allocation_no_waste e q).le⟩

/-- The first and reflected second endowment iso-cost lines coincide exactly. -/
theorem edgeworth_joint_budget_line (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) :
    p ⬝ᵥ q = p ⬝ᵥ e 0 ↔ p ⬝ᵥ (edgeworthTotal e - q) = p ⬝ᵥ e 1 := by
  rw [dotProduct_sub, edgeworthTotal, dotProduct_add]
  constructor <;> intro hh <;> linarith

/-- In the common box coordinates, Bob's affordable half-plane faces the opposite direction. -/
theorem edgeworth_reflected_budget (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) :
    p ⬝ᵥ (edgeworthTotal e - q) ≤ p ⬝ᵥ e 1 ↔ p ⬝ᵥ e 0 ≤ p ⬝ᵥ q := by
  rw [dotProduct_sub, edgeworthTotal, dotProduct_add]
  constructor <;> intro hh <;> linarith

/-- A no-waste division is affordable to both consumers exactly on the common budget line. -/
theorem edgeworth_both_budgets (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ) :
    (∀ h, p ⬝ᵥ edgeworthAllocation e q h ≤ p ⬝ᵥ e h) ↔ p ⬝ᵥ q = p ⬝ᵥ e 0 := by
  constructor
  · intro hh
    exact le_antisymm (hh 0) ((edgeworth_reflected_budget e p q).mp (hh 1))
  · intro hh h
    fin_cases h
    · exact hh.le
    · exact ((edgeworth_joint_budget_line e p q).mp hh).le

/-- The common budget line has slope minus the relative price when the second price is nonzero. -/
theorem edgeworth_budget_slope (e : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ)
    (hp1 : p 1 ≠ 0) :
    p ⬝ᵥ q = p ⬝ᵥ e 0 ↔ q 1 = e 0 1 - (p 0 / p 1) * (q 0 - e 0 0) := by
  simp only [dotProduct, Fin.sum_univ_two]
  constructor
  · intro hh
    field_simp [hp1]
    nlinarith [hh]
  · intro hh
    field_simp [hp1] at hh
    nlinarith [hh]

/-- Budget exhaustion makes excess demand for one good accompany excess supply of the other. -/
theorem edgeworth_opposite_excess (e : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) (hp : ∀ i, 0 < p i)
    (hb : ∀ h, p ⬝ᵥ x h = p ⬝ᵥ e h) :
    edgeworthTotal e 0 < x 0 0 + x 1 0 ↔ x 0 1 + x 1 1 < edgeworthTotal e 1 := by
  have h0 := hb 0
  have h1 := hb 1
  simp only [dotProduct, Fin.sum_univ_two] at h0 h1
  change e 0 0 + e 1 0 < x 0 0 + x 1 0 ↔ x 0 1 + x 1 1 < e 0 1 + e 1 1
  constructor
  · intro hh
    have hm := mul_pos (hp 0) (sub_pos.mpr hh)
    by_contra hn
    have hm' := mul_nonneg (hp 1).le (sub_nonneg.mpr (le_of_not_gt hn))
    nlinarith
  · intro hh
    have hm := mul_pos (hp 1) (sub_pos.mpr hh)
    by_contra hn
    have hm' := mul_nonneg (hp 0).le (sub_nonneg.mpr (le_of_not_gt hn))
    nlinarith

/-- In Figure 14.2(c), horizontal separation of the two reflected demands is excess demand. -/
theorem edgeworth_demand_separation (e : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) :
    edgeworthTotal e 0 < x 0 0 + x 1 0 ↔ x 0 0 > (edgeworthTotal e - x 1) 0 := by
  change _ ↔ edgeworthTotal e 0 - x 1 0 < x 0 0
  constructor <;> intro hh <;> linarith

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficiency, individual rationality and waste in the Edgeworth box

Kreps I, §14.3, pp. 336--338. If each good is strictly desirable to at least one
consumer, efficiency excludes waste. For monotone preferences the two-person core
is precisely the efficient, individually rational set. The diagram of no-waste
divisions still need not depict every Pareto improvement on the initial endowment.
-/

namespace Kreps.GeneralEquilibrium

/-- Giving discarded goods to one household changes the aggregate by exactly that amount. -/
theorem edgeworth_update_sum (x : Fin 2 → Fin 2 → ℝ) (h : Fin 2) (v : Fin 2 → ℝ) :
    Function.update x h (x h + v) 0 + Function.update x h (x h + v) 1 = x 0 + x 1 + v := by
  fin_cases h <;> simp [Function.update] <;> abel

/-- Desirability by either consumer suffices to rule out waste of each commodity at efficiency. -/
theorem edgeworth_efficient_no_waste {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x)
    (hd : ∀ i, ∃ h, StrictlyDesirableGood (Set.Ici 0) (u h) i) :
    x 0 + x 1 = edgeworthTotal e := by
  classical
  have hf := (edgeworth_feasible_iff e he u x).mp hx.1
  funext i
  apply le_antisymm (hf.2 i)
  by_contra hn
  have ht : 0 < edgeworthTotal e i - (x 0 i + x 1 i) := sub_pos.mpr (lt_of_not_ge hn)
  let t := edgeworthTotal e i - (x 0 i + x 1 i)
  obtain ⟨h, hd⟩ := hd i
  obtain ⟨hm, hg⟩ := hd (x h) (hf.1 h) t ht
  let y := Function.update x h (x h + t • Pi.single i 1)
  have hy : SociallyFeasible (edgeworthEconomy e he u) y := by
    apply (edgeworth_feasible_iff e he u y).mpr
    constructor
    · intro j
      by_cases hj : j = h
      · subst j
        simpa [y] using hm
      · simpa [y, hj] using hf.1 j
    · rw [show y 0 + y 1 = x 0 + x 1 + t • Pi.single i 1 from edgeworth_update_sum x h _]
      intro j
      by_cases hj : j = i
      · subst j
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj] using hf.2 j
  have hw : ∀ j, (edgeworthEconomy e he u).utility j (x j) ≤
      (edgeworthEconomy e he u).utility j (y j) := by
    intro j
    by_cases hj : j = h
    · subst j
      simpa [edgeworthEconomy, y] using hg.le
    · simp [edgeworthEconomy, y, hj]
  have hh := hx.2 y hy hw h
  exact not_lt_of_ge hh (by simpa [edgeworthEconomy, y] using hg)

/-- Efficient allocations therefore appear in the box whenever each good is desirable. -/
theorem edgeworth_efficient_in_box {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x)
    (hd : ∀ i, ∃ h, StrictlyDesirableGood (Set.Ici 0) (u h) i) :
    x = edgeworthAllocation e (x 0) ∧ x 0 ∈ Set.Icc 0 (edgeworthTotal e) := by
  have heq := (edgeworth_no_waste_iff e x).mp (edgeworth_efficient_no_waste hx hd)
  refine ⟨heq, (edgeworth_nonnegative_iff e (x 0)).mp ?_⟩
  rw [← heq]
  exact (edgeworth_feasible_iff e he u x).mp hx.1 |>.1

/-- A singleton can retain its endowment, so every core allocation is individually rational. -/
theorem edgeworth_core_individually_rational {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeCore (edgeworthEconomy e he u) x) (h : Fin 2) : u h (e h) ≤ u h (x h) := by
  by_contra hn
  have hg : u h (x h) < u h (e h) := lt_of_not_ge hn
  have hf : ExchangeCoalitionFeasible (edgeworthEconomy e he u) {h} e := by
    constructor
    · intro j hj
      exact he j
    · intro i
      rfl
  have hh := hx.2 {h} (Finset.singleton_nonempty h) e hf (fun j hj => by
    have hj' := Finset.mem_singleton.mp hj
    subst j
    exact hg.le) h (Finset.mem_singleton_self h)
  exact not_lt_of_ge hh hg

/-- With two consumers and monotone preferences, efficiency and individual rationality exhaust
all coalition constraints: the core is the individually rational part of the efficient set. -/
theorem edgeworth_core_iff {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} (hm : ∀ h, MonotoneOn (u h) (Set.Ici 0))
    (x : Fin 2 → Fin 2 → ℝ) :
    ExchangeCore (edgeworthEconomy e he u) x ↔
      ExchangeEfficient (edgeworthEconomy e he u) x ∧ ∀ h, u h (e h) ≤ u h (x h) := by
  constructor
  · intro hx
    exact ⟨exchangeCore_efficient hx, edgeworth_core_individually_rational hx⟩
  · rintro ⟨hx, hir⟩
    refine ⟨hx.1, fun S hS y hy hg h hh => ?_⟩
    have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      exact (show ∀ T : Finset (Fin 2),
        T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = Finset.univ from by decide) S
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (Finset.notMem_empty h hh)
    · have heq : h = 0 := Finset.mem_singleton.mp hh
      subst h
      have hbound : y 0 ≤ e 0 := by
        intro i
        simpa [edgeworthEconomy] using hy.2 i
      exact (hm 0 (hy.1 0 (by simp)) (he 0) hbound).trans (hir 0)
    · have heq : h = 1 := Finset.mem_singleton.mp hh
      subst h
      have hbound : y 1 ≤ e 1 := by
        intro i
        simpa [edgeworthEconomy] using hy.2 i
      exact (hm 1 (hy.1 1 (by simp)) (he 1) hbound).trans (hir 1)
    · apply hx.2 y _ (fun j => hg j (Finset.mem_univ j)) h
      exact ⟨fun j => hy.1 j (Finset.mem_univ j), Empty.elim, (fun f => nomatch f), by
        simpa using hy.2⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Pareto improvements with disposal

Kreps I, §14.3, p. 338. By continuity, a small proportional disposal from any
strict improvement preserves both consumers' gains. An explicit continuous,
strictly increasing utility example shows why the no-waste box alone cannot
depict every Pareto improvement.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A sufficiently small proportional disposal preserves both strict utility gains. -/
theorem edgeworth_small_disposal {e x : Fin 2 → Fin 2 → ℝ}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} (hu : ∀ h, Continuous (u h))
    (hg : ∀ h, u h (e h) < u h (x h)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ h, u h (e h) < u h (t • x h) := by
  have hc (h : Fin 2) : Continuous (fun t : ℝ => u h (t • x h)) :=
    (hu h).comp (by fun_prop)
  have he (h : Fin 2) : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), u h (e h) < u h (t • x h) :=
    (hc h).continuousAt.eventually (lt_mem_nhds (by simpa using hg h))
  have hall : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      (0 < t ∧ u 0 (e 0) < u 0 (t • x 0)) ∧ u 1 (e 1) < u 1 (t • x 1) :=
    ((eventually_gt_nhds zero_lt_one).and (he 0) |>.and (he 1)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, hlt⟩ := (hall.and self_mem_nhdsWithin).exists
  refine ⟨t, ht.1.1, hlt, fun h => ?_⟩
  fin_cases h
  · exact ht.1.2
  · exact ht.2

/-- From a strict no-waste improvement, continuity produces a feasible strict improvement
that discards a positive amount of each initially available good. -/
theorem edgeworth_wasteful_improvement {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hu : ∀ h, Continuous (u h)) (hx : ∀ h, 0 ≤ x h)
    (hclear : x 0 + x 1 = edgeworthTotal e)
    (hT : ∀ i, 0 < edgeworthTotal e i) (hg : ∀ h, u h (e h) < u h (x h)) :
    ∃ y : Fin 2 → Fin 2 → ℝ, SociallyFeasible (edgeworthEconomy e he u) y ∧
      (∀ h, u h (e h) < u h (y h)) ∧ ∀ i, y 0 i + y 1 i < edgeworthTotal e i := by
  obtain ⟨t, ht, ht1, hg⟩ := edgeworth_small_disposal hu hg
  let y : Fin 2 → Fin 2 → ℝ := fun h => t • x h
  have hsum : y 0 + y 1 = t • edgeworthTotal e := by
    change t • x 0 + t • x 1 = _
    rw [← smul_add, hclear]
  have hlt : ∀ i, y 0 i + y 1 i < edgeworthTotal e i := by
    intro i
    have hh := congrFun hsum i
    change y 0 i + y 1 i = t * edgeworthTotal e i at hh
    rw [hh]
    exact mul_lt_of_lt_one_left (hT i) ht1
  refine ⟨y, (edgeworth_feasible_iff e he u y).mpr ⟨?_, fun i => (hlt i).le⟩, hg, hlt⟩
  intro h i
  exact mul_nonneg ht.le (hx h i)

/-- A simple utility strictly increasing in both nonnegative coordinates. -/
def shiftedProductUtility (q : Fin 2 → ℝ) : ℝ := q 0 * q 1 + q 0 + q 1

/-- The explicit waste example uses continuous preferences. -/
theorem shiftedProductUtility_continuous : Continuous shiftedProductUtility := by
  unfold shiftedProductUtility
  fun_prop

/-- Raising any coordinate of a nonnegative bundle strictly improves the example utility. -/
theorem shiftedProductUtility_strictMono : StrictMonoOn shiftedProductUtility (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := Pi.lt_def.mp hxy |>.2
  have hm := mul_le_mul (hxy.le 0) (hxy.le 1) (hx 1) (hy 0)
  unfold shiftedProductUtility
  fin_cases i
  · change x 0 < y 0 at hi
    linarith [hxy.le 1]
  · change x 1 < y 1 at hi
    linarith [hxy.le 0]

/-- The literal final warning has a concrete witness: both consumers gain while both goods
are discarded, even though utility is continuous and strictly increasing. -/
theorem edgeworth_waste_example :
    ∃ (e y : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h),
      SociallyFeasible (edgeworthEconomy e he (fun _ => shiftedProductUtility)) y ∧
      (∀ h, shiftedProductUtility (e h) < shiftedProductUtility (y h)) ∧
      ∀ i, y 0 i + y 1 i < edgeworthTotal e i := by
  let e : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  let y : Fin 2 → Fin 2 → ℝ := fun _ => ![9 / 20, 9 / 20]
  have he : ∀ h, 0 ≤ e h := by intro h i; fin_cases h <;> fin_cases i <;> norm_num [e]
  refine ⟨e, y, he, (edgeworth_feasible_iff e he _ y).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h i
    fin_cases i <;> norm_num [y]
  · intro i
    fin_cases i <;> norm_num [y, e, edgeworthTotal]
  · intro h
    fin_cases h <;> norm_num [shiftedProductUtility, e, y]
  · intro i
    fin_cases i <;> norm_num [y, e, edgeworthTotal]

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Interior tangency in the Edgeworth box

Kreps I, §14.3, pp. 336--338. At an interior efficient allocation, unequal regular
indifference-curve slopes would permit a small trade improving both consumers.
The result explicitly requires interior consumption and nonzero marginal utility
in the coordinate used to express the slope. It asserts no tangency at box edges.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A positive directional derivative gives strict utility improvement for small positive trades. -/
theorem positive_directional_improvement {u : (Fin 2 → ℝ) → ℝ} {x d : Fin 2 → ℝ}
    {g : (Fin 2 → ℝ) →L[ℝ] ℝ} (hu : HasFDerivAt u g x) (hg : 0 < g d) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u x < u (x + t • d) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    convert! (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const d) using 1
    simp
  have hh : HasDerivAt (fun t : ℝ => u (x + t • d)) (g d) 0 := by
    simpa only [Function.comp_def] using hu.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hs := hh.tendsto_slope_zero_right.eventually_const_lt hg
  filter_upwards [hs, self_mem_nhdsWithin] with t ht ht0
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have ht0' : 0 < t := ht0
  by_contra hn
  have hn' : u (x + t • d) - u x ≤ 0 := sub_nonpos.mpr (le_of_not_gt hn)
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht0').le hn') ht

/-- Interior bundles stay nonnegative along every sufficiently small signed trade. -/
theorem interior_trade_feasible {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) (d : Fin 2 → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 ≤ x + t • d := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun t : ℝ => x i + t * d i) := by fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < x i + t * d i :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using hx i))
  exact hh.mono fun _ ht => ht.le

/-- At an interior efficient allocation, no trade has positive marginal gain for both consumers. -/
theorem edgeworth_no_common_improving_direction {e : Fin 2 → Fin 2 → ℝ}
    {he : ∀ h, 0 ≤ e h} {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x) (hi : ∀ h i, 0 < x h i)
    {gA gB : (Fin 2 → ℝ) →L[ℝ] ℝ} (hA : HasFDerivAt (u 0) gA (x 0))
    (hB : HasFDerivAt (u 1) gB (x 1)) (d : Fin 2 → ℝ) : ¬ (0 < gA d ∧ 0 < gB (-d)) := by
  rintro ⟨hgA, hgB⟩
  have ha := positive_directional_improvement hA hgA
  have hb := positive_directional_improvement hB hgB
  have hfa : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ x 0 + t • d :=
    (interior_trade_feasible (hi 0) d).filter_mono nhdsWithin_le_nhds
  have hfb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ x 1 + t • (-d) :=
    (interior_trade_feasible (hi 1) (-d)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hgain, hfeas⟩ := ((ha.and hb).and (hfa.and hfb)).exists
  let y : Fin 2 → Fin 2 → ℝ := ![x 0 + t • d, x 1 + t • (-d)]
  have hy : SociallyFeasible (edgeworthEconomy e he u) y := by
    apply (edgeworth_feasible_iff e he u y).mpr
    constructor
    · intro h
      fin_cases h
      · exact hfeas.1
      · exact hfeas.2
    · have hh : y 0 + y 1 = x 0 + x 1 := by
        change (x 0 + t • d) + (x 1 + t • (-d)) = _
        rw [smul_neg]
        abel
      rw [hh]
      exact (edgeworth_feasible_iff e he u x).mp hx.1 |>.2
  have hg : ∀ h, (edgeworthEconomy e he u).utility h (x h) ≤
      (edgeworthEconomy e he u).utility h (y h) := by
    intro h
    fin_cases h
    · exact hgain.1.le
    · exact hgain.2.le
  exact not_lt_of_ge (hx.2 y hy hg 0) hgain.1

/-- A two-coordinate linear functional is determined by its marginal values. -/
theorem two_coordinate_functional (g : (Fin 2 → ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    g ![a, b] = a * g ![1, 0] + b * g ![0, 1] := by
  have hh : (![a, b] : Fin 2 → ℝ) = a • ![1, 0] + b • ![0, 1] := by
    funext i
    fin_cases i <;> simp
  rw [hh, map_add, map_smul, map_smul]
  rfl

/-- Unequal regular marginal rates yield a direction improving the first consumer and its
opposite improving the second. -/
theorem unequal_slopes_common_direction {gA gB : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hA : 0 < gA ![0, 1]) (hB : 0 < gB ![0, 1])
    (hne : gA ![1, 0] / gA ![0, 1] ≠ gB ![1, 0] / gB ![0, 1]) :
    ∃ d : Fin 2 → ℝ, 0 < gA d ∧ 0 < gB (-d) := by
  let m := (gA ![1, 0] / gA ![0, 1] + gB ![1, 0] / gB ![0, 1]) / 2
  rcases lt_or_gt_of_ne hne with hh | hh
  · have hmA : gA ![1, 0] / gA ![0, 1] < m := by dsimp [m]; linarith
    have hmB : m < gB ![1, 0] / gB ![0, 1] := by dsimp [m]; linarith
    have ha := (div_lt_iff₀ hA).mp hmA
    have hb := (lt_div_iff₀ hB).mp hmB
    refine ⟨![-1, m], ?_, ?_⟩
    · rw [two_coordinate_functional]
      linarith
    · rw [map_neg, two_coordinate_functional]
      linarith
  · have hmA : m < gA ![1, 0] / gA ![0, 1] := by dsimp [m]; linarith
    have hmB : gB ![1, 0] / gB ![0, 1] < m := by dsimp [m]; linarith
    have ha := (lt_div_iff₀ hA).mp hmA
    have hb := (div_lt_iff₀ hB).mp hmB
    refine ⟨![1, -m], ?_, ?_⟩
    · rw [two_coordinate_functional]
      linarith
    · rw [map_neg, two_coordinate_functional]
      linarith

/-- The two regular indifference-curve slopes coincide at interior efficient allocations.
Quasi-concavity is unnecessary for this necessary local condition. -/
theorem edgeworth_interior_tangency {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x) (hi : ∀ h i, 0 < x h i)
    {gA gB : (Fin 2 → ℝ) →L[ℝ] ℝ} (hA : HasFDerivAt (u 0) gA (x 0))
    (hB : HasFDerivAt (u 1) gB (x 1)) (hA1 : 0 < gA ![0, 1]) (hB1 : 0 < gB ![0, 1]) :
    gA ![1, 0] / gA ![0, 1] = gB ![1, 0] / gB ![0, 1] := by
  by_contra hn
  obtain ⟨d, hd⟩ := unequal_slopes_common_direction hA1 hB1 hn
  exact edgeworth_no_common_improving_direction hx hi hA hB d hd

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium and supporting slopes in the Edgeworth box

Kreps I, §14.3, Figure 14.2(d), pp. 337--338. Local insatiability rules out a
cheaper weakly preferred bundle, proving efficiency of equilibrium allocations.
At a regular interior optimum the budget slope equals the indifference slope.
No assertion of sufficiency for arbitrary stationary points is made.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A weakly preferred bundle costs at least endowment wealth under local insatiability. -/
theorem edgeworth_weak_preferred_cost {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) {h : Fin 2}
    (hu : LocallyInsatiableOn (Set.Ici 0) (u h)) {y : Fin 2 → ℝ}
    (hy : 0 ≤ y) (hg : u h (x h) ≤ u h y) : p ⬝ᵥ e h ≤ p ⬝ᵥ y := by
  by_contra hn
  have ho : IsOpen {v : Fin 2 → ℝ | p ⬝ᵥ v < p ⬝ᵥ e h} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho y (lt_of_not_ge hn)
  obtain ⟨v, hv, hd, hbetter⟩ := hu y hy ε hε
  have hcost : p ⬝ᵥ v < p ⬝ᵥ e h := hb hd
  have hvb : p ⬝ᵥ v ≤ wealth (edgeworthEconomy e he u) p z h := by
    simpa [wealth, edgeworthEconomy] using hcost.le
  exact not_lt_of_ge (hw.consumer_optimal h v hv hvb) (hg.trans_lt hbetter)

/-- Figure 14.2(d): equilibrium is efficient with locally insatiable consumers and
nonnegative prices; this conclusion does not require convex preferences. -/
theorem edgeworth_equilibrium_efficient {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (Set.Ici 0) (u h)) :
    ExchangeEfficient (edgeworthEconomy e he u) x := by
  refine ⟨hw.sociallyFeasible, fun y hy hg h => ?_⟩
  have hf := (edgeworth_feasible_iff e he u y).mp hy
  have hc0 := edgeworth_weak_preferred_cost hw (hu 0) (hf.1 0) (hg 0)
  have hc1 := edgeworth_weak_preferred_cost hw (hu 1) (hf.1 1) (hg 1)
  have htotal : p ⬝ᵥ y 0 + p ⬝ᵥ y 1 ≤ p ⬝ᵥ e 0 + p ⬝ᵥ e 1 := by
    rw [← dotProduct_add, ← dotProduct_add]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf.2 i) (hp i)
  apply hw.consumer_optimal h (y h) (hf.1 h)
  simp only [wealth, edgeworthEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases h
  · change p ⬝ᵥ y 0 ≤ p ⬝ᵥ e 0
    linarith
  · change p ⬝ᵥ y 1 ≤ p ⬝ᵥ e 1
    linarith

/-- Each consumer can retain her endowment, so equilibrium lies in the individually rational set. -/
theorem edgeworth_equilibrium_individually_rational {e : Fin 2 → Fin 2 → ℝ}
    {he : ∀ h, 0 ≤ e h} {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) (h : Fin 2) :
    u h (e h) ≤ u h (x h) :=
  hw.consumer_optimal h (e h) (he h) (by simp [wealth, edgeworthEconomy])

/-- Under monotonicity and local insatiability, the equilibrium belongs to the depicted core arc. -/
theorem edgeworth_equilibrium_core {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (Set.Ici 0) (u h))
    (hm : ∀ h, MonotoneOn (u h) (Set.Ici 0)) : ExchangeCore (edgeworthEconomy e he u) x :=
  (edgeworth_core_iff hm x).mpr
    ⟨edgeworth_equilibrium_efficient hw hp hu, edgeworth_equilibrium_individually_rational hw⟩

/-- Exhausting wealth puts the equilibrium box point on the common endowment budget line. -/
theorem edgeworth_equilibrium_joint_line {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z)
    (hu : LocallyInsatiableOn (Set.Ici 0) (u 0)) : p ⬝ᵥ x 0 = p ⬝ᵥ e 0 := by
  simpa [wealth, edgeworthEconomy] using proposition_14_4b hw hu

/-- At an interior consumer optimum, a budget-neutral direction cannot have positive derivative. -/
theorem interior_optimum_direction_nonpositive {u : (Fin 2 → ℝ) → ℝ}
    {p x d : Fin 2 → ℝ} {w : ℝ} {g : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → u y ≤ u x) (hd : p ⬝ᵥ d = 0) : g d ≤ 0 := by
  by_contra hn
  have hg := positive_directional_improvement hu (lt_of_not_ge hn)
  have hf : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ x + t • d :=
    (interior_trade_feasible hx d).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hgain, hfeas⟩ := (hg.and hf).exists
  have hbudget : p ⬝ᵥ (x + t • d) ≤ w := by
    simpa [dotProduct_add, dotProduct_smul, hd] using hb
  exact not_lt_of_ge (ho _ hfeas hbudget) hgain

/-- The derivative vanishes in a budget-neutral direction because both trade signs are feasible. -/
theorem interior_optimum_budget_derivative {u : (Fin 2 → ℝ) → ℝ}
    {p x d : Fin 2 → ℝ} {w : ℝ} {g : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → u y ≤ u x) (hd : p ⬝ᵥ d = 0) : g d = 0 := by
  have hpos := interior_optimum_direction_nonpositive hu hx hb ho hd
  have hneg := interior_optimum_direction_nonpositive hu hx hb ho
    (d := -d) (by simp [hd])
  rw [map_neg] at hneg
  linarith

/-- At a regular interior optimum, the marginal rate of substitution equals the price ratio. -/
theorem interior_optimum_price_slope {u : (Fin 2 → ℝ) → ℝ}
    {p x : Fin 2 → ℝ} {w : ℝ} {g : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt u g x) (hx : ∀ i, 0 < x i) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → u y ≤ u x)
    (hp1 : p 1 ≠ 0) (hg1 : g ![0, 1] ≠ 0) :
    g ![1, 0] / g ![0, 1] = p 0 / p 1 := by
  have hh := interior_optimum_budget_derivative hu hx hb ho
    (d := ![p 1, -p 0]) (by simp [dotProduct, Fin.sum_univ_two]; ring)
  rw [two_coordinate_functional] at hh
  apply (div_eq_div_iff hg1 hp1).mpr
  nlinarith [hh]

/-- Figure 14.2(d)'s price line is tangent to each regular interior consumer indifference curve. -/
theorem edgeworth_equilibrium_price_tangency {e : Fin 2 → Fin 2 → ℝ}
    {he : ∀ h, 0 ≤ e h} {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {p x z}
    (hw : WalrasianEquilibrium (edgeworthEconomy e he u) p x z) {h : Fin 2}
    {g : (Fin 2 → ℝ) →L[ℝ] ℝ} (hu : HasFDerivAt (u h) g (x h))
    (hx : ∀ i, 0 < x h i) (hp1 : p 1 ≠ 0) (hg1 : g ![0, 1] ≠ 0) :
    g ![1, 0] / g ![0, 1] = p 0 / p 1 :=
  interior_optimum_price_slope hu hx (hw.budget h) (hw.consumer_optimal h) hp1 hg1

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`; imports and namespace adapted for Chapter 14.

# Preference and consumption-domain prerequisites

Selected definitions and elementary results copied or adapted from Chapter 2,
commit `7d496c5`: `Basic`, `OrthantRepresentation`, `Monotonicity`,
`ConvexPreference`, and `ConcaveUtility`. Their economic conventions are unchanged.
Only the ingredients used by consumer demand are included in this independent
chapter package. The mathematical source is Kreps I, Chapters 1-2, pp. 1-44.
-/

namespace Kreps.GeneralEquilibrium.Consumer

variable {X : Type*}

/-- Every pair of alternatives can be compared, including an alternative with itself. -/
def Complete (r : X → X → Prop) : Prop := ∀ x y, r x y ∨ r y x

/-- Weak preference is transitive. -/
def TransitivePref (r : X → X → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- The book's standing rationality assumption: complete and transitive preference. -/
def Rational (r : X → X → Prop) : Prop := Complete r ∧ TransitivePref r

/-- Alternatives at least as good as every feasible alternative. -/
def PrefChoice (r : X → X → Prop) (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∀ y ∈ A, r x y}

/-- Preference induced by utility, oriented with the preferred alternative first. -/
def UtilityPref (u : X → ℝ) (x y : X) : Prop := u y ≤ u x

/-- A utility represents exactly the given weak preference. -/
def Represents (u : X → ℝ) (r : X → X → Prop) : Prop :=
  ∀ x y, r x y ↔ u y ≤ u x

/-- Strict preference is weak preference without its reverse. -/
def Strict (r : X → X → Prop) (x y : X) : Prop := r x y ∧ ¬r y x

/-- Indifference is weak preference in both directions. -/
def Indifferent (r : X → X → Prop) (x y : X) : Prop := r x y ∧ r y x

/-- Utility-induced preferences satisfy the chapter's rationality assumption. -/
theorem utilityPref_rational (u : X → ℝ) : Rational (UtilityPref u) :=
  ⟨fun x y => le_total (u y) (u x), fun _ _ _ hxy hyz => hyz.trans hxy⟩

/-- The consumption domain includes every boundary bundle and the origin. -/
abbrev NonnegativeOrthant (k : ℕ) := {x : Fin k → ℝ // 0 ≤ x}

/-- Local insatiability uses the book's closed-ball inequality. -/
def LocallyInsatiable [PseudoMetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ x, ∀ ε > 0, ∃ y, dist y x ≤ ε ∧ Strict r y x

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- A convex combination as a point of its convex consumption domain. -/
def Mix (hS : Convex ℝ S) (x y : S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) : S :=
  ⟨a • x.val + (1 - a) • y.val,
    hS x.property y.property ha.1 (sub_nonneg.mpr ha.2) (by ring)⟩

/-- Internal convexity of a feasible menu agrees with closure under mixtures. -/
def ConvexMenu (hS : Convex ℝ S) (A : Set S) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a, ∀ ha : a ∈ Set.Icc 0 1, Mix hS x y a ha ∈ A

/-- Mixtures are weakly better than the worse endpoint. -/
def ConvexPreference (hS : Convex ℝ S) (r : S → S → Prop) : Prop :=
  ∀ x y, r x y → ∀ a, ∀ ha : a ∈ Set.Icc 0 1, r (Mix hS x y a ha) y

/-- Distinct endpoints give strictly better interior mixtures than the worse endpoint. -/
def StrictlyConvexPreference (hS : Convex ℝ S) (r : S → S → Prop) : Prop :=
  ∀ x y, x ≠ y → r x y → ∀ a, ∀ ha : a ∈ Set.Ioo 0 1,
    Strict r (Mix hS x y a ⟨ha.1.le, ha.2.le⟩) y

/-- Jensen's concavity inequality, on the actual consumption domain. -/
def ConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y a, ∀ ha : a ∈ Set.Icc 0 1,
    a * u x + (1 - a) * u y ≤ u (Mix hS x y a ha)

/-- The mixture's utility is at least the lesser endpoint utility. -/
def QuasiConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y a, ∀ ha : a ∈ Set.Icc 0 1, min (u x) (u y) ≤ u (Mix hS x y a ha)

/-- Distinct endpoints give a strict utility improvement over the worse one. -/
def StrictlyQuasiConcaveUtility (hS : Convex ℝ S) (u : S → ℝ) : Prop :=
  ∀ x y, x ≠ y → u y ≤ u x → ∀ a, ∀ ha : a ∈ Set.Ioo 0 1,
    u y < u (Mix hS x y a ⟨ha.1.le, ha.2.le⟩)

end Kreps.GeneralEquilibrium.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`; imports and namespace adapted for Chapter 14.

# Budget sets at positive prices

Kreps I, Section 3.1 and the budget-set arguments in Proposition 3.1, pp. 50-54.
Income is nonnegative and every commodity price is strictly positive. Feasibility
uses weak inequalities, so zero consumption and spending exactly the available
income are included. Nonemptiness, coordinate bounds, closedness and convexity
are established before optimizing any utility.
-/

namespace Kreps.GeneralEquilibrium.Consumer

open scoped NNReal

/-- The strictly positive finite-dimensional price vectors of Section 3.1. -/
abbrev PositivePrices (k : ℕ) := {p : Fin k → ℝ // ∀ j, 0 < p j}

/-- The zero consumption bundle, feasible at every nonnegative income. -/
def ZeroBundle (k : ℕ) : NonnegativeOrthant k := ⟨0, le_rfl⟩

/-- Expenditure at constant unit prices, the finite scalar product `p · x`. -/
def Expenditure {k : ℕ} (p : PositivePrices k) (x : NonnegativeOrthant k) : ℝ :=
  ∑ j, p.val j * x.val j

/-- The budget-feasible bundles at a strictly positive price vector and nonnegative income. -/
def BudgetSet {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) : Set (NonnegativeOrthant k) :=
  {x | Expenditure p x ≤ (y : ℝ)}

/-- The zero bundle costs nothing. -/
theorem expenditure_zero {k : ℕ} (p : PositivePrices k) :
    Expenditure p (ZeroBundle k) = 0 := by simp [Expenditure, ZeroBundle]

/-- Every feasible consumption expenditure is nonnegative. -/
theorem expenditure_nonneg {k : ℕ} (p : PositivePrices k) (x : NonnegativeOrthant k) :
    0 ≤ Expenditure p x :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (p.property j).le (x.property j))

/-- Every nonnegative-income budget set is nonempty. -/
theorem budgetSet_nonempty {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    (BudgetSet p y).Nonempty := by
  refine ⟨ZeroBundle k, ?_⟩
  change Expenditure p (ZeroBundle k) ≤ (y : ℝ)
  rw [expenditure_zero]
  exact y.property

/-- Spending on one good cannot exceed the total nonnegative expenditure. -/
theorem commodity_expenditure_le {k : ℕ} (p : PositivePrices k)
    (x : NonnegativeOrthant k) (j : Fin k) : p.val j * x.val j ≤ Expenditure p x :=
  Finset.single_le_sum (fun i _ => mul_nonneg (p.property i).le (x.property i))
    (Finset.mem_univ j)

/-- Each budget-feasible coordinate is bounded by income divided by its price. -/
theorem budgetSet_coordinate_bound {k : ℕ} (p : PositivePrices k) (y : ℝ≥0)
    {x : NonnegativeOrthant k} (hx : x ∈ BudgetSet p y) (j : Fin k) :
    x.val j ≤ (y : ℝ) / p.val j := by
  apply (le_div_iff₀ (p.property j)).mpr
  simpa only [mul_comm] using (commodity_expenditure_le p x j).trans hx

/-- At zero income the zero bundle is the only feasible consumption. -/
theorem budgetSet_zero {k : ℕ} (p : PositivePrices k) :
    BudgetSet p 0 = {ZeroBundle k} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    funext j
    apply le_antisymm
    · change x.val j ≤ 0
      simpa only [NNReal.coe_zero, zero_div] using budgetSet_coordinate_bound p 0 hx j
    · exact x.property j
  · rintro rfl
    change Expenditure p (ZeroBundle k) ≤ 0
    exact (expenditure_zero p).le

/-- Expenditure is continuous in the consumption bundle. -/
theorem expenditure_continuous {k : ℕ} (p : PositivePrices k) : Continuous (Expenditure p) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)

/-- Feasibility is a closed condition inside the nonnegative orthant. -/
theorem budgetSet_isClosed {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    IsClosed (BudgetSet p y) := isClosed_le (expenditure_continuous p) continuous_const

/-- Positive prices put the closed budget set inside a compact coordinate box. -/
theorem budgetSet_isCompact {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    IsCompact (BudgetSet p y) := by
  let b : Fin k → ℝ := fun j => (y : ℝ) / p.val j
  have hbox : IsCompact ((Subtype.val : NonnegativeOrthant k → Fin k → ℝ) ⁻¹'
      Set.Icc 0 b) :=
    (isClosed_Ici (a := (0 : Fin k → ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      isCompact_Icc
  apply hbox.of_isClosed_subset (budgetSet_isClosed p y)
  intro x hx
  exact ⟨x.property, fun j => budgetSet_coordinate_bound p y hx j⟩

/-- Expenditure of a mixture is the corresponding mixture of expenditures. -/
theorem expenditure_mix {k : ℕ} (p : PositivePrices k) (x z : NonnegativeOrthant k)
    (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    Expenditure p (Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) x z a ha) =
      a * Expenditure p x + (1 - a) * Expenditure p z := by
  change (∑ j, p.val j * (a * x.val j + (1 - a) * z.val j)) = _
  calc
    _ = ∑ j, (a * (p.val j * x.val j) + (1 - a) * (p.val j * z.val j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl

/-- Budget sets are convex, without any assumption on the consumer's utility. -/
theorem budgetSet_convex {k : ℕ} (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (BudgetSet p y) := by
  intro x hx z hz a ha
  have he := expenditure_mix p x z a ha
  change Expenditure p (Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) x z a ha) ≤ (y : ℝ)
  rw [he]
  have hx' := mul_le_mul_of_nonneg_left hx ha.1
  have hz' := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha.2)
  linarith

/-- Multiply every commodity price by the same strictly positive factor. -/
def ScalePrices {k : ℕ} (a : ℝ) (ha : 0 < a) (p : PositivePrices k) : PositivePrices k :=
  ⟨fun j => a * p.val j, fun j => mul_pos ha (p.property j)⟩

/-- Scaling all unit prices scales expenditure by the same factor. -/
theorem expenditure_scalePrices {k : ℕ} (a : ℝ) (ha : 0 < a)
    (p : PositivePrices k) (x : NonnegativeOrthant k) :
    Expenditure (ScalePrices a ha p) x = a * Expenditure p x := by
  simp only [Expenditure, ScalePrices, mul_assoc, Finset.mul_sum]

/-- Simultaneous positive scaling of prices and income leaves the entire budget set unchanged. -/
theorem budgetSet_scale {k : ℕ} (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    BudgetSet (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = BudgetSet p y := by
  ext x
  change Expenditure (ScalePrices a ha p) x ≤ a * (y : ℝ) ↔ _
  rw [expenditure_scalePrices, mul_le_mul_iff_right₀ ha]
  rfl

end Kreps.GeneralEquilibrium.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`; imports and namespace adapted for Chapter 14.

# The consumer's problem and its basic properties

Kreps I, Proposition 3.1 and Definition 3.2, pp. 52-54. Demand is the full set
of utility-maximizing budget-feasible bundles. Continuous utility guarantees
existence; quasi-concavity gives a convex solution set and strict quasi-concavity
gives uniqueness. Local insatiability implies exhaustion of the budget.
All results permit zero income; none assumes a maximizer as an existence premise.
-/

namespace Kreps.GeneralEquilibrium.Consumer

open scoped NNReal

/-- **Definition 3.2:** Marshallian demand is the full solution set of the consumer's problem. -/
def MarshallianDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : Set (NonnegativeOrthant k) :=
  PrefChoice (UtilityPref u) (BudgetSet p y)

/-- Demand membership consists precisely of budget feasibility and utility optimality. -/
theorem mem_marshallianDemand_iff {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) (x : NonnegativeOrthant k) :
    x ∈ MarshallianDemand u p y ↔
      x ∈ BudgetSet p y ∧ ∀ z ∈ BudgetSet p y, u z ≤ u x := Iff.rfl

/-- The alternative Mathlib formulation identifies demand with feasible global maximizers. -/
theorem mem_marshallianDemand_iff_isMaxOn {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) (x : NonnegativeOrthant k) :
    x ∈ MarshallianDemand u p y ↔ x ∈ BudgetSet p y ∧ IsMaxOn u (BudgetSet p y) x := Iff.rfl

/-- **Proposition 3.1(a):** positive joint scaling of prices and income preserves all solutions. -/
theorem proposition_3_1a {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    MarshallianDemand u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = MarshallianDemand u p y := by
  simp only [MarshallianDemand, budgetSet_scale]

/-- **Proposition 3.1(b):** a continuous utility attains its maximum on every budget set. -/
theorem proposition_3_1b {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u)
    (p : PositivePrices k) (y : ℝ≥0) : (MarshallianDemand u p y).Nonempty := by
  obtain ⟨x, hx, hm⟩ := (budgetSet_isCompact p y).exists_isMaxOn
    (budgetSet_nonempty p y) hu.continuousOn
  exact ⟨x, hx, hm⟩

/-- At zero income, every utility has the unique feasible bundle as its unique demand. -/
theorem marshallianDemand_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : MarshallianDemand u p 0 = {ZeroBundle k} := by
  ext x
  simp only [MarshallianDemand, PrefChoice, UtilityPref, budgetSet_zero, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩

/-- **Proposition 3.1(c):** quasi-concavity makes the entire demand set convex. -/
theorem proposition_3_1c_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) :
    ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (MarshallianDemand u p y) := by
  intro x hx z hz a ha
  refine ⟨budgetSet_convex p y x hx.1 z hz.1 a ha, fun w hw => ?_⟩
  exact (le_min (hx.2 w hw) (hz.2 w hw)).trans (hu x z a ha)

/-- Strict quasi-concavity permits at most one budget-feasible maximizer. -/
theorem marshallianDemand_subsingleton {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) : (MarshallianDemand u p y).Subsingleton := by
  intro x hx z hz
  by_contra hne
  have hbetter := hu x z hne (hx.2 z hz.1) (1 / 2) (by constructor <;> norm_num)
  have hfeasible := budgetSet_convex p y x hx.1 z hz.1 (1 / 2)
    (by constructor <;> norm_num)
  exact not_lt_of_ge (hz.2 _ hfeasible) hbetter

/-- **Proposition 3.1(c):** continuous strictly quasi-concave utility has exactly one solution. -/
theorem proposition_3_1c_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : Continuous u)
    (hu : StrictlyQuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (y : ℝ≥0) : ∃! x, x ∈ MarshallianDemand u p y := by
  obtain ⟨x, hx⟩ := proposition_3_1b hc p y
  exact ⟨x, hx, fun z hz => marshallianDemand_subsingleton hu p y hz hx⟩

/-- Local insatiability excludes a preference-best point with strictly slack expenditure. -/
theorem preferenceChoice_exhausts_budget {k : ℕ}
    {r : NonnegativeOrthant k → NonnegativeOrthant k → Prop} (hr : LocallyInsatiable r)
    (p : PositivePrices k) (y : ℝ≥0) {x : NonnegativeOrthant k}
    (hx : x ∈ PrefChoice r (BudgetSet p y)) : Expenditure p x = (y : ℝ) := by
  apply le_antisymm hx.1
  by_contra hnot
  have hslack : Expenditure p x < (y : ℝ) := lt_of_not_ge hnot
  have hopen : IsOpen {z : NonnegativeOrthant k | Expenditure p z < (y : ℝ)} :=
    isOpen_lt (expenditure_continuous p) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hslack
  obtain ⟨z, hzx, hbetter⟩ := hr x (ε / 2) (by positivity)
  have hzlt : Expenditure p z < (y : ℝ) :=
    hball (show z ∈ Metric.ball x ε from by change dist z x < ε; linarith)
  have hz : z ∈ BudgetSet p y := hzlt.le
  exact hbetter.2 (hx.2 z hz)

/-- **Proposition 3.1(d):** locally insatiable consumers spend their entire income at a solution. -/
theorem proposition_3_1d {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k) (y : ℝ≥0)
    {x : NonnegativeOrthant k} (hx : x ∈ MarshallianDemand u p y) :
    Expenditure p x = (y : ℝ) := preferenceChoice_exhausts_budget hu p y hx

end Kreps.GeneralEquilibrium.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`; imports and namespace adapted for Chapter 14.

# Correspondences and parametric maxima

Kreps I, Appendix 4, pp. 471-477. The book's upper semicontinuity is the
sequential closed-graph condition. It must not be confused with open-set upper
hemicontinuity in the absence of a local compact bound. These general lemmas
provide the existence and limit steps used in the maximum theorem.
-/

namespace Kreps.GeneralEquilibrium.Consumer

open Filter Set
open scoped Topology

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- Definition A4.2a: membership is preserved under simultaneous sequential limits. -/
def SequentialUpper (A : P → Set X) : Prop :=
  ∀ (p : ℕ → P) (x : ℕ → X) (p₀ : P) (x₀ : X),
    Tendsto p atTop (𝓝 p₀) → Tendsto x atTop (𝓝 x₀) →
    (∀ n, x n ∈ A (p n)) → x₀ ∈ A p₀

/-- Definition A4.2b: every feasible limit point has a feasible companion sequence. -/
def SequentialLower (A : P → Set X) : Prop :=
  ∀ (p : ℕ → P) (p₀ : P), Tendsto p atTop (𝓝 p₀) →
    ∀ x₀ ∈ A p₀, ∃ x : ℕ → X, (∀ᶠ n in atTop, x n ∈ A (p n)) ∧
      Tendsto x atTop (𝓝 x₀)

/-- The maximizing correspondence for an objective depending on the parameter. -/
def ParametricMaxima (A : P → Set X) (F : P → X → ℝ) (p : P) : Set X :=
  {x | x ∈ A p ∧ ∀ y ∈ A p, F p y ≤ F p x}

omit [TopologicalSpace P] in
/-- Compact, nonempty feasible sets give nonempty maximizing sets. -/
theorem parametricMaxima_nonempty {A : P → Set X} {F : P → X → ℝ} {p : P}
    (hA : IsCompact (A p)) (hne : (A p).Nonempty) (hF : Continuous (F p)) :
    (ParametricMaxima A F p).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hA.exists_isMaxOn hne hF.continuousOn
  exact ⟨x, hx, hm⟩

/-- The closed-graph step of Berge's theorem, using the book's sequential conventions. -/
theorem parametricMaxima_sequentialUpper {A : P → Set X} {F : P → X → ℝ}
    (hA : SequentialUpper A) (hL : SequentialLower A)
    (hF : Continuous (fun q : P × X => F q.1 q.2)) :
    SequentialUpper (ParametricMaxima A F) := by
  intro p x p₀ x₀ hp hx hm
  refine ⟨hA p x p₀ x₀ hp hx (fun n => (hm n).1), ?_⟩
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hL p p₀ hp y hy
  exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hzy))
    (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
    (hz.mono fun n hn => (hm n).2 (z n) hn)

/-- A compact local bound converts the book's upper condition to Mathlib hemicontinuity. -/
theorem sequentialUpper_upperHemicontinuousAt {A : P → Set X} {p₀ : P}
    [(𝓝 p₀).IsCountablyGenerated] (hA : SequentialUpper A)
    {K : Set X} (hK : IsSeqCompact K) (hb : ∀ᶠ p in 𝓝 p₀, A p ⊆ K) :
    UpperHemicontinuousAt A p₀ := by
  apply UpperHemicontinuousAt.of_sequences hK hb
  intro p hp x hx x₀ hlim
  exact hA p x p₀ x₀ hp hlim hx

/-- Continuous feasible selections through each point imply the book's lower condition. -/
theorem sequentialLower_of_continuous_selections {A : P → Set X}
    (h : ∀ p x, x ∈ A p → ∃ s : P → X,
      Continuous s ∧ s p = x ∧ ∀ q, s q ∈ A q) : SequentialLower A := by
  intro p p₀ hp x₀ hx₀
  obtain ⟨s, hs, hsp, hmem⟩ := h p₀ x₀ hx₀
  refine ⟨s ∘ p, Eventually.of_forall (fun n => hmem (p n)), ?_⟩
  simpa only [hsp] using hs.continuousAt.tendsto.comp hp

/-- A local compact container for all nearby feasible sets (Appendix 4). -/
def LocalCompactBound (A : P → Set X) : Prop :=
  ∀ p, ∃ K : Set X, IsCompact K ∧ ∀ᶠ q in 𝓝 p, A q ⊆ K

/-- The supremum value of a parameterized optimization problem. -/
noncomputable def ParametricValue (A : P → Set X) (F : P → X → ℝ) (p : P) : ℝ :=
  sSup (F p '' A p)

omit [TopologicalSpace P] [TopologicalSpace X] in
/-- An attained maximum evaluates the supremum without any choice of maximizer. -/
theorem parametricValue_eq_of_maximum {A : P → Set X} {F : P → X → ℝ} {p : P} {x : X}
    (hx : x ∈ ParametricMaxima A F p) : ParametricValue A F p = F p x := by
  apply csSup_eq_of_is_forall_le_of_forall_le_imp_ge
  · exact ⟨F p x, x, hx.1, rfl⟩
  · rintro v ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · intro b hb
    exact hb _ ⟨x, hx.1, rfl⟩

/-- The maximum-value continuity step, with existence separated from the limit argument. -/
theorem parametricValue_continuous [SequentialSpace P] [FirstCountableTopology X]
    {A : P → Set X} {F : P → X → ℝ}
    (hupper : SequentialUpper (ParametricMaxima A F))
    (hne : ∀ p, (ParametricMaxima A F p).Nonempty)
    (hbound : LocalCompactBound (ParametricMaxima A F))
    (hF : Continuous (fun q : P × X => F q.1 q.2)) :
    Continuous (ParametricValue A F) := by
  classical
  choose s hs using hne
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hpn := hp.comp hns
  obtain ⟨K, hK, hb⟩ := hbound p₀
  have hev : ∀ᶠ n in atTop, s (p (ns n)) ∈ K := by
    filter_upwards [hpn hb] with n hn
    exact hn (hs _)
  obtain ⟨x, _, ms, hms, hlim⟩ := hK.tendsto_subseq' hev.frequently
  have hpm := hpn.comp hms.tendsto_atTop
  have hx : x ∈ ParametricMaxima A F p₀ :=
    hupper (fun n => p (ns (ms n))) (fun n => s (p (ns (ms n))))
      p₀ x hpm hlim (fun n => hs _)
  refine ⟨ms, ?_⟩
  have ht := hF.continuousAt.tendsto.comp (hpm.prodMk_nhds hlim)
  have heq : (fun n => ParametricValue A F (p (ns (ms n)))) =
      (fun n => F (p (ns (ms n))) (s (p (ns (ms n))))) := by
    funext n
    exact parametricValue_eq_of_maximum (hs _)
  change Tendsto (fun n => ParametricValue A F (p (ns (ms n)))) atTop
    (𝓝 (ParametricValue A F p₀))
  rw [heq, parametricValue_eq_of_maximum hx]
  exact ht

/-- Local compact containment passes to every pointwise smaller correspondence. -/
theorem LocalCompactBound.mono {A B : P → Set X} (h : LocalCompactBound B)
    (hab : ∀ p, A p ⊆ B p) : LocalCompactBound A := by
  intro p
  obtain ⟨K, hK, hb⟩ := h p
  exact ⟨K, hK, hb.mono (fun q hq => (hab q).trans hq)⟩

/-- Closed-graph fibers are closed in first-countable spaces. -/
theorem SequentialUpper.isClosed [FirstCountableTopology X] {A : P → Set X}
    (h : SequentialUpper A) (p : P) : IsClosed (A p) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x x₀ hx ht
  exact h (fun _ => p) x p x₀ tendsto_const_nhds ht hx

/-- The book's closed-graph condition and a local compact bound imply compact values. -/
theorem SequentialUpper.isCompact [FirstCountableTopology X] {A : P → Set X}
    (h : SequentialUpper A) (hb : LocalCompactBound A) (p : P) : IsCompact (A p) := by
  obtain ⟨K, hK, hlocal⟩ := hb p
  exact hK.of_isClosed_subset (h.isClosed p) hlocal.self_of_nhds

/-- Corollary A4.8's singleton step, without needing a utility function. -/
theorem continuous_of_singleton_correspondence [FirstCountableTopology P]
    [FirstCountableTopology X] {s : P → X}
    (hu : SequentialUpper (fun p => {s p}))
    (hb : LocalCompactBound (fun p => {s p})) : Continuous s := by
  apply upperHemicontinuous_singleton_iff.mp
  intro p
  obtain ⟨K, hK, hk⟩ := hb p
  exact sequentialUpper_upperHemicontinuousAt hu hK.isSeqCompact hk

/-- Equality of objective suprema expressed by equality of all real upper bounds.
This avoids assigning a real value to the supremum of an unbounded set. -/
def SameObjectiveUpperBounds (A B : P → Set X) (F : P → X → ℝ) : Prop :=
  ∀ p r, (∀ x ∈ A p, F p x ≤ r) ↔ (∀ x ∈ B p, F p x ≤ r)

/-- Berge's auxiliary-correspondence form: the feasible set itself need not be compact.
The nonempty auxiliary fibers make the convention used in the source proof explicit. -/
theorem maximum_theorem_auxiliary [FirstCountableTopology P] [FirstCountableTopology X]
    {A B : P → Set X} {F : P → X → ℝ}
    (hF : Continuous (fun q : P × X => F q.1 q.2))
    (hl : SequentialLower A) (hu : SequentialUpper B) (hb : LocalCompactBound B)
    (hne : ∀ p, (B p).Nonempty) (hba : ∀ p, B p ⊆ A p)
    (hzb : ∀ p, ParametricMaxima A F p ⊆ B p)
    (hsup : SameObjectiveUpperBounds A B F) :
    (∀ p, (ParametricMaxima A F p).Nonempty) ∧
      SequentialUpper (ParametricMaxima A F) ∧
      LocalCompactBound (ParametricMaxima A F) ∧ Continuous (ParametricValue A F) := by
  have hn (p) : (ParametricMaxima A F p).Nonempty := by
    have hc : Continuous (F p) := hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x, hx, hmax⟩ := parametricMaxima_nonempty (hu.isCompact hb p) (hne p) hc
    exact ⟨x, hba p hx, (hsup p (F p x)).mpr hmax⟩
  have hz : SequentialUpper (ParametricMaxima A F) := by
    intro p x p₀ x₀ hp hx hm
    have hxB : x₀ ∈ B p₀ := hu p x p₀ x₀ hp hx (fun n => hzb _ (hm n))
    refine ⟨hba _ hxB, ?_⟩
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hl p p₀ hp y hy
    exact le_of_tendsto_of_tendsto (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hzy))
      (hF.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
      (hz.mono fun n hn => (hm n).2 (z n) hn)
  have hbound := hb.mono hzb
  exact ⟨hn, hz, hbound, parametricValue_continuous hz hn hbound hF⟩

/-- The compact-feasible-set version used for consumer budgets, including zero income. -/
theorem maximum_theorem [FirstCountableTopology P] [FirstCountableTopology X]
    {A : P → Set X} {F : P → X → ℝ}
    (hF : Continuous (fun q : P × X => F q.1 q.2))
    (hl : SequentialLower A) (hu : SequentialUpper A) (hb : LocalCompactBound A)
    (hne : ∀ p, (A p).Nonempty) :
    (∀ p, (ParametricMaxima A F p).Nonempty) ∧
      SequentialUpper (ParametricMaxima A F) ∧
      LocalCompactBound (ParametricMaxima A F) ∧ Continuous (ParametricValue A F) :=
  maximum_theorem_auxiliary hF hl hu hb hne (fun _ => Subset.rfl)
    (fun _ _ hx => hx.1) (fun _ _ => Iff.rfl)

omit [TopologicalSpace P] [TopologicalSpace X] in
/-- For nonempty objectives with finite upper bounds, the auxiliary theorem's upper-bound
formulation is exactly equality of the printed real suprema. -/
theorem sameObjectiveUpperBounds_iff_value_eq {A B : P → Set X} {F : P → X → ℝ}
    (ha : ∀ p, (A p).Nonempty) (hb : ∀ p, (B p).Nonempty)
    (hba : ∀ p, BddAbove (F p '' A p)) (hbb : ∀ p, BddAbove (F p '' B p)) :
    SameObjectiveUpperBounds A B F ↔ ∀ p, ParametricValue A F p = ParametricValue B F p := by
  have hA (p : P) (r : ℝ) : ParametricValue A F p ≤ r ↔ ∀ x ∈ A p, F p x ≤ r := by
    rw [ParametricValue, csSup_le_iff (hba p) ((ha p).image (F p))]
    simp
  have hB (p : P) (r : ℝ) : ParametricValue B F p ≤ r ↔ ∀ x ∈ B p, F p x ≤ r := by
    rw [ParametricValue, csSup_le_iff (hbb p) ((hb p).image (F p))]
    simp
  constructor
  · intro h p
    apply le_antisymm
    · exact (hA p _).mpr ((h p _).mpr ((hB p _).mp le_rfl))
    · exact (hB p _).mpr ((h p _).mp ((hA p _).mp le_rfl))
  · intro h p r
    rw [← hA, ← hB, h p]

end Kreps.GeneralEquilibrium.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`; imports and namespace adapted for Chapter 14.

# Continuity and local boundedness of the budget correspondence

Kreps I, the proof of Proposition 3.3, pp. 55-56. The graph is closed and nearby
budgets lie in a common compact coordinate box. For lower semicontinuity we use
the printed recovery formula `(y'/y) * (p · x)/(p' · x) * x`, with the zero
bundle handled separately. The formula supplies a continuous feasible selection
through every feasible bundle, including the zero-income case.
-/

namespace Kreps.GeneralEquilibrium.Consumer

open scoped NNReal Topology

/-- The full parameter domain, including zero income but excluding zero prices. -/
abbrev PriceIncome (k : ℕ) := PositivePrices k × ℝ≥0

/-- Scale a nonnegative bundle by a nonnegative scalar. -/
def ScaleBundle {k : ℕ} (a : ℝ≥0) (x : NonnegativeOrthant k) : NonnegativeOrthant k :=
  ⟨fun j => (a : ℝ) * x.val j, fun j => mul_nonneg a.property (x.property j)⟩

/-- Scaling zero consumption leaves it unchanged. -/
theorem scaleBundle_zero {k : ℕ} (a : ℝ≥0) : ScaleBundle a (ZeroBundle k) = ZeroBundle k := by
  apply Subtype.ext
  funext j
  simp [ScaleBundle, ZeroBundle]

/-- Scaling by one leaves the whole bundle unchanged. -/
theorem scaleBundle_one {k : ℕ} (x : NonnegativeOrthant k) : ScaleBundle 1 x = x := by
  apply Subtype.ext
  funext j
  simp [ScaleBundle]

/-- Expenditure scales linearly in consumption. -/
theorem expenditure_scaleBundle {k : ℕ} (p : PositivePrices k) (a : ℝ≥0)
    (x : NonnegativeOrthant k) : Expenditure p (ScaleBundle a x) = a * Expenditure p x := by
  simp only [Expenditure, ScaleBundle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every nonzero nonnegative bundle costs strictly more than zero at strictly positive prices. -/
theorem expenditure_pos {k : ℕ} (p : PositivePrices k) {x : NonnegativeOrthant k}
    (hx : x ≠ ZeroBundle k) : 0 < Expenditure p x := by
  have hn : Expenditure p x ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    funext j
    have h := commodity_expenditure_le p x j
    have hp := p.property j
    have hxj : 0 ≤ x.val j := x.property j
    change x.val j = 0
    rw [he] at h
    nlinarith
  exact lt_of_le_of_ne (expenditure_nonneg p x) hn.symm

/-- For a fixed bundle, expenditure varies continuously with the price vector. -/
theorem expenditure_price_continuous {k : ℕ} (x : NonnegativeOrthant k) :
    Continuous (fun p : PositivePrices k => Expenditure p x) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

/-- Joint continuity in prices and consumption gives closed budget graphs. -/
theorem expenditure_joint_continuous {k : ℕ} :
    Continuous (fun z : PositivePrices k × NonnegativeOrthant k => Expenditure z.1 z.2) := by
  unfold Expenditure
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

/-- The exact nonnegative multiplier in the book's recovery sequence. -/
noncomputable def BudgetAdjustmentFactor {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (η : PriceIncome k) : ℝ≥0 :=
  ⟨(η.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure η.1 x),
    mul_nonneg (div_nonneg η.2.property θ.2.property)
      (div_nonneg (expenditure_nonneg θ.1 x) (expenditure_nonneg η.1 x))⟩

/-- Adjust the reference bundle to the new prices and income by the printed scaling formula. -/
noncomputable def BudgetAdjustment {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (η : PriceIncome k) : NonnegativeOrthant k :=
  ScaleBundle (BudgetAdjustmentFactor θ x η) x

/-- The recovery multiplier equals one at its positive-income, nonzero reference point. -/
theorem budgetAdjustment_self {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hy : 0 < (θ.2 : ℝ)) (hx : x ≠ ZeroBundle k) : BudgetAdjustment θ x θ = x := by
  have hf : BudgetAdjustmentFactor θ x θ = 1 := by
    apply NNReal.coe_injective
    change (θ.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure θ.1 x) = 1
    rw [div_self hy.ne', div_self (expenditure_pos θ.1 hx).ne', one_mul]
  rw [BudgetAdjustment, hf, scaleBundle_one]

/-- Every adjusted bundle remains feasible at its new prices and income. -/
theorem budgetAdjustment_feasible {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hy : 0 < (θ.2 : ℝ)) (hx : x ∈ BudgetSet θ.1 θ.2) (η : PriceIncome k) :
    BudgetAdjustment θ x η ∈ BudgetSet η.1 η.2 := by
  by_cases hx0 : x = ZeroBundle k
  · subst x
    change Expenditure η.1 (ScaleBundle _ (ZeroBundle k)) ≤ (η.2 : ℝ)
    rw [scaleBundle_zero, expenditure_zero]
    exact η.2.property
  change Expenditure η.1 (ScaleBundle _ x) ≤ (η.2 : ℝ)
  rw [expenditure_scaleBundle]
  change ((η.2 : ℝ) / θ.2 * (Expenditure θ.1 x / Expenditure η.1 x)) *
    Expenditure η.1 x ≤ (η.2 : ℝ)
  rw [mul_assoc, div_mul_cancel₀ _ (expenditure_pos η.1 hx0).ne']
  calc
    _ ≤ ((η.2 : ℝ) / θ.2) * θ.2 :=
      mul_le_mul_of_nonneg_left hx (div_nonneg η.2.property θ.2.property)
    _ = _ := div_mul_cancel₀ _ hy.ne'

/-- The recovery bundle is continuous in the new parameters when the reference is nonzero. -/
theorem budgetAdjustment_continuous {k : ℕ} (θ : PriceIncome k) {x : NonnegativeOrthant k}
    (hx : x ≠ ZeroBundle k) : Continuous (BudgetAdjustment θ x) := by
  have hf : Continuous (fun η : PriceIncome k => (BudgetAdjustmentFactor θ x η : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).div_const (θ.2 : ℝ)).mul
      (continuous_const.div ((expenditure_price_continuous x).comp continuous_fst)
        (fun η => (expenditure_pos η.1 hx).ne'))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact hf.mul continuous_const

/-- Every feasible reference bundle admits a global continuous feasible recovery selection. -/
theorem budgetSet_continuous_selection {k : ℕ} (θ : PriceIncome k)
    (x : NonnegativeOrthant k) (hx : x ∈ BudgetSet θ.1 θ.2) :
    ∃ s : PriceIncome k → NonnegativeOrthant k, Continuous s ∧ s θ = x ∧
      ∀ η, s η ∈ BudgetSet η.1 η.2 := by
  by_cases hx0 : x = ZeroBundle k
  · subst x
    exact ⟨fun _ => ZeroBundle k, continuous_const, rfl,
      fun η => by change Expenditure η.1 (ZeroBundle k) ≤ (η.2 : ℝ)
                  rw [expenditure_zero]; exact η.2.property⟩
  have hy : 0 < (θ.2 : ℝ) := (expenditure_pos θ.1 hx0).trans_le hx
  exact ⟨BudgetAdjustment θ x, budgetAdjustment_continuous θ hx0,
    budgetAdjustment_self θ hy hx0, budgetAdjustment_feasible θ hy hx⟩

/-- The budget correspondence is lower semicontinuous, including at zero income. -/
theorem budgetSet_sequentialLower {k : ℕ} :
    SequentialLower (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) :=
  sequentialLower_of_continuous_selections budgetSet_continuous_selection

/-- Limits of feasible bundles are feasible at the limiting prices and income. -/
theorem budgetSet_sequentialUpper {k : ℕ} :
    SequentialUpper (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) := by
  intro θ x θ₀ x₀ hθ hx hm
  have he := expenditure_joint_continuous.continuousAt.tendsto.comp
    ((continuous_fst.continuousAt.tendsto.comp hθ).prodMk_nhds hx)
  have hy := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hθ
  exact le_of_tendsto_of_tendsto he hy (Filter.Eventually.of_forall hm)

/-- All nearby budgets fit in one compact coordinate box. -/
theorem budgetSet_localCompactBound {k : ℕ} :
    LocalCompactBound (fun θ : PriceIncome k => BudgetSet θ.1 θ.2) := by
  intro θ
  let b : Fin k → ℝ := fun j => ((θ.2 : ℝ) + 1) / (θ.1.val j / 2)
  let K := (Subtype.val : NonnegativeOrthant k → Fin k → ℝ) ⁻¹' Set.Icc 0 b
  have hK : IsCompact K :=
    (isClosed_Ici (a := (0 : Fin k → ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      isCompact_Icc
  refine ⟨K, hK, ?_⟩
  have hyc : Continuous (fun η : PriceIncome k => (η.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hy : ∀ᶠ η : PriceIncome k in 𝓝 θ, (η.2 : ℝ) < (θ.2 : ℝ) + 1 :=
    (hyc.continuousAt (x := θ)).eventually
      (isOpen_Iio.mem_nhds (show (θ.2 : ℝ) < (θ.2 : ℝ) + 1 by linarith))
  have hp : ∀ᶠ η : PriceIncome k in 𝓝 θ, ∀ j, θ.1.val j / 2 < η.1.val j := by
    apply Filter.eventually_all.mpr
    intro j
    have hjc : Continuous (fun η : PriceIncome k => η.1.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    have hj : θ.1.val j / 2 < θ.1.val j := by have h := θ.1.property j; linarith
    exact hjc.continuousAt.eventually (isOpen_Ioi.mem_nhds hj)
  filter_upwards [hy, hp] with η hy hp
  intro x hx
  refine ⟨x.property, fun j => ?_⟩
  apply (le_div_iff₀ (by have h := θ.1.property j; positivity)).mpr
  have h₁ := commodity_expenditure_le η.1 x j
  have h₂ := mul_le_mul_of_nonneg_right (hp j).le (x.property j)
  change Expenditure η.1 x ≤ (η.2 : ℝ) at hx
  change x.val j * (θ.1.val j / 2) ≤ (θ.2 : ℝ) + 1
  nlinarith

end Kreps.GeneralEquilibrium.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
Local copy from `Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`; imports and namespace adapted for Chapter 14.

# Marshallian demand and indirect utility

Kreps I, Definition 3.2 and Proposition 3.3, pp. 54-56. The budget correspondence
satisfies all hypotheses of the maximum theorem, so demand is nonempty, locally
bounded and upper semicontinuous, and indirect utility is continuous. The domain
includes zero income. On every subset where demand is singleton-valued its
selection is relatively continuous, which includes the book's open subsets.
-/

namespace Kreps.GeneralEquilibrium.Consumer

open scoped NNReal Topology

/-- **Definition 3.2:** the value of the consumer's problem, attained for continuous utility. -/
noncomputable def IndirectUtility {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (y : ℝ≥0) : ℝ := sSup (u '' BudgetSet p y)

/-- Every demanded bundle gives exactly the indirect utility value. -/
theorem indirectUtility_eq_of_mem {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    {p : PositivePrices k} {y : ℝ≥0} {x : NonnegativeOrthant k}
    (hx : x ∈ MarshallianDemand u p y) : IndirectUtility u p y = u x :=
  parametricValue_eq_of_maximum (A := fun θ : PriceIncome k => BudgetSet θ.1 θ.2)
    (F := fun _ z => u z) (p := (p, y)) hx

/-- At zero income, indirect utility equals the utility of consuming nothing. -/
theorem indirectUtility_zero {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) : IndirectUtility u p 0 = u (ZeroBundle k) := by
  apply indirectUtility_eq_of_mem
  rw [marshallianDemand_zero]
  exact Set.mem_singleton _

/-- **Proposition 3.3(a):** demand and indirect utility are homogeneous of degree zero. -/
theorem proposition_3_3a {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (a : ℝ) (ha : 0 < a) (p : PositivePrices k) (y : ℝ≥0) :
    MarshallianDemand u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = MarshallianDemand u p y ∧
      IndirectUtility u (ScalePrices a ha p) (⟨a, ha.le⟩ * y) = IndirectUtility u p y := by
  refine ⟨proposition_3_1a u a ha p y, ?_⟩
  simp only [IndirectUtility, budgetSet_scale]

/-- Berge's theorem applies with every budget-continuity and compactness hypothesis discharged. -/
theorem consumer_maximum_theorem {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    (∀ θ : PriceIncome k, (MarshallianDemand u θ.1 θ.2).Nonempty) ∧
      SequentialUpper (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) ∧
      LocalCompactBound (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) ∧
      Continuous (fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) :=
  maximum_theorem (A := fun θ : PriceIncome k => BudgetSet θ.1 θ.2)
    (F := fun _ x => u x) (hu.comp continuous_snd) budgetSet_sequentialLower
    budgetSet_sequentialUpper budgetSet_localCompactBound (fun θ => budgetSet_nonempty θ.1 θ.2)

/-- **Proposition 3.3(b):** demand is upper semicontinuous in the book's closed-graph convention. -/
theorem proposition_3_3b {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    SequentialUpper (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.1

/-- The same demand correspondence has a common compact bound around each parameter. -/
theorem marshallianDemand_localCompactBound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    LocalCompactBound (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.2.1

/-- Each complete set of demanded bundles is compact. -/
theorem marshallianDemand_isCompact {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (y : ℝ≥0) :
    IsCompact (MarshallianDemand u p y) :=
  (proposition_3_3b hu).isCompact (marshallianDemand_localCompactBound hu) (p, y)

/-- Demand also satisfies Mathlib's open-set definition of upper hemicontinuity. -/
theorem marshallianDemand_upperHemicontinuous {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    UpperHemicontinuous (fun θ : PriceIncome k => MarshallianDemand u θ.1 θ.2) := by
  intro θ
  obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu θ
  exact sequentialUpper_upperHemicontinuousAt (proposition_3_3b hu) hK.isSeqCompact hlocal

/-- **Proposition 3.3(c):** indirect utility is continuous even at zero income. -/
theorem proposition_3_3c {k : ℕ} {u : NonnegativeOrthant k → ℝ} (hu : Continuous u) :
    Continuous (fun θ : PriceIncome k => IndirectUtility u θ.1 θ.2) :=
  (consumer_maximum_theorem hu).2.2.2

/-- **Proposition 3.3(b):** a unique demand selection is continuous on its parameter subset. -/
theorem proposition_3_3b_unique {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (S : Set (PriceIncome k)) (s : S → NonnegativeOrthant k)
    (hs : ∀ θ : S, MarshallianDemand u θ.val.1 θ.val.2 = {s θ}) : Continuous s := by
  apply continuous_of_singleton_correspondence
  · intro θ x θ₀ x₀ hθ hx hm
    have hmem : x₀ ∈ MarshallianDemand u θ₀.val.1 θ₀.val.2 :=
      proposition_3_3b hu (fun n => (θ n).val) x θ₀.val x₀
        (continuous_subtype_val.continuousAt.tendsto.comp hθ) hx
        (fun n => by
          change x n ∈ MarshallianDemand u (θ n).val.1 (θ n).val.2
          rw [hs (θ n)]
          exact hm n)
    rwa [hs θ₀] at hmem
  · intro θ
    obtain ⟨K, hK, hlocal⟩ := marshallianDemand_localCompactBound hu θ.val
    refine ⟨K, hK, ?_⟩
    have hrestricted := (continuous_subtype_val.continuousAt (x := θ)).eventually hlocal
    filter_upwards [hrestricted] with η hη
    rwa [hs η] at hη

end Kreps.GeneralEquilibrium.Consumer

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Recession and finite profits for aggregate excess demand

Kreps I, §14.4, pp. 346--348; Chapter 9, pp. 204--207. Adapted from Chapter 9's
`Recession`, `ProductionProperties` and `ClassicalDemand/DualitySupport`, commit
`7c3d95a251897b82025e82046b896ea5808e1e04`. Only the required recession and dot-product
arguments are included; the large unrelated production library is not copied.
-/

namespace Kreps.GeneralEquilibrium.Production

open Filter Topology

variable {k : ℕ}

/-- The open positive orthant of prices used for the production correspondence. -/
def StrictlyPositive (p : Fin k → ℝ) : Prop := ∀ i, 0 < p i

/-- The dot product is bounded by `L` times the product of the sup norms. -/
theorem duality_abs_dotProduct_le (a b : Fin k → ℝ) : |a ⬝ᵥ b| ≤ k * (‖a‖ * ‖b‖) := by
  unfold dotProduct
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ‖a‖ * ‖b‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := norm_le_pi_norm a i
        have h2 := norm_le_pi_norm b i
        rw [Real.norm_eq_abs] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = k * (‖a‖ * ‖b‖) := by simp

/-- Strictly positive prices value every nonzero nonnegative vector strictly positively. -/
theorem dot_pos_of_nonneg_ne_zero {p d : Fin k → ℝ} (hp : StrictlyPositive p)
    (hd : 0 ≤ d) (hne : d ≠ 0) : 0 < p ⬝ᵥ d := by
  have hex : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => le_antisymm (h i) (hd i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hd j))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) hi⟩

/-- The normalized production plan used in the recession-cone condition. -/
noncomputable def normalizedPlan (z : Fin k → ℝ) : Fin k → ℝ := ‖z‖⁻¹ • z

/-- Kreps's recession-cone condition, expressed using all convergent subsequences. -/
def RecessionProperty (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ (z : ℕ → Fin k → ℝ) (v : Fin k → ℝ), (∀ n, z n ∈ Z) →
    Tendsto (fun n => ‖z n‖) atTop atTop →
    Tendsto (fun n => normalizedPlan (z n)) atTop (𝓝 v) → v ≤ 0

/-- Finiteness of profit at every strictly positive price. -/
def FinitePositiveProfit (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ p : Fin k → ℝ, StrictlyPositive p → BddAbove ((fun z => p ⬝ᵥ z) '' Z)

/-- Positive linear tests characterize the nonpositive orthant. -/
theorem nonpos_of_positive_tests {v : Fin k → ℝ}
    (h : ∀ p : Fin k → ℝ, StrictlyPositive p → p ⬝ᵥ v ≤ 0) : v ≤ 0 := by
  intro i
  by_contra hv
  have hi : 0 < v i := lt_of_not_ge hv
  let t : ℝ := (|((1 : Fin k → ℝ) ⬝ᵥ v)| + 1) / v i
  have ht : 0 < t := div_pos (by positivity) hi
  have hp : StrictlyPositive ((1 : Fin k → ℝ) + t • Pi.single i 1) := by
    intro j
    have hj : 0 ≤ (Pi.single i (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hb := h _ hp
  rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hb
  have htval : t * v i = |((1 : Fin k → ℝ) ⬝ᵥ v)| + 1 := by
    exact div_mul_cancel₀ _ hi.ne'
  rw [htval] at hb
  linarith [neg_abs_le ((1 : Fin k → ℝ) ⬝ᵥ v)]

/-- Finite profits imply the recession condition, without requiring closedness. -/
theorem recession_of_finitePositiveProfit {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) : RecessionProperty Z := by
  intro z v hz hn hv
  apply nonpos_of_positive_tests
  intro p hp
  obtain ⟨M, hM⟩ := hfin p hp
  have hinv : Tendsto (fun n => ‖z n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hdot : Tendsto (fun n => p ⬝ᵥ normalizedPlan (z n)) atTop (𝓝 (p ⬝ᵥ v)) :=
    (by fun_prop : Continuous fun x => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hbound : ∀ n, p ⬝ᵥ normalizedPlan (z n) ≤ ‖z n‖⁻¹ * M := by
    intro n
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨z n, hz n, rfl⟩) (inv_nonneg.mpr (norm_nonneg _))
  have := le_of_tendsto_of_tendsto hdot (hinv.mul_const M) (Eventually.of_forall hbound)
  simpa using this

/-- Every nonzero production plan normalizes to the unit sphere. -/
theorem norm_normalizedPlan {z : Fin k → ℝ} (hz : z ≠ 0) : ‖normalizedPlan z‖ = 1 := by
  rw [normalizedPlan, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- The recession condition rules out unbounded profit at every positive price. -/
theorem finitePositiveProfit_of_recession {Z : Set (Fin k → ℝ)}
    (hrec : RecessionProperty Z) : FinitePositiveProfit Z := by
  intro p hp
  by_contra hb
  rw [not_bddAbove_iff] at hb
  have hex : ∀ n : ℕ, ∃ z ∈ Z, 0 < p ⬝ᵥ z ∧ (n : ℝ) + 1 < ‖z‖ := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hbig⟩ := hb (((n : ℝ) + 1) * (k * ‖p‖ + 1))
    have hbnd := duality_abs_dotProduct_le p z
    have hcoef : 0 ≤ (k : ℝ) * ‖p‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hprofit : 0 < p ⬝ᵥ z := by nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    refine ⟨z, hz, hprofit, ?_⟩
    rw [abs_of_pos hprofit] at hbnd
    nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  choose z hz hprof hnorm using hex
  have hz0 : ∀ n, z n ≠ 0 := by
    intro n h
    have := hnorm n
    simp only [h, norm_zero] at this
    linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hball : ∀ n, normalizedPlan (z n) ∈ Metric.closedBall (0 : Fin k → ℝ) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, norm_normalizedPlan (hz0 n)]
  obtain ⟨v, _, s, hs, hv⟩ := (isCompact_closedBall (0 : Fin k → ℝ) 1).tendsto_subseq hball
  have hn : Tendsto (fun n => ‖z n‖) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact le_of_lt (by linarith [hnorm n])
  have hv0 : v ≤ 0 := hrec (fun n => z (s n)) v (fun n => hz (s n))
    (hn.comp hs.tendsto_atTop) hv
  have hnormv : ‖v‖ = 1 := by
    have heq : (fun n => ‖normalizedPlan (z (s n))‖) = fun _ => (1 : ℝ) :=
      funext fun n => norm_normalizedPlan (hz0 (s n))
    have ht := hv.norm
    change Tendsto (fun n => ‖normalizedPlan (z (s n))‖) atTop (𝓝 ‖v‖) at ht
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hvne : v ≠ 0 := by intro h; simp [h] at hnormv
  have hneg : p ⬝ᵥ v < 0 := by
    have h := dot_pos_of_nonneg_ne_zero hp (neg_nonneg.mpr hv0) (neg_ne_zero.mpr hvne)
    rw [dotProduct_neg] at h
    linarith
  have hdot := (by fun_prop : Continuous fun x : Fin k → ℝ => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hnonneg : 0 ≤ p ⬝ᵥ v := le_of_tendsto_of_tendsto tendsto_const_nhds hdot
    (Eventually.of_forall fun n => by
    change 0 ≤ p ⬝ᵥ normalizedPlan (z (s n))
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hprof _).le)
  exact (not_lt_of_ge hnonneg) hneg

/-- The recession property is equivalent to finiteness of every positive-price profit. -/
theorem recession_iff_finitePositiveProfit (Z : Set (Fin k → ℝ)) :
    RecessionProperty Z ↔ FinitePositiveProfit Z :=
  ⟨finitePositiveProfit_of_recession, recession_of_finitePositiveProfit⟩

end Kreps.GeneralEquilibrium.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite profit functions on the positive-price domain

Kreps I, §14.4, pp. 346--348; Chapter 9, pp. 204--207. The recession condition
provides finite profits. Their supremum is convex, hence continuous on the open
positive-price domain. These proofs use the actual unbounded technologies.
-/

namespace Kreps.GeneralEquilibrium.Production

open Filter Topology

variable {k : ℕ}

/-- Maximal profit, meaningful on the nonempty finite-profit domain. -/
noncomputable def profit (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) : ℝ :=
  sSup ((fun z => p ⬝ᵥ z) '' Z)

/-- The native set of globally profit-maximizing netputs. -/
def supply (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ Z ∧ ∀ y ∈ Z, p ⬝ᵥ y ≤ p ⬝ᵥ z}

/-- Attainment identifies the supremum with the maximizing plan's profit. -/
theorem profit_eq_of_supply {Z : Set (Fin k → ℝ)} {p z : Fin k → ℝ}
    (hz : z ∈ supply Z p) : profit Z p = p ⬝ᵥ z :=
  IsGreatest.csSup_eq ⟨⟨z, hz.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hz.2 y hy⟩

/-- The positive-price orthant is open. -/
theorem positive_prices_open : IsOpen {p : Fin k → ℝ | StrictlyPositive p} := by
  have heq : {p : Fin k → ℝ | StrictlyPositive p} = ⋂ i, {p | 0 < p i} := by
    ext p
    simp [StrictlyPositive]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The positive-price orthant is convex, including mixtures with a zero coefficient. -/
theorem positive_prices_convex : Convex ℝ {p : Fin k → ℝ | StrictlyPositive p} := by
  intro p hp q hq a b ha hb hab i
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hq i
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hp i))
      (mul_nonneg hb (hq i).le)

/-- Finite positive-price profits remain finite throughout a neighborhood of each positive price. -/
theorem finite_profit_eventually {Z : Set (Fin k → ℝ)} (hfin : FinitePositiveProfit Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) := by
  filter_upwards [positive_prices_open.mem_nhds hp] with q hq
  exact hfin q hq

/-- Supremum profit is convex on every convex region where it is finite. -/
theorem profit_convexOn {Z S : Set (Fin k → ℝ)} (hne : Z.Nonempty) (hS : Convex ℝ S)
    (hfin : ∀ p ∈ S, BddAbove ((fun z => p ⬝ᵥ z) '' Z)) : ConvexOn ℝ S (profit Z) := by
  refine ⟨hS, ?_⟩
  intro p hp q hq a b ha hb hab
  apply csSup_le (hne.image _)
  rintro _ ⟨z, hz, rfl⟩
  have hpz : p ⬝ᵥ z ≤ profit Z p := le_csSup (hfin p hp) ⟨z, hz, rfl⟩
  have hqz : q ⬝ᵥ z ≤ profit Z q := le_csSup (hfin q hq) ⟨z, hz, rfl⟩
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using
    add_le_add (mul_le_mul_of_nonneg_left hpz ha) (mul_le_mul_of_nonneg_left hqz hb)

/-- Convex finite profits are continuous on the entire open positive-price orthant. -/
theorem profit_continuousOn_of_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) :
    ContinuousOn (profit Z) {p : Fin k → ℝ | StrictlyPositive p} :=
  (profit_convexOn hne positive_prices_convex hfin).continuousOn positive_prices_open

/-- Finiteness in a neighborhood implies continuity at its center. -/
theorem profit_continuousAt_of_locally_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ContinuousAt (profit Z) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
  have hc : ConvexOn ℝ (Metric.ball p ε) (profit Z) :=
    profit_convexOn hne (convex_ball p ε) (fun _ hq => hball hq)
  exact (hc.continuousOn Metric.isOpen_ball).continuousAt (Metric.ball_mem_nhds p hε)

end Kreps.GeneralEquilibrium.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Production choices from primitive recession hypotheses

Kreps I, §14.4, pp. 346--348; Chapter 9, Lemma 9.8 and Proposition 9.9.
The uniform upper-section bound adapts `CompetitiveFirms/ProfitContinuity.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`. The remaining native
wrappers derive attainment, closed graphs and local compact bounds for supply.
-/

namespace Kreps.GeneralEquilibrium.Production

open Consumer Filter Topology

variable {k : ℕ}

/-- An upper section contains the feasible plans that weakly improve on a baseline plan. -/
def ProfitUpperSection (Z : Set (Fin k → ℝ)) (z₀ p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}

/-- A fixed feasible baseline makes nearby profit upper sections uniformly bounded. -/
theorem locally_bounded_profit_upper_sections_of_locally_finite {Z : Set (Fin k → ℝ)}
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R := by
  have hcont : ContinuousAt (profit Z) p :=
    profit_continuousAt_of_locally_finite ⟨z₀, hz₀⟩ hfin
  have hevent : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) ∧
      profit Z q < profit Z p + 1 ∧
      p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z₀ := by
    have hd : ContinuousAt (fun q : Fin k → ℝ => q ⬝ᵥ z₀) p := by fun_prop
    filter_upwards [hfin,
      hcont.eventually (eventually_lt_nhds (show profit Z p < profit Z p + 1 by linarith)),
      hd.eventually (eventually_gt_nhds (show p ⬝ᵥ z₀ - 1 < p ⬝ᵥ z₀ by linarith))]
      with q hq hval hbase
    exact ⟨hq, hval, hbase⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  let R : ℝ := (profit Z p + 1 - (p ⬝ᵥ z₀ - 1)) / d
  refine ⟨max R 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p (show 0 < ε / 2 by positivity)] with q hq
  intro z hz
  have hqball : dist q p < ε := lt_trans hq (by linarith)
  have hlow : p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z := (hball hqball).2.2.trans_le hz.2
  have hshift : ∀ i : Fin k, ∀ a : ℝ, |a| = d →
      dist (q + a • Pi.single i 1) p < ε := by
    intro i a ha
    rw [dist_eq_norm]
    calc ‖q + a • Pi.single i 1 - p‖ ≤ ‖q - p‖ + ‖a • Pi.single i 1‖ := by
          rw [show q + a • Pi.single i 1 - p = (q - p) + a • Pi.single i 1 by abel]
          exact norm_add_le _ _
      _ < ε := by
          rw [norm_smul, Real.norm_eq_abs, ha, Pi.norm_single, Real.norm_eq_abs, abs_one, mul_one]
          rw [Metric.mem_ball, dist_eq_norm] at hq
          dsimp [d]
          linarith
  apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
  intro i
  have hcoord : ∀ a : ℝ, |a| = d → a * z i < profit Z p + 1 - (p ⬝ᵥ z₀ - 1) := by
    intro a ha
    have hprice := hball (hshift i a ha)
    have hub : (q + a • Pi.single i 1) ⬝ᵥ z ≤ profit Z (q + a • Pi.single i 1) :=
      le_csSup hprice.1 ⟨z, hz.1, rfl⟩
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hub
    linarith [hprice.2.1]
  have hplus := hcoord d (abs_of_pos hd)
  have hminus := hcoord (-d) (by rw [abs_neg, abs_of_pos hd])
  have hzbound : |z i| ≤ R := by
    rw [abs_le]
    dsimp [R]
    constructor
    · apply neg_le.mp
      apply (le_div_iff₀ hd).mpr
      nlinarith
    · apply (le_div_iff₀ hd).mpr
      nlinarith
  exact (by simpa only [Real.norm_eq_abs] using hzbound.trans (le_max_left R 0))

/-- A fixed upper profit section is compact at a locally finite price. -/
theorem upper_section_compact {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {z₀ p : Fin k → ℝ} (hz₀ : z₀ ∈ Z)
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    IsCompact (ProfitUpperSection Z z₀ p) := by
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections_of_locally_finite hz₀ hfin
  have hb : ∀ z ∈ ProfitUpperSection Z z₀ p, ‖z‖ ≤ R := mem_of_mem_nhds hR
  apply (isCompact_closedBall (0 : Fin k → ℝ) R).of_isClosed_subset
  · exact hcl.inter (isClosed_le continuous_const (by fun_prop))
  · intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hb z hz

/-- Closed nonempty technologies with the recession property attain every positive-price profit. -/
theorem supply_nonempty {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) (p : Consumer.PositivePrices k) : (supply Z p.val).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hK := upper_section_compact hcl hz₀
    (finite_profit_eventually (finitePositiveProfit_of_recession hrec) p.property)
  have hneK : (ProfitUpperSection Z z₀ p.val).Nonempty :=
    ⟨z₀, hz₀, show p.val ⬝ᵥ z₀ ≤ p.val ⬝ᵥ z₀ from le_rfl⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hneK
    (by fun_prop : Continuous fun z : Fin k → ℝ => p.val ⬝ᵥ z).continuousOn
  refine ⟨z, hz.1, fun y hy => ?_⟩
  by_cases hh : p.val ⬝ᵥ z₀ ≤ p.val ⬝ᵥ y
  · exact hmax ⟨hy, hh⟩
  · exact (not_le.mp hh).le.trans hz.2

/-- The native supply correspondence has a sequentially closed graph. -/
theorem supply_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) :
    SequentialUpper (fun p : Consumer.PositivePrices k => supply Z p.val) := by
  apply parametricMaxima_sequentialUpper (A := fun _ : Consumer.PositivePrices k => Z)
    (F := fun p z => p.val ⬝ᵥ z)
  · intro p z p₀ zlim _ hz hm
    exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
  · intro p p₀ _ z hz
    exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
  · fun_prop

/-- The recession property supplies a common compact container for all nearby optimal plans. -/
theorem supply_localCompactBound {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    LocalCompactBound (fun p : Consumer.PositivePrices k => supply Z p.val) := by
  obtain ⟨z₀, hz₀⟩ := hne
  intro p
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections_of_locally_finite hz₀
    (finite_profit_eventually (finitePositiveProfit_of_recession hrec) p.property)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  have ht := continuous_subtype_val.continuousAt.tendsto (x := p)
  filter_upwards [ht.eventually hR] with q hq z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z ⟨hz.1, hz.2 z₀ hz₀⟩

/-- Maximized profit is continuous on the subtype of positive prices. -/
theorem profit_continuous {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    Continuous (fun p : Consumer.PositivePrices k => profit Z p.val) :=
  (profit_continuousOn_of_finite hne (finitePositiveProfit_of_recession hrec)).domRestrict

/-- Convex technologies have convex profit-maximizing sets. -/
theorem supply_convex {Z : Set (Fin k → ℝ)} (hZ : Convex ℝ Z) (p : Fin k → ℝ) :
    Convex ℝ (supply Z p) := by
  intro z hz w hw a b ha hb hab
  refine ⟨hZ hz.1 hw.1 ha hb hab, fun y hy => ?_⟩
  calc
    p ⬝ᵥ y = a * (p ⬝ᵥ y) + b * (p ⬝ᵥ y) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (p ⬝ᵥ z) + b * (p ⬝ᵥ w) :=
      add_le_add (mul_le_mul_of_nonneg_left (hz.2 y hy) ha)
        (mul_le_mul_of_nonneg_left (hw.2 y hy) hb)
    _ = _ := by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Supply is homogeneous of degree zero on its full price domain. -/
theorem supply_homogeneous (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) {a : ℝ} (ha : 0 < a) :
    supply Z (a • p) = supply Z p := by
  ext z
  simp only [supply, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul,
    mul_le_mul_iff_right₀ ha]

/-- At an attained maximum, positive price scaling scales the profit value by the same factor. -/
theorem profit_homogeneous {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hne : (supply Z p).Nonempty) {a : ℝ} (ha : 0 < a) :
    profit Z (a • p) = a * profit Z p := by
  obtain ⟨z, hz⟩ := hne
  have hz' : z ∈ supply Z (a • p) := by rwa [supply_homogeneous Z p ha]
  rw [profit_eq_of_supply hz', profit_eq_of_supply hz, smul_dotProduct, smul_eq_mul]

end Kreps.GeneralEquilibrium.Production

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite aggregation of correspondences

Local copy from Chapter 13, CorrespondenceAggregation.lean, at commit
56b88880da7dbd3f63473c45e5674ce0a554405. Imports and namespace adapted.

The topology needed for Proposition 13.6 and Problem 13.5. Finite products preserve
the sequential closed-graph property and local compact bounds. A continuous image
preserves the former property when the preimage correspondence has a local compact bound;
this compactness hypothesis is essential and is not inferred from a closed graph alone.
-/

namespace Kreps.GeneralEquilibrium

open Consumer Filter
open scoped Topology

/-- Finite products preserve sequential upper semicontinuity. -/
theorem sequentialUpper_pi {P ι X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : ι → P → Set X) (hA : ∀ i, SequentialUpper (A i)) :
    SequentialUpper (fun p => {x : ι → X | ∀ i, x i ∈ A i p}) := by
  intro p x p₀ x₀ hp hx hm i
  exact hA i p (fun n => x n i) p₀ (x₀ i) hp ((tendsto_pi_nhds.mp hx) i)
    (fun n => hm n i)

/-- A finite family of locally compact-bounded correspondences has a product bound. -/
theorem localCompactBound_pi {P ι X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [Finite ι] (A : ι → P → Set X) (hA : ∀ i, LocalCompactBound (A i)) :
    LocalCompactBound (fun p => {x : ι → X | ∀ i, x i ∈ A i p}) := by
  intro p
  choose K hK hlocal using fun i => hA i p
  refine ⟨{x : ι → X | ∀ i, x i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hlocal] with q hq x hx i
  exact hq i (hx i)

/-- Continuous images preserve local compact bounds. -/
theorem localCompactBound_image {P X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace Y] {A : P → Set X}
    (hA : LocalCompactBound A) {f : X → Y} (hf : Continuous f) :
    LocalCompactBound (fun p => f '' A p) := by
  intro p
  obtain ⟨K, hK, hlocal⟩ := hA p
  refine ⟨f '' K, hK.image hf, ?_⟩
  filter_upwards [hlocal] with q hq
  exact Set.image_mono hq

/-- The compact-preimage argument for upper semicontinuity of an aggregate. -/
theorem sequentialUpper_image {P X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    {A : P → Set X} (hA : SequentialUpper A) (hB : LocalCompactBound A)
    {f : X → Y} (hf : Continuous f) : SequentialUpper (fun p => f '' A p) := by
  intro p y p₀ y₀ hp hy hm
  choose x hx hxy using hm
  obtain ⟨K, hK, hlocal⟩ := hB p₀
  have hev : ∀ᶠ n in atTop, x n ∈ K := by
    filter_upwards [hp hlocal] with n hn
    exact hn (hx n)
  obtain ⟨x₀, _, ns, hns, hlim⟩ := hK.tendsto_subseq' hev.frequently
  have hx₀ : x₀ ∈ A p₀ := hA (fun n => p (ns n)) (fun n => x (ns n)) p₀ x₀
    (hp.comp hns.tendsto_atTop) hlim (fun n => hx (ns n))
  refine ⟨x₀, hx₀, ?_⟩
  have hfx := hf.continuousAt.tendsto.comp hlim
  have hfy : Tendsto (fun n => f (x (ns n))) atTop (𝓝 y₀) := by
    simpa only [Function.comp_def, hxy] using hy.comp hns.tendsto_atTop
  exact tendsto_nhds_unique hfx hfy

/-- Adding the current parameter to a correspondence preserves its closed graph. -/
theorem sequentialUpper_parameterGraph {P X : Type*} [TopologicalSpace P] [T2Space P]
    [TopologicalSpace X] {A : P → Set X} (hA : SequentialUpper A) :
    SequentialUpper (fun p => {q : P × X | q.1 = p ∧ q.2 ∈ A p}) := by
  intro p q p₀ q₀ hp hq hm
  have hfirst : q₀.1 = p₀ := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hq)
    (by simpa only [Function.comp_def, show (fun n => (q n).1) = p from
      funext fun n => (hm n).1] using hp)
  exact ⟨hfirst, hA p (fun n => (q n).2) p₀ q₀.2 hp
    (continuous_snd.continuousAt.tendsto.comp hq) (fun n => (hm n).2)⟩

/-- A compact neighborhood of the parameter and a local compact bound give a compact
bound for the parameterized graph. -/
theorem localCompactBound_parameterGraph {P X : Type*} [TopologicalSpace P]
    [WeaklyLocallyCompactSpace P] [TopologicalSpace X] {A : P → Set X}
    (hA : LocalCompactBound A) :
    LocalCompactBound (fun p => {q : P × X | q.1 = p ∧ q.2 ∈ A p}) := by
  intro p
  obtain ⟨C, hC, hCp⟩ := exists_compact_mem_nhds p
  obtain ⟨K, hK, hlocal⟩ := hA p
  refine ⟨C ×ˢ K, hC.prod hK, ?_⟩
  filter_upwards [hCp, hlocal] with q hq hlocal z hz
  exact ⟨hz.1.symm ▸ hq, hlocal hz.2⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Aggregate excess demand with firms and distributed profits

Kreps I, pp. 346–347. Households use the endogenous wealth of Definition 14.2:
endowment value plus distributed maximized profits. The signed Minkowski sum
subtracts optimal firm netputs. All optimizers, continuity, local compact bounds,
convexity, homogeneity and Walras law are derived from primitive assumptions.
Nonpositive aggregate excess demand is equivalent to the existing equilibrium
definition. Consumer definitions are attributed local copies of Chapter 3;
finite-product/image topology is copied from Chapter 13.

Zero production is an explicit sufficient budget-viability hypothesis. No
strictly positive income is required: the proof includes zero endowments and
zero wealth. This theorem concerns positive prices; it does not extend the
recession-based existence of supply to prices on the boundary of the simplex.
-/

namespace Kreps.GeneralEquilibrium
open Consumer Filter Topology
open scoped NNReal
variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Primitive sufficient hypotheses for production excess demand on the positive-price domain.
Zero production ensures nonnegative household wealth; this assumption is explicit. -/
structure ProductionAggregationHyp (E : Economy H F k) : Prop where
  consumption_orthant : ∀ h, E.consumption h = Set.Ici 0
  utility_continuous : ∀ h, ContinuousOn (E.utility h) (E.consumption h)
  utility_quasiconcave : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h)
  utility_insatiable : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)
  production_closed : ∀ f, IsClosed (E.production f)
  production_convex : ∀ f, Convex ℝ (E.production f)
  production_zero : ∀ f, 0 ∈ E.production f
  production_recession : ∀ f, Production.RecessionProperty (E.production f)

/-- Household wealth includes endowment value and ownership shares of maximized firm profits. -/
noncomputable def profitWealth (E : Economy H F k) (p : Fin k → ℝ) (h : H) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * Production.profit (E.production f) p

/-- The full optimizing household correspondence at profit-funded wealth. -/
def householdChoice (E : Economy H F k) (p : Fin k → ℝ) (h : H) : Set (Fin k → ℝ) :=
  {x | x ∈ E.consumption h ∧ p ⬝ᵥ x ≤ profitWealth E p h ∧
    ∀ y ∈ E.consumption h, p ⬝ᵥ y ≤ profitWealth E p h → E.utility h y ≤ E.utility h x}

/-- The literal signed Minkowski aggregation on pp. 346–347: household net demands minus firms'
optimal netputs. -/
def productionExcessDemand (E : Economy H F k) (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {v | ∃ x : H → Fin k → ℝ, ∃ z : F → Fin k → ℝ,
    (∀ h, x h ∈ householdChoice E p h) ∧
    (∀ f, z f ∈ Production.supply (E.production f) p) ∧
    v = (∑ h, (x h - E.endowment h)) - ∑ f, z f}

/-- Every optimal firm profile gives the wealth used in Definition 14.2. -/
theorem profitWealth_eq_wealth (E : Economy H F k) {p : Fin k → ℝ}
    {z : F → Fin k → ℝ} (hz : ∀ f, z f ∈ Production.supply (E.production f) p) (h : H) :
    profitWealth E p h = wealth E p z h := by
  simp only [profitWealth, wealth, Production.profit_eq_of_supply (hz _)]

/-- Nonnegative endowments and feasible zero production ensure affordable household budgets. -/
theorem profitWealth_nonneg {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) : 0 ≤ profitWealth E p.val h := by
  have hend : 0 ≤ E.endowment h := by
    have := E.endowment_mem h
    rwa [hE.consumption_orthant] at this
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (p.property j).le (hend j)
  · apply Finset.sum_nonneg
    intro f _
    apply mul_nonneg (E.share_nonneg h f)
    obtain ⟨z, hz⟩ := Production.supply_nonempty (hE.production_closed f)
      (E.production_nonempty f) (hE.production_recession f) p
    rw [Production.profit_eq_of_supply hz]
    simpa only [dotProduct_zero] using hz.2 0 (hE.production_zero f)

/-- Profit-funded income as a nonnegative scalar for the Chapter 3 consumer problem. -/
noncomputable def householdIncome {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) : ℝ≥0 := ⟨profitWealth E p.val h, profitWealth_nonneg hE p h⟩

/-- The economy's utility restricted to the same orthant subtype used in Chapter 3. -/
def householdUtility (E : Economy H F k) (h : H) (x : NonnegativeOrthant k) : ℝ :=
  E.utility h x.val

/-- Continuous primitive utilities remain continuous on the orthant subtype. -/
theorem householdUtility_continuous {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : Continuous (householdUtility E h) := by
  have hc := hE.utility_continuous h
  rw [hE.consumption_orthant] at hc
  exact hc.domRestrict

/-- The native household correspondence is exactly the image of Chapter 3 Marshallian demand. -/
theorem householdChoice_eq_image {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) :
    householdChoice E p.val h = Subtype.val ''
      MarshallianDemand (householdUtility E h) p (householdIncome hE p h) := by
  ext x
  constructor
  · intro hx
    have hnon : 0 ≤ x := by simpa only [hE.consumption_orthant, Set.mem_Ici] using hx.1
    refine ⟨⟨x, hnon⟩, ⟨hx.2.1, ?_⟩, rfl⟩
    intro y hy
    exact hx.2.2 y.val (by simpa only [hE.consumption_orthant, Set.mem_Ici] using y.property) hy
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa only [hE.consumption_orthant, Set.mem_Ici] using x.property, hx.1, ?_⟩
    intro y hy hb
    have hnon : 0 ≤ y := by simpa only [hE.consumption_orthant, Set.mem_Ici] using hy
    exact hx.2 ⟨y, hnon⟩ hb

/-- Continuous utility and nonnegative profit-funded income give actual household optimizers. -/
theorem householdChoice_nonempty {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) : (householdChoice E p.val h).Nonempty := by
  rw [householdChoice_eq_image hE]
  exact (proposition_3_1b (householdUtility_continuous hE h) p _).image _

/-- All consumer and firm optimization problems attain solutions, giving nonempty aggregate
excess demand. -/
theorem productionExcessDemand_nonempty {E : Economy H F k}
    (hE : ProductionAggregationHyp E) (p : PositivePrices k) :
    (productionExcessDemand E p.val).Nonempty := by
  choose x hx using householdChoice_nonempty hE p
  choose z hz using fun f => Production.supply_nonempty (hE.production_closed f)
    (E.production_nonempty f) (hE.production_recession f) p
  exact ⟨_, x, z, hx, hz, rfl⟩

/-- Nonpositive aggregate excess demand is equivalent to the original Walrasian equilibrium
definition, with the same endogenous wealth. -/
theorem productionExcessDemand_equilibrium {E : Economy H F k} {p : Fin k → ℝ} :
    (∃ v ∈ productionExcessDemand E p, v ≤ 0) ↔
      ∃ x z, WalrasianEquilibrium E p x z := by
  constructor
  · rintro ⟨v, ⟨x, z, hx, hz, rfl⟩, hv⟩
    refine ⟨x, z, ⟨fun h => (hx h).1, ?_, ?_, fun f => (hz f).1,
      fun f => (hz f).2, ?_⟩⟩
    · intro h
      rw [← profitWealth_eq_wealth E hz]
      exact (hx h).2.1
    · intro h y hy hb
      apply (hx h).2.2 y hy
      rwa [profitWealth_eq_wealth E hz]
    · intro j
      have hh := hv j
      simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, Pi.zero_apply] at hh
      linarith
  · rintro ⟨x, z, he⟩
    have hz : ∀ f, z f ∈ Production.supply (E.production f) p :=
      fun f => ⟨he.production_mem f, he.firm_optimal f⟩
    refine ⟨_, ⟨x, z, ?_, hz, rfl⟩, ?_⟩
    · intro h
      rw [householdChoice, Set.mem_ofPred_eq, profitWealth_eq_wealth E hz]
      exact ⟨he.consumption_mem h, he.budget h, he.consumer_optimal h⟩
    · intro j
      simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, Pi.zero_apply]
      linarith [he.clearing j]

/-- The economy's open-ball local insatiability implies the Chapter 3 closed-ball convention. -/
theorem householdUtility_insatiable {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : LocallyInsatiable (UtilityPref (householdUtility E h)) := by
  intro x ε hε
  have hx : x.val ∈ E.consumption h := by
    simpa only [hE.consumption_orthant, Set.mem_Ici] using x.property
  obtain ⟨y, hy, hd, hu⟩ := hE.utility_insatiable h x.val hx ε hε
  have hy0 : 0 ≤ y := by simpa only [hE.consumption_orthant, Set.mem_Ici] using hy
  exact ⟨⟨y, hy0⟩, hd.le, hu.le, not_le.mpr hu⟩

/-- Local insatiability forces each household to spend all profit-funded wealth. -/
theorem householdChoice_spends {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {h : H} {x : Fin k → ℝ} (hx : x ∈ householdChoice E p.val h) :
    p.val ⬝ᵥ x = profitWealth E p.val h := by
  rw [householdChoice_eq_image hE] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  exact proposition_3_1d (householdUtility_insatiable hE h) p _ hx

/-- Ownership shares summing to one distribute every firm's entire profit. -/
theorem sum_profitWealth (E : Economy H F k) (p : Fin k → ℝ) :
    (∑ h, profitWealth E p h) = (∑ h, p ⬝ᵥ E.endowment h) +
      ∑ f, Production.profit (E.production f) p := by
  simp only [profitWealth, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, E.share_sum, one_mul]

/-- Budget exhaustion and full distribution of profits give the exact aggregate Walras equality. -/
theorem productionExcessDemand_walras {E : Economy H F k}
    (hE : ProductionAggregationHyp E) (p : PositivePrices k)
    {v : Fin k → ℝ} (hv : v ∈ productionExcessDemand E p.val) : p.val ⬝ᵥ v = 0 := by
  obtain ⟨x, z, hx, hz, rfl⟩ := hv
  simp only [dotProduct_sub, dotProduct_sum, Finset.sum_sub_distrib,
    householdChoice_spends hE p (hx _), sum_profitWealth,
    Production.profit_eq_of_supply (hz _)]
  ring

/-- Quasi-concave utility makes the entire optimizing household correspondence convex. -/
theorem householdChoice_convex {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : Fin k → ℝ) (h : H) : Convex ℝ (householdChoice E p h) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hC, hq⟩ := quasiconcaveOn_iff_min_le.mp (hE.utility_quasiconcave h)
  refine ⟨hC hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤
          a * profitWealth E p h + b * profitWealth E p h :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
          (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = profitWealth E p h := by rw [← add_mul, hab, one_mul]
  · intro w hw hbw
    exact (le_min (hx.2.2 w hw hbw) (hy.2.2 w hw hbw)).trans
      (hq hx.1 hy.1 ha hb hab)

/-- Recession hypotheses imply continuous finite profits, hence continuous household wealth. -/
theorem profitWealth_continuous {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : Continuous (fun p : PositivePrices k => profitWealth E p.val h) := by
  apply Continuous.add (by fun_prop)
  apply continuous_finsetSum
  intro f _
  exact (Production.profit_continuous (E.production_nonempty f)
    (hE.production_recession f)).const_mul (E.share h f)

/-- The nonnegative-income parameter varies continuously, including zero wealth. -/
theorem householdIncome_continuous {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : Continuous (fun p : PositivePrices k => householdIncome hE p h) :=
  (profitWealth_continuous hE h).subtype_mk _

/-- Chapter 3 Berge results give a sequentially closed graph and a local compact bound. -/
theorem householdChoice_topology {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : SequentialUpper (fun p : PositivePrices k => householdChoice E p.val h) ∧
      LocalCompactBound (fun p : PositivePrices k => householdChoice E p.val h) := by
  let θ : PositivePrices k → PriceIncome k := fun p => (p, householdIncome hE p h)
  have ht : Continuous θ := continuous_id.prodMk (householdIncome_continuous hE h)
  let D := fun p : PositivePrices k =>
    MarshallianDemand (householdUtility E h) p (householdIncome hE p h)
  have hs : SequentialUpper D := by
    intro p x p₀ x₀ hp hx hm
    exact proposition_3_3b (householdUtility_continuous hE h) (θ ∘ p) x (θ p₀) x₀
      (ht.continuousAt.tendsto.comp hp) hx hm
  have hb : LocalCompactBound D := by
    intro p
    obtain ⟨K, hK, hnear⟩ := marshallianDemand_localCompactBound
      (householdUtility_continuous hE h) (θ p)
    exact ⟨K, hK, (ht.tendsto p).eventually hnear⟩
  have he : (fun p : PositivePrices k => householdChoice E p.val h) =
      fun p => Subtype.val '' D p := funext fun p => householdChoice_eq_image hE p h
  rw [he]
  exact ⟨sequentialUpper_image hs hb continuous_subtype_val,
    localCompactBound_image hb continuous_subtype_val⟩

/-- Scaling positive prices scales maximized profits and household wealth by the same factor. -/
theorem profitWealth_scale {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) (h : H) :
    profitWealth E (a • p.val) h = a * profitWealth E p.val h := by
  simp only [profitWealth, smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Production.profit_homogeneous (Production.supply_nonempty (hE.production_closed f)
    (E.production_nonempty f) (hE.production_recession f) p) ha]
  ring

/-- The complete household demand set is homogeneous of degree zero. -/
theorem householdChoice_scale {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) (h : H) :
    householdChoice E (a • p.val) h = householdChoice E p.val h := by
  ext x
  simp only [householdChoice, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul,
    profitWealth_scale hE p ha, mul_le_mul_iff_right₀ ha]

/-- The signed aggregate correspondence is homogeneous of degree zero. -/
theorem productionExcessDemand_scale {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) :
    productionExcessDemand E (a • p.val) = productionExcessDemand E p.val := by
  simp only [productionExcessDemand, householdChoice_scale hE p ha,
    Production.supply_homogeneous _ _ ha]

/-- Convex individual optimizing sets give a convex signed aggregate. -/
theorem productionExcessDemand_convex {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : Fin k → ℝ) : Convex ℝ (productionExcessDemand E p) := by
  rintro v ⟨x, z, hx, hz, rfl⟩ w ⟨x', z', hx', hz', rfl⟩ a b ha hb hab
  refine ⟨a • x + b • x', a • z + b • z',
    fun h => householdChoice_convex hE p h (hx h) (hx' h) ha hb hab,
    fun f => Production.supply_convex (hE.production_convex f) p
      (hz f) (hz' f) ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  have hb1 : b = 1 - a := by linarith
  rw [hb1]
  module

/-- The finite product of household and firm optimizing correspondences. -/
def optimizingProfiles (E : Economy H F k) (p : Fin k → ℝ) :
    Set ((H → Fin k → ℝ) × (F → Fin k → ℝ)) :=
  {q | (∀ h, q.1 h ∈ householdChoice E p h) ∧
    (∀ f, q.2 f ∈ Production.supply (E.production f) p)}

/-- The signed summation map from optimizing profiles to net market demand. -/
def profileNetDemand (E : Economy H F k)
    (q : (H → Fin k → ℝ) × (F → Fin k → ℝ)) : Fin k → ℝ :=
  (∑ h, (q.1 h - E.endowment h)) - ∑ f, q.2 f

/-- The existential Minkowski definition equals the continuous image of optimizing profiles. -/
theorem productionExcessDemand_image (E : Economy H F k) (p : Fin k → ℝ) :
    productionExcessDemand E p = profileNetDemand E '' optimizingProfiles E p := by
  ext v
  constructor
  · rintro ⟨x, z, hx, hz, he⟩
    exact ⟨(x, z), ⟨hx, hz⟩, he.symm⟩
  · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, he⟩
    exact ⟨x, z, hx, hz, he.symm⟩

/-- Finite products preserve closed graphs and local compact bounds for optimizing profiles. -/
theorem optimizingProfiles_topology {E : Economy H F k} (hE : ProductionAggregationHyp E) :
    SequentialUpper (fun p : PositivePrices k => optimizingProfiles E p.val) ∧
      LocalCompactBound (fun p : PositivePrices k => optimizingProfiles E p.val) := by
  have hsC := sequentialUpper_pi
    (fun h (p : PositivePrices k) => householdChoice E p.val h)
    (fun h => (householdChoice_topology hE h).1)
  have hbC := localCompactBound_pi
    (fun h (p : PositivePrices k) => householdChoice E p.val h)
    (fun h => (householdChoice_topology hE h).2)
  have hsF := sequentialUpper_pi
    (fun f (p : PositivePrices k) => Production.supply (E.production f) p.val)
    (fun f => Production.supply_sequentialUpper (hE.production_closed f))
  have hbF := localCompactBound_pi
    (fun f (p : PositivePrices k) => Production.supply (E.production f) p.val)
    (fun f => Production.supply_localCompactBound (E.production_nonempty f)
      (hE.production_recession f))
  constructor
  · intro p q p₀ q₀ hp hq hm
    exact ⟨hsC p (fun n => (q n).1) p₀ q₀.1 hp
      (continuous_fst.continuousAt.tendsto.comp hq) (fun n => (hm n).1),
      hsF p (fun n => (q n).2) p₀ q₀.2 hp
        (continuous_snd.continuousAt.tendsto.comp hq) (fun n => (hm n).2)⟩
  · intro p
    obtain ⟨C, hC, hnearC⟩ := hbC p
    obtain ⟨Z, hZ, hnearZ⟩ := hbF p
    refine ⟨C ×ˢ Z, hC.prod hZ, ?_⟩
    filter_upwards [hnearC, hnearZ] with q hqC hqZ v hv
    exact ⟨hqC hv.1, hqZ hv.2⟩

/-- Compact-preimage subsequences transfer the closed graph to the aggregate correspondence. -/
theorem productionExcessDemand_topology {E : Economy H F k} (hE : ProductionAggregationHyp E) :
    SequentialUpper (fun p : PositivePrices k => productionExcessDemand E p.val) ∧
      LocalCompactBound (fun p : PositivePrices k => productionExcessDemand E p.val) := by
  have he : (fun p : PositivePrices k => productionExcessDemand E p.val) =
      fun p => profileNetDemand E '' optimizingProfiles E p.val :=
    funext fun p => productionExcessDemand_image E p.val
  rw [he]
  have hc : Continuous (profileNetDemand E) := by unfold profileNetDemand; fun_prop
  have ht := optimizingProfiles_topology hE
  exact ⟨sequentialUpper_image ht.1 ht.2 hc, localCompactBound_image ht.2 hc⟩

/-- The local compact bound also gives Mathlib's open-set upper hemicontinuity. -/
theorem productionExcessDemand_upperHemicontinuous {E : Economy H F k}
    (hE : ProductionAggregationHyp E) :
    UpperHemicontinuous (fun p : PositivePrices k => productionExcessDemand E p.val) := by
  intro p
  obtain ⟨K, hK, hb⟩ := (productionExcessDemand_topology hE).2 p
  exact sequentialUpper_upperHemicontinuousAt (productionExcessDemand_topology hE).1
    hK.isSeqCompact hb

/-- The four properties on p. 347, plus nonemptiness, follow from primitive household and firm
hypotheses. -/
theorem productionExcessDemand_properties {E : Economy H F k}
    (hE : ProductionAggregationHyp E) :
    (∀ p : PositivePrices k, (productionExcessDemand E p.val).Nonempty ∧
      Convex ℝ (productionExcessDemand E p.val) ∧
      ∀ v ∈ productionExcessDemand E p.val, p.val ⬝ᵥ v = 0) ∧
    (∀ (p : PositivePrices k) (a : ℝ), 0 < a →
      productionExcessDemand E (a • p.val) = productionExcessDemand E p.val) ∧
    SequentialUpper (fun p : PositivePrices k => productionExcessDemand E p.val) ∧
    UpperHemicontinuous (fun p : PositivePrices k => productionExcessDemand E p.val) :=
  ⟨fun p => ⟨productionExcessDemand_nonempty hE p,
    productionExcessDemand_convex hE p.val, fun _ => productionExcessDemand_walras hE p⟩,
    fun p a ha => productionExcessDemand_scale hE p (a := a) ha,
    (productionExcessDemand_topology hE).1, productionExcessDemand_upperHemicontinuous hE⟩

end Kreps.GeneralEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A positive-profit witness for production aggregation

An explicit one-good household/firm economy satisfies every hypothesis of
the pp. 346–347 construction. At unit price, the firm earns one, household wealth
is two, and consuming two while producing one is a Walrasian equilibrium.
This verifies the distributed-profit term rather than only pure exchange.
-/

namespace Kreps.GeneralEquilibrium
open Consumer Filter Topology

/-- A one-good economy with one household, one firm, unit endowment and production between zero
and one. -/
def profitAggregationExample : Economy Unit Unit 1 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ x => x 0
  endowment := fun _ => 1
  endowment_mem := fun _ => by intro j; norm_num
  production := fun _ => Set.Icc 0 1
  production_nonempty := fun _ => ⟨0, le_rfl, by intro j; norm_num⟩
  share := fun _ _ => 1
  share_nonneg := fun _ _ => zero_le_one
  share_sum := fun _ => by simp

/-- The positive-profit example satisfies every primitive aggregation hypothesis. -/
theorem profitAggregationExample_hyp : ProductionAggregationHyp profitAggregationExample := by
  constructor
  · intro h; rfl
  · intro h; exact (continuous_apply 0).continuousOn
  · intro h
    change QuasiconcaveOn ℝ (Set.Ici (0 : Fin 1 → ℝ)) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      dotProduct_quasiconcave (convex_Ici (0 : Fin 1 → ℝ)) (fun _ => 1)
  · intro h x hx ε hε
    refine ⟨x + (fun _ => ε / 2), ?_, ?_, ?_⟩
    · intro j
      exact add_nonneg (hx j) (half_pos hε).le
    · rw [dist_eq_norm, add_sub_cancel_left, pi_norm_const, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
    · change x 0 < x 0 + ε / 2
      linarith
  · intro f; exact isClosed_Icc
  · intro f; exact convex_Icc 0 1
  · intro f; exact ⟨le_rfl, by intro j; norm_num⟩
  · intro f
    apply Production.recession_of_finitePositiveProfit
    intro p hp
    refine ⟨p 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [dotProduct, Fin.sum_univ_one]
    exact (mul_le_mul_of_nonneg_left (hz.2 0) (hp 0).le).trans_eq (mul_one _)

/-- The firm optimally produces one unit at unit price. -/
theorem profitAggregationExample_supply :
    (1 : Fin 1 → ℝ) ∈ Production.supply (profitAggregationExample.production ()) 1 := by
  refine ⟨⟨by intro j; norm_num, le_rfl⟩, ?_⟩
  intro y hy
  simpa only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul] using hy.2 0

/-- Profit is one and household wealth is two, explicitly including ownership income. -/
theorem profitAggregationExample_profit_wealth :
    Production.profit (profitAggregationExample.production ()) 1 = 1 ∧
      profitWealth profitAggregationExample 1 () = 2 := by
  have hp := Production.profit_eq_of_supply profitAggregationExample_supply
  have hv : Production.profit (profitAggregationExample.production ()) 1 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul] using hp
  refine ⟨hv, ?_⟩
  simp only [profitWealth, profitAggregationExample, Finset.univ_unique,
    Finset.sum_singleton, dotProduct, Pi.one_apply, one_mul] at hv ⊢
  linarith

/-- Consuming two units and producing one is an equilibrium of the original economy definition. -/
theorem profitAggregationExample_equilibrium :
    WalrasianEquilibrium profitAggregationExample 1 (fun _ => 2) (fun _ => 1) := by
  have hw : wealth profitAggregationExample 1 (fun _ => 1) () = 2 := by
    rw [← profitWealth_eq_wealth _ (fun _ => profitAggregationExample_supply)]
    exact profitAggregationExample_profit_wealth.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h j; norm_num
  · intro h
    cases h
    rw [hw]
    norm_num [dotProduct, Fin.sum_univ_one]
  · intro h y _ hb
    cases h
    rw [hw] at hb
    change y 0 ≤ 2
    simpa only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul] using hb
  · intro f; exact profitAggregationExample_supply.1
  · intro f; exact profitAggregationExample_supply.2
  · intro j
    norm_num [profitAggregationExample]

end Kreps.GeneralEquilibrium

set_option linter.style.longLine false
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_polynomial_det_id_add_smul
#print axioms Kreps.GeneralEquilibrium.FixedPoint.integral_eq_of_polynomial_of_eq_on_Ioc
#print axioms Kreps.GeneralEquilibrium.FixedPoint.isUnit_id_add_smul
#print axioms Kreps.GeneralEquilibrium.FixedPoint.no_C1_retraction
#print axioms Kreps.GeneralEquilibrium.FixedPoint.C1Restrictions
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_C1_approx_real
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_C1_approx
#print axioms Kreps.GeneralEquilibrium.FixedPoint.brouwer_closedBall
#print axioms Kreps.GeneralEquilibrium.FixedPoint.brouwer_ball
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_lipschitz_retraction
#print axioms Kreps.GeneralEquilibrium.FixedPoint.brouwer_inner
#print axioms Kreps.GeneralEquilibrium.FixedPoint.brouwer
#print axioms Kreps.GeneralEquilibrium.FixedPoint.brouwer_subtype
#print axioms Kreps.GeneralEquilibrium.FixedPoint.theorem_17_3
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_approx_fixed_point
#print axioms Kreps.GeneralEquilibrium.FixedPoint.schauder
#print axioms Kreps.GeneralEquilibrium.FixedPoint.schauder_subtype
#print axioms Kreps.GeneralEquilibrium.FixedPoint.schauder_closed
#print axioms Kreps.GeneralEquilibrium.FixedPoint.schauder_closed_subtype
#print axioms Kreps.GeneralEquilibrium.FixedPoint.graphOn
#print axioms Kreps.GeneralEquilibrium.FixedPoint.tent
#print axioms Kreps.GeneralEquilibrium.FixedPoint.tent_nonneg
#print axioms Kreps.GeneralEquilibrium.FixedPoint.tent_pos_iff
#print axioms Kreps.GeneralEquilibrium.FixedPoint.continuous_tent
#print axioms Kreps.GeneralEquilibrium.FixedPoint.isClosed_apply_of_isClosed_graphOn
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_approx_fixedPoint
#print axioms Kreps.GeneralEquilibrium.FixedPoint.exists_uhc
#print axioms Kreps.GeneralEquilibrium.FixedPoint.kakutani
#print axioms Kreps.GeneralEquilibrium.FixedPoint.kakutani_euclidean
#print axioms Kreps.GeneralEquilibrium.Economy
#print axioms Kreps.GeneralEquilibrium.Economy.mk
#print axioms Kreps.GeneralEquilibrium.Economy.consumption
#print axioms Kreps.GeneralEquilibrium.Economy.utility
#print axioms Kreps.GeneralEquilibrium.Economy.endowment
#print axioms Kreps.GeneralEquilibrium.Economy.endowment_mem
#print axioms Kreps.GeneralEquilibrium.Economy.production
#print axioms Kreps.GeneralEquilibrium.Economy.production_nonempty
#print axioms Kreps.GeneralEquilibrium.Economy.share
#print axioms Kreps.GeneralEquilibrium.Economy.share_nonneg
#print axioms Kreps.GeneralEquilibrium.Economy.share_sum
#print axioms Kreps.GeneralEquilibrium.wealth
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.mk
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.consumption_mem
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.budget
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.consumer_optimal
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.production_mem
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.firm_optimal
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.clearing
#print axioms Kreps.GeneralEquilibrium.SociallyFeasible
#print axioms Kreps.GeneralEquilibrium.WalrasianEquilibrium.sociallyFeasible
#print axioms Kreps.GeneralEquilibrium.wealth_scale
#print axioms Kreps.GeneralEquilibrium.proposition_14_4a
#print axioms Kreps.GeneralEquilibrium.LocallyInsatiableOn
#print axioms Kreps.GeneralEquilibrium.GloballyInsatiableOn
#print axioms Kreps.GeneralEquilibrium.LocallyInsatiableOn.globally
#print axioms Kreps.GeneralEquilibrium.proposition_14_4b
#print axioms Kreps.GeneralEquilibrium.proposition_14_4c
#print axioms Kreps.GeneralEquilibrium.equilibrium_profit_nonneg
#print axioms Kreps.GeneralEquilibrium.endowment_affordable
#print axioms Kreps.GeneralEquilibrium.aggregate_wealth
#print axioms Kreps.GeneralEquilibrium.proposition_14_4e_walras
#print axioms Kreps.GeneralEquilibrium.excessSupply
#print axioms Kreps.GeneralEquilibrium.excessSupply_nonneg
#print axioms Kreps.GeneralEquilibrium.value_excessSupply
#print axioms Kreps.GeneralEquilibrium.equilibrium_complementarity
#print axioms Kreps.GeneralEquilibrium.proposition_14_4e_free_good
#print axioms Kreps.GeneralEquilibrium.positive_prices_exact_clearing
#print axioms Kreps.GeneralEquilibrium.FreeDisposalGood
#print axioms Kreps.GeneralEquilibrium.proposition_14_4d_firm
#print axioms Kreps.GeneralEquilibrium.proposition_14_4d_consumer
#print axioms Kreps.GeneralEquilibrium.StrictlyDesirableGood
#print axioms Kreps.GeneralEquilibrium.proposition_14_5_part1
#print axioms Kreps.GeneralEquilibrium.proposition_14_5_part2
#print axioms Kreps.GeneralEquilibrium.proposition_A8_1
#print axioms Kreps.GeneralEquilibrium.proposition_A8_2
#print axioms Kreps.GeneralEquilibrium.UpperSemicontinuousCorrespondence
#print axioms Kreps.GeneralEquilibrium.upperSemicontinuous_closedGraph
#print axioms Kreps.GeneralEquilibrium.proposition_A8_3
#print axioms Kreps.GeneralEquilibrium.proposition_14_6
#print axioms Kreps.GeneralEquilibrium.corollary_A8_4
#print axioms Kreps.GeneralEquilibrium.IsContraction
#print axioms Kreps.GeneralEquilibrium.proposition_A8_6
#print axioms Kreps.GeneralEquilibrium.banach_iteration
#print axioms Kreps.GeneralEquilibrium.proposition_A8_10
#print axioms Kreps.GeneralEquilibrium.proposition_A8_11
#print axioms Kreps.GeneralEquilibrium.tarski_cube
#print axioms Kreps.GeneralEquilibrium.translation_no_fixed_point
#print axioms Kreps.GeneralEquilibrium.negative_translation_no_fixed_point
#print axioms Kreps.GeneralEquilibrium.ContractiveCorrespondence
#print axioms Kreps.GeneralEquilibrium.proposition_A8_8
#print axioms Kreps.GeneralEquilibrium.nadler_all_points_fixed
#print axioms Kreps.GeneralEquilibrium.strategySet
#print axioms Kreps.GeneralEquilibrium.GeneralizedNash
#print axioms Kreps.GeneralEquilibrium.productCorrespondence_closedGraph
#print axioms Kreps.GeneralEquilibrium.problem_14_6
#print axioms Kreps.GeneralEquilibrium.proposition_14_8
#print axioms Kreps.GeneralEquilibrium.headsTails_no_feasible_profile
#print axioms Kreps.GeneralEquilibrium.priceSimplex
#print axioms Kreps.GeneralEquilibrium.priceSimplex_vertex
#print axioms Kreps.GeneralEquilibrium.openPriceSimplex
#print axioms Kreps.GeneralEquilibrium.euclideanDistanceTo
#print axioms Kreps.GeneralEquilibrium.euclideanDistanceTo_continuous
#print axioms Kreps.GeneralEquilibrium.euclideanDistanceTo_of_mem
#print axioms Kreps.GeneralEquilibrium.euclideanDistanceTo_zero_iff
#print axioms Kreps.GeneralEquilibrium.prescribedExcessDemand
#print axioms Kreps.GeneralEquilibrium.prescribedExcessDemand_continuous
#print axioms Kreps.GeneralEquilibrium.prescribedExcessDemand_walras
#print axioms Kreps.GeneralEquilibrium.prescribedExcessDemand_zero_iff
#print axioms Kreps.GeneralEquilibrium.nonpositive_excessDemand_eq_zero
#print axioms Kreps.GeneralEquilibrium.prescribedExcessDemand_nonpositive_iff
#print axioms Kreps.GeneralEquilibrium.oneGoodEconomy
#print axioms Kreps.GeneralEquilibrium.noFirms
#print axioms Kreps.GeneralEquilibrium.oneGood_desirable
#print axioms Kreps.GeneralEquilibrium.oneGood_equilibrium
#print axioms Kreps.GeneralEquilibrium.oneGood_all_equilibrium_prices_positive
#print axioms Kreps.GeneralEquilibrium.oneGood_zero_not_equilibrium
#print axioms Kreps.GeneralEquilibrium.vanishingPrices
#print axioms Kreps.GeneralEquilibrium.vanishingPrices_equilibrium
#print axioms Kreps.GeneralEquilibrium.vanishingPrices_tendsto_zero
#print axioms Kreps.GeneralEquilibrium.proposition_14_14_unnormalized_counterexample
#print axioms Kreps.GeneralEquilibrium.leontiefEconomy
#print axioms Kreps.GeneralEquilibrium.leontief_utility_continuous
#print axioms Kreps.GeneralEquilibrium.leontief_budget
#print axioms Kreps.GeneralEquilibrium.leontief_optimal
#print axioms Kreps.GeneralEquilibrium.leontief_every_simplex_price
#print axioms Kreps.GeneralEquilibrium.leontief_multiple_equilibrium_prices
#print axioms Kreps.GeneralEquilibrium.priceSimplex_isClosed
#print axioms Kreps.GeneralEquilibrium.priceSimplex_subset_cube
#print axioms Kreps.GeneralEquilibrium.priceSimplex_isCompact
#print axioms Kreps.GeneralEquilibrium.priceSimplex_convex
#print axioms Kreps.GeneralEquilibrium.priceSimplex_nonempty
#print axioms Kreps.GeneralEquilibrium.auctioneerPrices
#print axioms Kreps.GeneralEquilibrium.auctioneerPrices_nonempty
#print axioms Kreps.GeneralEquilibrium.auctioneerPrices_convex
#print axioms Kreps.GeneralEquilibrium.coordinate_le_auctioneer_value
#print axioms Kreps.GeneralEquilibrium.auctioneerPrices_iff_maximal_support
#print axioms Kreps.GeneralEquilibrium.auctioneerPrices_closedGraph
#print axioms Kreps.GeneralEquilibrium.debreuProductMap
#print axioms Kreps.GeneralEquilibrium.proposition_14_11
#print axioms Kreps.GeneralEquilibrium.priceUpdateWeights
#print axioms Kreps.GeneralEquilibrium.brouwerPriceUpdate
#print axioms Kreps.GeneralEquilibrium.priceUpdateWeights_eq
#print axioms Kreps.GeneralEquilibrium.priceUpdateWeights_sum_ge_one
#print axioms Kreps.GeneralEquilibrium.brouwerPriceUpdate_mapsTo
#print axioms Kreps.GeneralEquilibrium.brouwerPriceUpdate_continuous
#print axioms Kreps.GeneralEquilibrium.nonpositive_of_positivePart_value_nonpositive
#print axioms Kreps.GeneralEquilibrium.brouwerPriceUpdate_fixedPoint
#print axioms Kreps.GeneralEquilibrium.problem_14_8
#print axioms Kreps.GeneralEquilibrium.brouwerPriceUpdate_zero
#print axioms Kreps.GeneralEquilibrium.linearBudget
#print axioms Kreps.GeneralEquilibrium.linearBudget_convex
#print axioms Kreps.GeneralEquilibrium.linearBudget_closedGraph
#print axioms Kreps.GeneralEquilibrium.linearBudget_companion
#print axioms Kreps.GeneralEquilibrium.interior_endowment_strictly_affordable
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.mk
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.consumption_compact
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.consumption_convex
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.endowment_interior
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.utility_continuous
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.utility_quasiconcave
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.production_compact
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.production_convex
#print axioms Kreps.GeneralEquilibrium.BoundedEconomyHyp.production_zero
#print axioms Kreps.GeneralEquilibrium.boundedProfit
#print axioms Kreps.GeneralEquilibrium.boundedProfit_attained
#print axioms Kreps.GeneralEquilibrium.boundedProfit_eq_of_max
#print axioms Kreps.GeneralEquilibrium.boundedProfit_nonnegative
#print axioms Kreps.GeneralEquilibrium.boundedProfit_continuous
#print axioms Kreps.GeneralEquilibrium.boundedWealth
#print axioms Kreps.GeneralEquilibrium.boundedWealth_continuous
#print axioms Kreps.GeneralEquilibrium.endowment_value_le_boundedWealth
#print axioms Kreps.GeneralEquilibrium.boundedWealth_strictly_affordable
#print axioms Kreps.GeneralEquilibrium.EconomyPlayer
#print axioms Kreps.GeneralEquilibrium.boundedActions
#print axioms Kreps.GeneralEquilibrium.gameConsumption
#print axioms Kreps.GeneralEquilibrium.gameProduction
#print axioms Kreps.GeneralEquilibrium.boundedConstraints
#print axioms Kreps.GeneralEquilibrium.boundedPayoff
#print axioms Kreps.GeneralEquilibrium.dotProduct_quasiconcave
#print axioms Kreps.GeneralEquilibrium.boundedGame_nash_exists
#print axioms Kreps.GeneralEquilibrium.boundedGame_wealth_eq
#print axioms Kreps.GeneralEquilibrium.boundedGame_isWalrasian
#print axioms Kreps.GeneralEquilibrium.proposition_14_9
#print axioms Kreps.GeneralEquilibrium.lossActionEconomy
#print axioms Kreps.GeneralEquilibrium.lossActionEconomy_hyp
#print axioms Kreps.GeneralEquilibrium.lossActionEconomy_equilibrium
#print axioms Kreps.GeneralEquilibrium.lossAction_feasible
#print axioms Kreps.GeneralEquilibrium.lossAction_maximizedProfit
#print axioms Kreps.GeneralEquilibrium.lossAction_original_wealth_one
#print axioms Kreps.GeneralEquilibrium.lossAction_original_budget_nonempty
#print axioms Kreps.GeneralEquilibrium.problem_14_7_current_profit_budget_empty
#print axioms Kreps.GeneralEquilibrium.trimmedPrice
#print axioms Kreps.GeneralEquilibrium.trimmedPrice_mem
#print axioms Kreps.GeneralEquilibrium.trimmedPrice_value
#print axioms Kreps.GeneralEquilibrium.excessDemand_upper_of_price_floor
#print axioms Kreps.GeneralEquilibrium.trimmedProductMap
#print axioms Kreps.GeneralEquilibrium.trimmed_excessDemand_fixedPoint
#print axioms Kreps.GeneralEquilibrium.trimmed_fixedPoint_bound
#print axioms Kreps.GeneralEquilibrium.euclideanBundleNorm
#print axioms Kreps.GeneralEquilibrium.euclideanBundleNorm_continuous
#print axioms Kreps.GeneralEquilibrium.coordinate_abs_le_euclideanBundleNorm
#print axioms Kreps.GeneralEquilibrium.ExcessDemandBoundaryDivergence
#print axioms Kreps.GeneralEquilibrium.proposition_14_12
#print axioms Kreps.GeneralEquilibrium.continuousOn_singleton_upper
#print axioms Kreps.GeneralEquilibrium.interior_excessDemand_function_exists
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand
#print axioms Kreps.GeneralEquilibrium.uniformPrice_mem
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand_continuous
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand_walras
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand_lower
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand_boundary
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand_zero_iff
#print axioms Kreps.GeneralEquilibrium.ratioExcessDemand_existence
#print axioms Kreps.GeneralEquilibrium.zeroPriceSupport
#print axioms Kreps.GeneralEquilibrium.boundaryPriceMap
#print axioms Kreps.GeneralEquilibrium.boundaryPriceMap_subset
#print axioms Kreps.GeneralEquilibrium.zeroPriceSupport_convex
#print axioms Kreps.GeneralEquilibrium.zeroPriceSupport_nonempty
#print axioms Kreps.GeneralEquilibrium.boundaryPriceMap_nonempty
#print axioms Kreps.GeneralEquilibrium.boundaryPriceMap_convex
#print axioms Kreps.GeneralEquilibrium.excessDemand_coordinate_bound
#print axioms Kreps.GeneralEquilibrium.boundaryPriceMap_upper
#print axioms Kreps.GeneralEquilibrium.boundaryPriceMap_fixedPoint
#print axioms Kreps.GeneralEquilibrium.problem_14_9
#print axioms Kreps.GeneralEquilibrium.secondGoodEconomy
#print axioms Kreps.GeneralEquilibrium.secondGood_utility_continuous
#print axioms Kreps.GeneralEquilibrium.secondGood_desirable
#print axioms Kreps.GeneralEquilibrium.secondGood_equilibrium_price_conditions
#print axioms Kreps.GeneralEquilibrium.freeGoodEndowment
#print axioms Kreps.GeneralEquilibrium.freeGoodEndowment_nonneg
#print axioms Kreps.GeneralEquilibrium.secondGood_equilibrium
#print axioms Kreps.GeneralEquilibrium.boundaryEquilibriumPrices
#print axioms Kreps.GeneralEquilibrium.boundaryEquilibriumPrices_mem
#print axioms Kreps.GeneralEquilibrium.boundaryEquilibriumPrices_equilibrium
#print axioms Kreps.GeneralEquilibrium.boundaryEquilibriumPrices_limit
#print axioms Kreps.GeneralEquilibrium.proposition_14_14_normalized_counterexample
#print axioms Kreps.GeneralEquilibrium.budgetSequence_companion
#print axioms Kreps.GeneralEquilibrium.withEndowment
#print axioms Kreps.GeneralEquilibrium.wealth_endowment_tendsto
#print axioms Kreps.GeneralEquilibrium.equilibrium_limit_of_strict_budget
#print axioms Kreps.GeneralEquilibrium.proposition_14_14_positive_wealth
#print axioms Kreps.GeneralEquilibrium.proposition_14_14_positive_endowments
#print axioms Kreps.GeneralEquilibrium.excessDemand_zero_set_closed
#print axioms Kreps.GeneralEquilibrium.SemiStrictImprovement
#print axioms Kreps.GeneralEquilibrium.exists_small_mixture
#print axioms Kreps.GeneralEquilibrium.maximizer_untruncate
#print axioms Kreps.GeneralEquilibrium.linearPayoff_semistrict
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.mk
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.consumption_closed
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.consumption_convex
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.consumption_nonneg
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.endowment_interior
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.utility_continuous
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.utility_quasiconcave
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.utility_semistrict
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.production_closed
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.production_convex
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.production_zero
#print axioms Kreps.GeneralEquilibrium.ResourceBoundedEconomyHyp.resource_bound
#print axioms Kreps.GeneralEquilibrium.coordinateNorm_le_euclideanBundleNorm
#print axioms Kreps.GeneralEquilibrium.household_norm_le_resources
#print axioms Kreps.GeneralEquilibrium.truncatedEconomy
#print axioms Kreps.GeneralEquilibrium.truncatedEconomy_bounded
#print axioms Kreps.GeneralEquilibrium.proposition_14_10_closed_consumption
#print axioms Kreps.GeneralEquilibrium.pureExchange_resource_bound
#print axioms Kreps.GeneralEquilibrium.proposition_14_10_pure_exchange
#print axioms Kreps.GeneralEquilibrium.strictPositiveBundles
#print axioms Kreps.GeneralEquilibrium.strictPositiveBundles_open
#print axioms Kreps.GeneralEquilibrium.strictPositiveBundles_convex
#print axioms Kreps.GeneralEquilibrium.strictExchangeEconomy
#print axioms Kreps.GeneralEquilibrium.strictExchange_desirable
#print axioms Kreps.GeneralEquilibrium.strictExchange_literal_assumptions
#print axioms Kreps.GeneralEquilibrium.proposition_14_10_open_consumption_counterexample
#print axioms Kreps.GeneralEquilibrium.oneGood_resourceBoundedHyp
#print axioms Kreps.GeneralEquilibrium.oneGood_resourceBounded_equilibrium
#print axioms Kreps.GeneralEquilibrium.constantReturns_equilibrium_profit_zero
#print axioms Kreps.GeneralEquilibrium.positiveConstantReturns_equilibrium_profit_zero
#print axioms Kreps.GeneralEquilibrium.conversionRay
#print axioms Kreps.GeneralEquilibrium.conversionRay_closed
#print axioms Kreps.GeneralEquilibrium.conversionRay_convex
#print axioms Kreps.GeneralEquilibrium.conversionRay_scale
#print axioms Kreps.GeneralEquilibrium.conversionRay_zero
#print axioms Kreps.GeneralEquilibrium.reciprocalTechnology
#print axioms Kreps.GeneralEquilibrium.reciprocalTechnology_properties
#print axioms Kreps.GeneralEquilibrium.reciprocalPlans
#print axioms Kreps.GeneralEquilibrium.reciprocalPlans_feasible
#print axioms Kreps.GeneralEquilibrium.reciprocalPlans_aggregate
#print axioms Kreps.GeneralEquilibrium.reciprocalTechnology_no_resource_bound
#print axioms Kreps.GeneralEquilibrium.perpetualMotion_11_tenths
#print axioms Kreps.GeneralEquilibrium.perpetualMotion_one_for_one
#print axioms Kreps.GeneralEquilibrium.RationalBracketing
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.mk
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lower
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.upper
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lower_zero
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.upper_zero
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lower_strictMono
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.upper_strictAnti
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lower_lt
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lt_upper
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lower_tendsto
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.upper_tendsto
#print axioms Kreps.GeneralEquilibrium.rationalBracketing_exists
#print axioms Kreps.GeneralEquilibrium.RationalUnitInterval
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.mem_interval
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.exists_lower_above
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.exists_upper_below
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextLower
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextUpper
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.lt_nextLower
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextUpper_lt
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextLower_bracket
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextUpper_bracket
#print axioms Kreps.GeneralEquilibrium.irrational_above_of_not_below
#print axioms Kreps.GeneralEquilibrium.irrationalStep
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextLower_mono
#print axioms Kreps.GeneralEquilibrium.RationalBracketing.nextUpper_mono
#print axioms Kreps.GeneralEquilibrium.irrationalStep_monotone
#print axioms Kreps.GeneralEquilibrium.irrationalStep_no_fixedPoint
#print axioms Kreps.GeneralEquilibrium.strictIrrationalStep
#print axioms Kreps.GeneralEquilibrium.strictIrrationalStep_strictMono
#print axioms Kreps.GeneralEquilibrium.strictIrrationalStep_no_fixedPoint
#print axioms Kreps.GeneralEquilibrium.rationalIntervalCut
#print axioms Kreps.GeneralEquilibrium.rationalIntervalCut_nonempty
#print axioms Kreps.GeneralEquilibrium.rationalIntervalCut_no_lub
#print axioms Kreps.GeneralEquilibrium.pi_quarter_properties
#print axioms Kreps.GeneralEquilibrium.piQuarterBracketing
#print axioms Kreps.GeneralEquilibrium.piQuarterStep
#print axioms Kreps.GeneralEquilibrium.piQuarterStep_properties
#print axioms Kreps.GeneralEquilibrium.piQuarterCut_no_supremum
#print axioms Kreps.GeneralEquilibrium.piQuarter_strict_modification
#print axioms Kreps.GeneralEquilibrium.brouwer_from_singleton_kakutani
#print axioms Kreps.GeneralEquilibrium.brouwer_subtype_from_kakutani
#print axioms Kreps.GeneralEquilibrium.rayQuadraticA
#print axioms Kreps.GeneralEquilibrium.rayQuadraticB
#print axioms Kreps.GeneralEquilibrium.rayQuadraticC
#print axioms Kreps.GeneralEquilibrium.rayDiscriminant
#print axioms Kreps.GeneralEquilibrium.rayExtensionParameter
#print axioms Kreps.GeneralEquilibrium.ballRayEndpoint
#print axioms Kreps.GeneralEquilibrium.rayQuadraticA_pos
#print axioms Kreps.GeneralEquilibrium.rayQuadratic_identity
#print axioms Kreps.GeneralEquilibrium.rayDiscriminant_bounds
#print axioms Kreps.GeneralEquilibrium.rayExtensionParameter_nonneg
#print axioms Kreps.GeneralEquilibrium.ballRayEndpoint_on_ray
#print axioms Kreps.GeneralEquilibrium.ballRayEndpoint_norm
#print axioms Kreps.GeneralEquilibrium.ballRayEndpoint_boundary
#print axioms Kreps.GeneralEquilibrium.ballRayEndpoint_continuous
#print axioms Kreps.GeneralEquilibrium.no_continuous_ball_retraction
#print axioms Kreps.GeneralEquilibrium.figure_A8_1
#print axioms Kreps.GeneralEquilibrium.ExchangeEfficient
#print axioms Kreps.GeneralEquilibrium.ExchangeCoalitionFeasible
#print axioms Kreps.GeneralEquilibrium.ExchangeCore
#print axioms Kreps.GeneralEquilibrium.exchangeCore_efficient
#print axioms Kreps.GeneralEquilibrium.specialGoodsEconomy
#print axioms Kreps.GeneralEquilibrium.specialGoodsAllocation
#print axioms Kreps.GeneralEquilibrium.specialGoodsBoxAllocation
#print axioms Kreps.GeneralEquilibrium.specialGoods_box
#print axioms Kreps.GeneralEquilibrium.specialGoods_box_utilities
#print axioms Kreps.GeneralEquilibrium.specialGoods_feasible
#print axioms Kreps.GeneralEquilibrium.specialGoods_feasible_bound
#print axioms Kreps.GeneralEquilibrium.specialGoods_allocation_of_diagonal
#print axioms Kreps.GeneralEquilibrium.specialGoods_efficient_iff
#print axioms Kreps.GeneralEquilibrium.specialGoods_coalition_bound
#print axioms Kreps.GeneralEquilibrium.problem_14_1b_core
#print axioms Kreps.GeneralEquilibrium.specialGoods_desirable
#print axioms Kreps.GeneralEquilibrium.specialGoods_prices_positive
#print axioms Kreps.GeneralEquilibrium.specialGoods_demand_value
#print axioms Kreps.GeneralEquilibrium.specialGoods_prices_equal
#print axioms Kreps.GeneralEquilibrium.specialGoods_equilibrium_allocation
#print axioms Kreps.GeneralEquilibrium.problem_14_1b_equilibrium
#print axioms Kreps.GeneralEquilibrium.positiveLogDomain
#print axioms Kreps.GeneralEquilibrium.logExchangeUtility
#print axioms Kreps.GeneralEquilibrium.logExchange_tangent
#print axioms Kreps.GeneralEquilibrium.logExchange_tangent_strict
#print axioms Kreps.GeneralEquilibrium.logExchange_support
#print axioms Kreps.GeneralEquilibrium.logExchange_support_strict
#print axioms Kreps.GeneralEquilibrium.logExchange_desirable
#print axioms Kreps.GeneralEquilibrium.logShareBundle
#print axioms Kreps.GeneralEquilibrium.logShareBundle_positive
#print axioms Kreps.GeneralEquilibrium.logShareBundle_value
#print axioms Kreps.GeneralEquilibrium.logShareBundle_budget
#print axioms Kreps.GeneralEquilibrium.logShareBundle_gradient
#print axioms Kreps.GeneralEquilibrium.logShareBundle_support
#print axioms Kreps.GeneralEquilibrium.logShareBundle_optimal
#print axioms Kreps.GeneralEquilibrium.logShareBundle_unique
#print axioms Kreps.GeneralEquilibrium.aliceBobWeights
#print axioms Kreps.GeneralEquilibrium.aliceBobEndowment
#print axioms Kreps.GeneralEquilibrium.aliceBobWeights_positive
#print axioms Kreps.GeneralEquilibrium.aliceBobWeights_sum
#print axioms Kreps.GeneralEquilibrium.aliceBobEconomy
#print axioms Kreps.GeneralEquilibrium.aliceBobAllocation
#print axioms Kreps.GeneralEquilibrium.aliceBob_prices_positive
#print axioms Kreps.GeneralEquilibrium.aliceBob_wealth_positive
#print axioms Kreps.GeneralEquilibrium.aliceBob_equilibrium_demand
#print axioms Kreps.GeneralEquilibrium.aliceBob_equilibrium_values
#print axioms Kreps.GeneralEquilibrium.aliceBob_equilibrium_price_ratio
#print axioms Kreps.GeneralEquilibrium.aliceBob_equilibrium_allocation
#print axioms Kreps.GeneralEquilibrium.aliceBob_representative_equilibrium
#print axioms Kreps.GeneralEquilibrium.problem_14_2
#print axioms Kreps.GeneralEquilibrium.twoExpUtility
#print axioms Kreps.GeneralEquilibrium.twoExpUtility_continuous
#print axioms Kreps.GeneralEquilibrium.negativeExp_support
#print axioms Kreps.GeneralEquilibrium.twoExpUtility_support
#print axioms Kreps.GeneralEquilibrium.twoExpUtility_strictConcave
#print axioms Kreps.GeneralEquilibrium.twoExpUtility_monotone
#print axioms Kreps.GeneralEquilibrium.twoExpUtility_strictMono
#print axioms Kreps.GeneralEquilibrium.strictConcave_strictPreferenceMix
#print axioms Kreps.GeneralEquilibrium.unitBoxEconomy
#print axioms Kreps.GeneralEquilibrium.unitBoxAllocation
#print axioms Kreps.GeneralEquilibrium.unitBox_feasible_iff
#print axioms Kreps.GeneralEquilibrium.unitBoxAllocation_feasible
#print axioms Kreps.GeneralEquilibrium.unitBox_efficiency_of_welfare
#print axioms Kreps.GeneralEquilibrium.unitBox_efficiency_of_common_support
#print axioms Kreps.GeneralEquilibrium.unitBox_corner_of_support
#print axioms Kreps.GeneralEquilibrium.boundaryOnlyUtility
#print axioms Kreps.GeneralEquilibrium.boundaryOnly_strictConcave
#print axioms Kreps.GeneralEquilibrium.boundaryOnly_strictMono
#print axioms Kreps.GeneralEquilibrium.boundaryOnly_continuous
#print axioms Kreps.GeneralEquilibrium.boundaryOnly_corner_efficient
#print axioms Kreps.GeneralEquilibrium.boundaryExp_swap_gain
#print axioms Kreps.GeneralEquilibrium.boundaryOnly_improvement
#print axioms Kreps.GeneralEquilibrium.boundaryOnly_efficient_boundary
#print axioms Kreps.GeneralEquilibrium.problem_14_1a_boundary
#print axioms Kreps.GeneralEquilibrium.mixedCurvature
#print axioms Kreps.GeneralEquilibrium.mixedCurvature_properties
#print axioms Kreps.GeneralEquilibrium.mixedBoxUtility
#print axioms Kreps.GeneralEquilibrium.mixedBox_strictConcave
#print axioms Kreps.GeneralEquilibrium.mixedBox_strictMono
#print axioms Kreps.GeneralEquilibrium.mixedBox_continuous
#print axioms Kreps.GeneralEquilibrium.mixedGradientA
#print axioms Kreps.GeneralEquilibrium.mixedGradientB
#print axioms Kreps.GeneralEquilibrium.mixed_support_A
#print axioms Kreps.GeneralEquilibrium.mixed_support_B
#print axioms Kreps.GeneralEquilibrium.exp_one_gt_nine_quarters
#print axioms Kreps.GeneralEquilibrium.mixed_corner_gradient_A
#print axioms Kreps.GeneralEquilibrium.mixed_corner_gradient_B
#print axioms Kreps.GeneralEquilibrium.mixedBox_corner_efficient
#print axioms Kreps.GeneralEquilibrium.mixedInteriorCoordinate
#print axioms Kreps.GeneralEquilibrium.mixedInterior_properties
#print axioms Kreps.GeneralEquilibrium.mixedInterior_gradient_A
#print axioms Kreps.GeneralEquilibrium.mixedInterior_gradient_B
#print axioms Kreps.GeneralEquilibrium.mixedBox_interior_efficient
#print axioms Kreps.GeneralEquilibrium.problem_14_1a_mixed
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_continuous
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_nonneg
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_pos
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_zero_first
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_zero_second
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_positive_iff
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_log
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_log_order
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_monotone
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_raise_first
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_raise_second
#print axioms Kreps.GeneralEquilibrium.twoOutputUtility_insatiable
#print axioms Kreps.GeneralEquilibrium.twoOutput_affordable_positive
#print axioms Kreps.GeneralEquilibrium.twoOutput_optimizer_positive
#print axioms Kreps.GeneralEquilibrium.twoOutputDemand
#print axioms Kreps.GeneralEquilibrium.twoOutputDemand_feasible
#print axioms Kreps.GeneralEquilibrium.twoOutputDemand_budget
#print axioms Kreps.GeneralEquilibrium.twoOutput_budget_project
#print axioms Kreps.GeneralEquilibrium.twoOutputDemand_optimal
#print axioms Kreps.GeneralEquilibrium.twoOutputDemand_unique
#print axioms Kreps.GeneralEquilibrium.productionUtilityWeight
#print axioms Kreps.GeneralEquilibrium.productionUtilityWeight_bounds
#print axioms Kreps.GeneralEquilibrium.twoFirmEconomy
#print axioms Kreps.GeneralEquilibrium.ProductiveInputFor
#print axioms Kreps.GeneralEquilibrium.twoFirm_prices_nonnegative
#print axioms Kreps.GeneralEquilibrium.twoFirm_prices_nonzero
#print axioms Kreps.GeneralEquilibrium.twoFirm_input_price_positive
#print axioms Kreps.GeneralEquilibrium.twoFirm_wealth_positive
#print axioms Kreps.GeneralEquilibrium.twoFirm_outputs_positive
#print axioms Kreps.GeneralEquilibrium.twoFirm_output_prices_positive
#print axioms Kreps.GeneralEquilibrium.twoFirm_prices_positive
#print axioms Kreps.GeneralEquilibrium.twoFirm_equilibrium_demand
#print axioms Kreps.GeneralEquilibrium.linearExampleTechnology
#print axioms Kreps.GeneralEquilibrium.linearExample_zero
#print axioms Kreps.GeneralEquilibrium.linearExample_closed
#print axioms Kreps.GeneralEquilibrium.linearExample_constantReturns
#print axioms Kreps.GeneralEquilibrium.linearExample_productive_first
#print axioms Kreps.GeneralEquilibrium.linearExample_productive_second
#print axioms Kreps.GeneralEquilibrium.linearExampleEndowment
#print axioms Kreps.GeneralEquilibrium.linearExampleEndowment_nonnegative
#print axioms Kreps.GeneralEquilibrium.linearExampleEconomy
#print axioms Kreps.GeneralEquilibrium.linearExample_prices
#print axioms Kreps.GeneralEquilibrium.linearExample_profits
#print axioms Kreps.GeneralEquilibrium.linearExample_wealth
#print axioms Kreps.GeneralEquilibrium.linearExample_unit_costs
#print axioms Kreps.GeneralEquilibrium.linearExample_consumer_demand
#print axioms Kreps.GeneralEquilibrium.exact_clearing_of_exhaustion
#print axioms Kreps.GeneralEquilibrium.linearExample_exact_clearing
#print axioms Kreps.GeneralEquilibrium.linearExampleAllocation
#print axioms Kreps.GeneralEquilibrium.linearExampleProduction
#print axioms Kreps.GeneralEquilibrium.linearExample_expenditures
#print axioms Kreps.GeneralEquilibrium.linearExample_firms_active
#print axioms Kreps.GeneralEquilibrium.linearExample_price_equalities
#print axioms Kreps.GeneralEquilibrium.linearExample_price_ray
#print axioms Kreps.GeneralEquilibrium.linearExample_allocation_unique
#print axioms Kreps.GeneralEquilibrium.linearExample_production_unique
#print axioms Kreps.GeneralEquilibrium.linearExampleProduction_feasible
#print axioms Kreps.GeneralEquilibrium.linearExampleProduction_profit
#print axioms Kreps.GeneralEquilibrium.linearExampleProduction_optimal
#print axioms Kreps.GeneralEquilibrium.linearExample_representative_wealth
#print axioms Kreps.GeneralEquilibrium.linearExample_representative_demand
#print axioms Kreps.GeneralEquilibrium.linearExample_representative_clearing
#print axioms Kreps.GeneralEquilibrium.linearExample_representative_equilibrium
#print axioms Kreps.GeneralEquilibrium.linearExample_equilibrium_iff
#print axioms Kreps.GeneralEquilibrium.linearExample_ownership_invariant
#print axioms Kreps.GeneralEquilibrium.problem_14_3
#print axioms Kreps.GeneralEquilibrium.problem_14_4
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleTechnology
#print axioms Kreps.GeneralEquilibrium.nonlinear_second_power
#print axioms Kreps.GeneralEquilibrium.nonnegative_cube_root_cubed
#print axioms Kreps.GeneralEquilibrium.nonnegative_cube_root_cube
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_zero
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_closed
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_productive_first
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_productive_second
#print axioms Kreps.GeneralEquilibrium.cubic_profit_gap
#print axioms Kreps.GeneralEquilibrium.cubic_profit_bound
#print axioms Kreps.GeneralEquilibrium.cubic_profit_eq_iff
#print axioms Kreps.GeneralEquilibrium.quadratic_profit_gap
#print axioms Kreps.GeneralEquilibrium.quadratic_profit_bound
#print axioms Kreps.GeneralEquilibrium.quadratic_profit_eq_iff
#print axioms Kreps.GeneralEquilibrium.cubeRootPlan
#print axioms Kreps.GeneralEquilibrium.squareRootPlan
#print axioms Kreps.GeneralEquilibrium.cubeRootPlan_mem
#print axioms Kreps.GeneralEquilibrium.squareRootPlan_mem
#print axioms Kreps.GeneralEquilibrium.cubeRootPlan_profit
#print axioms Kreps.GeneralEquilibrium.squareRootPlan_profit
#print axioms Kreps.GeneralEquilibrium.cubeRootPlan_optimal
#print axioms Kreps.GeneralEquilibrium.squareRootPlan_optimal
#print axioms Kreps.GeneralEquilibrium.cubeRootPlan_unique
#print axioms Kreps.GeneralEquilibrium.squareRootPlan_unique
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleOwner
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleEconomy
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_prices
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_wealth_positive
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_production
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_wealth
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_consumer_demand
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_exact_clearing
#print axioms Kreps.GeneralEquilibrium.nonlinearFirstInput
#print axioms Kreps.GeneralEquilibrium.nonlinearSecondInput
#print axioms Kreps.GeneralEquilibrium.nonlinear_inputs
#print axioms Kreps.GeneralEquilibrium.nonlinearFirstRoot
#print axioms Kreps.GeneralEquilibrium.nonlinearSecondRoot
#print axioms Kreps.GeneralEquilibrium.nonlinear_roots
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_input_sum
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_first_expenditures
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_inputs_unique
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_roots_unique
#print axioms Kreps.GeneralEquilibrium.nonlinearExamplePrice
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleProduction
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleAllocation
#print axioms Kreps.GeneralEquilibrium.nonlinearExamplePrice_positive
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleProduction_feasible
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleProduction_optimal
#print axioms Kreps.GeneralEquilibrium.nonlinearExampleProduction_profits
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_representative_wealth
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_representative_wealth_positive
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_representative_demand
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_representative_clearing
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_representative_equilibrium
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_price_production_unique
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_allocation_unique
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_equilibrium_iff
#print axioms Kreps.GeneralEquilibrium.problem_14_5
#print axioms Kreps.GeneralEquilibrium.nonlinearExample_ownership_changes_production
#print axioms Kreps.GeneralEquilibrium.edgeworthEconomy
#print axioms Kreps.GeneralEquilibrium.edgeworthTotal
#print axioms Kreps.GeneralEquilibrium.edgeworthAllocation
#print axioms Kreps.GeneralEquilibrium.edgeworth_reflection_involutive
#print axioms Kreps.GeneralEquilibrium.edgeworth_endowment_location
#print axioms Kreps.GeneralEquilibrium.edgeworth_nonnegative_iff
#print axioms Kreps.GeneralEquilibrium.edgeworth_allocation_no_waste
#print axioms Kreps.GeneralEquilibrium.edgeworth_no_waste_iff
#print axioms Kreps.GeneralEquilibrium.edgeworth_feasible_iff
#print axioms Kreps.GeneralEquilibrium.edgeworth_box_feasible
#print axioms Kreps.GeneralEquilibrium.edgeworth_joint_budget_line
#print axioms Kreps.GeneralEquilibrium.edgeworth_reflected_budget
#print axioms Kreps.GeneralEquilibrium.edgeworth_both_budgets
#print axioms Kreps.GeneralEquilibrium.edgeworth_budget_slope
#print axioms Kreps.GeneralEquilibrium.edgeworth_opposite_excess
#print axioms Kreps.GeneralEquilibrium.edgeworth_demand_separation
#print axioms Kreps.GeneralEquilibrium.edgeworth_update_sum
#print axioms Kreps.GeneralEquilibrium.edgeworth_efficient_no_waste
#print axioms Kreps.GeneralEquilibrium.edgeworth_efficient_in_box
#print axioms Kreps.GeneralEquilibrium.edgeworth_core_individually_rational
#print axioms Kreps.GeneralEquilibrium.edgeworth_core_iff
#print axioms Kreps.GeneralEquilibrium.edgeworth_small_disposal
#print axioms Kreps.GeneralEquilibrium.edgeworth_wasteful_improvement
#print axioms Kreps.GeneralEquilibrium.shiftedProductUtility
#print axioms Kreps.GeneralEquilibrium.shiftedProductUtility_continuous
#print axioms Kreps.GeneralEquilibrium.shiftedProductUtility_strictMono
#print axioms Kreps.GeneralEquilibrium.edgeworth_waste_example
#print axioms Kreps.GeneralEquilibrium.positive_directional_improvement
#print axioms Kreps.GeneralEquilibrium.interior_trade_feasible
#print axioms Kreps.GeneralEquilibrium.edgeworth_no_common_improving_direction
#print axioms Kreps.GeneralEquilibrium.two_coordinate_functional
#print axioms Kreps.GeneralEquilibrium.unequal_slopes_common_direction
#print axioms Kreps.GeneralEquilibrium.edgeworth_interior_tangency
#print axioms Kreps.GeneralEquilibrium.edgeworth_weak_preferred_cost
#print axioms Kreps.GeneralEquilibrium.edgeworth_equilibrium_efficient
#print axioms Kreps.GeneralEquilibrium.edgeworth_equilibrium_individually_rational
#print axioms Kreps.GeneralEquilibrium.edgeworth_equilibrium_core
#print axioms Kreps.GeneralEquilibrium.edgeworth_equilibrium_joint_line
#print axioms Kreps.GeneralEquilibrium.interior_optimum_direction_nonpositive
#print axioms Kreps.GeneralEquilibrium.interior_optimum_budget_derivative
#print axioms Kreps.GeneralEquilibrium.interior_optimum_price_slope
#print axioms Kreps.GeneralEquilibrium.edgeworth_equilibrium_price_tangency
#print axioms Kreps.GeneralEquilibrium.Consumer.Complete
#print axioms Kreps.GeneralEquilibrium.Consumer.TransitivePref
#print axioms Kreps.GeneralEquilibrium.Consumer.Rational
#print axioms Kreps.GeneralEquilibrium.Consumer.PrefChoice
#print axioms Kreps.GeneralEquilibrium.Consumer.UtilityPref
#print axioms Kreps.GeneralEquilibrium.Consumer.Represents
#print axioms Kreps.GeneralEquilibrium.Consumer.Strict
#print axioms Kreps.GeneralEquilibrium.Consumer.Indifferent
#print axioms Kreps.GeneralEquilibrium.Consumer.utilityPref_rational
#print axioms Kreps.GeneralEquilibrium.Consumer.NonnegativeOrthant
#print axioms Kreps.GeneralEquilibrium.Consumer.LocallyInsatiable
#print axioms Kreps.GeneralEquilibrium.Consumer.Mix
#print axioms Kreps.GeneralEquilibrium.Consumer.ConvexMenu
#print axioms Kreps.GeneralEquilibrium.Consumer.ConvexPreference
#print axioms Kreps.GeneralEquilibrium.Consumer.StrictlyConvexPreference
#print axioms Kreps.GeneralEquilibrium.Consumer.ConcaveUtility
#print axioms Kreps.GeneralEquilibrium.Consumer.QuasiConcaveUtility
#print axioms Kreps.GeneralEquilibrium.Consumer.StrictlyQuasiConcaveUtility
#print axioms Kreps.GeneralEquilibrium.Consumer.PositivePrices
#print axioms Kreps.GeneralEquilibrium.Consumer.ZeroBundle
#print axioms Kreps.GeneralEquilibrium.Consumer.Expenditure
#print axioms Kreps.GeneralEquilibrium.Consumer.BudgetSet
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_zero
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_nonneg
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_nonempty
#print axioms Kreps.GeneralEquilibrium.Consumer.commodity_expenditure_le
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_coordinate_bound
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_zero
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_continuous
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_isClosed
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_isCompact
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_mix
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_convex
#print axioms Kreps.GeneralEquilibrium.Consumer.ScalePrices
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_scalePrices
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_scale
#print axioms Kreps.GeneralEquilibrium.Consumer.MarshallianDemand
#print axioms Kreps.GeneralEquilibrium.Consumer.mem_marshallianDemand_iff
#print axioms Kreps.GeneralEquilibrium.Consumer.mem_marshallianDemand_iff_isMaxOn
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_1a
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_1b
#print axioms Kreps.GeneralEquilibrium.Consumer.marshallianDemand_zero
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_1c_convex
#print axioms Kreps.GeneralEquilibrium.Consumer.marshallianDemand_subsingleton
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_1c_unique
#print axioms Kreps.GeneralEquilibrium.Consumer.preferenceChoice_exhausts_budget
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_1d
#print axioms Kreps.GeneralEquilibrium.Consumer.SequentialUpper
#print axioms Kreps.GeneralEquilibrium.Consumer.SequentialLower
#print axioms Kreps.GeneralEquilibrium.Consumer.ParametricMaxima
#print axioms Kreps.GeneralEquilibrium.Consumer.parametricMaxima_nonempty
#print axioms Kreps.GeneralEquilibrium.Consumer.parametricMaxima_sequentialUpper
#print axioms Kreps.GeneralEquilibrium.Consumer.sequentialUpper_upperHemicontinuousAt
#print axioms Kreps.GeneralEquilibrium.Consumer.sequentialLower_of_continuous_selections
#print axioms Kreps.GeneralEquilibrium.Consumer.LocalCompactBound
#print axioms Kreps.GeneralEquilibrium.Consumer.ParametricValue
#print axioms Kreps.GeneralEquilibrium.Consumer.parametricValue_eq_of_maximum
#print axioms Kreps.GeneralEquilibrium.Consumer.parametricValue_continuous
#print axioms Kreps.GeneralEquilibrium.Consumer.LocalCompactBound.mono
#print axioms Kreps.GeneralEquilibrium.Consumer.SequentialUpper.isClosed
#print axioms Kreps.GeneralEquilibrium.Consumer.SequentialUpper.isCompact
#print axioms Kreps.GeneralEquilibrium.Consumer.continuous_of_singleton_correspondence
#print axioms Kreps.GeneralEquilibrium.Consumer.SameObjectiveUpperBounds
#print axioms Kreps.GeneralEquilibrium.Consumer.maximum_theorem_auxiliary
#print axioms Kreps.GeneralEquilibrium.Consumer.maximum_theorem
#print axioms Kreps.GeneralEquilibrium.Consumer.sameObjectiveUpperBounds_iff_value_eq
#print axioms Kreps.GeneralEquilibrium.Consumer.PriceIncome
#print axioms Kreps.GeneralEquilibrium.Consumer.ScaleBundle
#print axioms Kreps.GeneralEquilibrium.Consumer.scaleBundle_zero
#print axioms Kreps.GeneralEquilibrium.Consumer.scaleBundle_one
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_scaleBundle
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_pos
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_price_continuous
#print axioms Kreps.GeneralEquilibrium.Consumer.expenditure_joint_continuous
#print axioms Kreps.GeneralEquilibrium.Consumer.BudgetAdjustmentFactor
#print axioms Kreps.GeneralEquilibrium.Consumer.BudgetAdjustment
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetAdjustment_self
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetAdjustment_feasible
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetAdjustment_continuous
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_continuous_selection
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_sequentialLower
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_sequentialUpper
#print axioms Kreps.GeneralEquilibrium.Consumer.budgetSet_localCompactBound
#print axioms Kreps.GeneralEquilibrium.Consumer.IndirectUtility
#print axioms Kreps.GeneralEquilibrium.Consumer.indirectUtility_eq_of_mem
#print axioms Kreps.GeneralEquilibrium.Consumer.indirectUtility_zero
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_3a
#print axioms Kreps.GeneralEquilibrium.Consumer.consumer_maximum_theorem
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_3b
#print axioms Kreps.GeneralEquilibrium.Consumer.marshallianDemand_localCompactBound
#print axioms Kreps.GeneralEquilibrium.Consumer.marshallianDemand_isCompact
#print axioms Kreps.GeneralEquilibrium.Consumer.marshallianDemand_upperHemicontinuous
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_3c
#print axioms Kreps.GeneralEquilibrium.Consumer.proposition_3_3b_unique
#print axioms Kreps.GeneralEquilibrium.Production.StrictlyPositive
#print axioms Kreps.GeneralEquilibrium.Production.duality_abs_dotProduct_le
#print axioms Kreps.GeneralEquilibrium.Production.dot_pos_of_nonneg_ne_zero
#print axioms Kreps.GeneralEquilibrium.Production.normalizedPlan
#print axioms Kreps.GeneralEquilibrium.Production.RecessionProperty
#print axioms Kreps.GeneralEquilibrium.Production.FinitePositiveProfit
#print axioms Kreps.GeneralEquilibrium.Production.nonpos_of_positive_tests
#print axioms Kreps.GeneralEquilibrium.Production.recession_of_finitePositiveProfit
#print axioms Kreps.GeneralEquilibrium.Production.norm_normalizedPlan
#print axioms Kreps.GeneralEquilibrium.Production.finitePositiveProfit_of_recession
#print axioms Kreps.GeneralEquilibrium.Production.recession_iff_finitePositiveProfit
#print axioms Kreps.GeneralEquilibrium.Production.profit
#print axioms Kreps.GeneralEquilibrium.Production.supply
#print axioms Kreps.GeneralEquilibrium.Production.profit_eq_of_supply
#print axioms Kreps.GeneralEquilibrium.Production.positive_prices_open
#print axioms Kreps.GeneralEquilibrium.Production.positive_prices_convex
#print axioms Kreps.GeneralEquilibrium.Production.finite_profit_eventually
#print axioms Kreps.GeneralEquilibrium.Production.profit_convexOn
#print axioms Kreps.GeneralEquilibrium.Production.profit_continuousOn_of_finite
#print axioms Kreps.GeneralEquilibrium.Production.profit_continuousAt_of_locally_finite
#print axioms Kreps.GeneralEquilibrium.Production.ProfitUpperSection
#print axioms Kreps.GeneralEquilibrium.Production.locally_bounded_profit_upper_sections_of_locally_finite
#print axioms Kreps.GeneralEquilibrium.Production.upper_section_compact
#print axioms Kreps.GeneralEquilibrium.Production.supply_nonempty
#print axioms Kreps.GeneralEquilibrium.Production.supply_sequentialUpper
#print axioms Kreps.GeneralEquilibrium.Production.supply_localCompactBound
#print axioms Kreps.GeneralEquilibrium.Production.profit_continuous
#print axioms Kreps.GeneralEquilibrium.Production.supply_convex
#print axioms Kreps.GeneralEquilibrium.Production.supply_homogeneous
#print axioms Kreps.GeneralEquilibrium.Production.profit_homogeneous
#print axioms Kreps.GeneralEquilibrium.sequentialUpper_pi
#print axioms Kreps.GeneralEquilibrium.localCompactBound_pi
#print axioms Kreps.GeneralEquilibrium.localCompactBound_image
#print axioms Kreps.GeneralEquilibrium.sequentialUpper_image
#print axioms Kreps.GeneralEquilibrium.sequentialUpper_parameterGraph
#print axioms Kreps.GeneralEquilibrium.localCompactBound_parameterGraph
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.mk
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.consumption_orthant
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.utility_continuous
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.utility_quasiconcave
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.utility_insatiable
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.production_closed
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.production_convex
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.production_zero
#print axioms Kreps.GeneralEquilibrium.ProductionAggregationHyp.production_recession
#print axioms Kreps.GeneralEquilibrium.profitWealth
#print axioms Kreps.GeneralEquilibrium.householdChoice
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand
#print axioms Kreps.GeneralEquilibrium.profitWealth_eq_wealth
#print axioms Kreps.GeneralEquilibrium.profitWealth_nonneg
#print axioms Kreps.GeneralEquilibrium.householdIncome
#print axioms Kreps.GeneralEquilibrium.householdUtility
#print axioms Kreps.GeneralEquilibrium.householdUtility_continuous
#print axioms Kreps.GeneralEquilibrium.householdChoice_eq_image
#print axioms Kreps.GeneralEquilibrium.householdChoice_nonempty
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_nonempty
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_equilibrium
#print axioms Kreps.GeneralEquilibrium.householdUtility_insatiable
#print axioms Kreps.GeneralEquilibrium.householdChoice_spends
#print axioms Kreps.GeneralEquilibrium.sum_profitWealth
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_walras
#print axioms Kreps.GeneralEquilibrium.householdChoice_convex
#print axioms Kreps.GeneralEquilibrium.profitWealth_continuous
#print axioms Kreps.GeneralEquilibrium.householdIncome_continuous
#print axioms Kreps.GeneralEquilibrium.householdChoice_topology
#print axioms Kreps.GeneralEquilibrium.profitWealth_scale
#print axioms Kreps.GeneralEquilibrium.householdChoice_scale
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_scale
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_convex
#print axioms Kreps.GeneralEquilibrium.optimizingProfiles
#print axioms Kreps.GeneralEquilibrium.profileNetDemand
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_image
#print axioms Kreps.GeneralEquilibrium.optimizingProfiles_topology
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_topology
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_upperHemicontinuous
#print axioms Kreps.GeneralEquilibrium.productionExcessDemand_properties
#print axioms Kreps.GeneralEquilibrium.profitAggregationExample
#print axioms Kreps.GeneralEquilibrium.profitAggregationExample_hyp
#print axioms Kreps.GeneralEquilibrium.profitAggregationExample_supply
#print axioms Kreps.GeneralEquilibrium.profitAggregationExample_profit_wealth
#print axioms Kreps.GeneralEquilibrium.profitAggregationExample_equilibrium
