import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lévy-Ciesielski (Schauder series) construction of Brownian paths on `[0,1]`

Mathlib v4.34 has the predicate `ProbabilityTheory.IsBrownianReal` but no existence theorem. This
module builds continuous paths on `[0,1]` from an i.i.d. standard Gaussian sequence by the
Schauder series `B(t) = Σ_m ξ_m S_m(t)`. It is the first step of the existence of the Brownian
motion used in Strzalecki's Definitions 9.6 and 9.8 (pp. 126, 128).

* `lcTent`, `schauderLevel`, `schauder`: the Schauder functions;
* `schauder_sum_mul`, `tendsto_schauder_sum_mul`: `Σ_m S_m(s) S_m(t) = min s t` on `[0,1]`;
* `gaussSeq`, `gaussSeq_map_sum`, `map_eq_gaussianReal_of_tendsto`: Gaussian sums and limits;
* `levyPath`: the uniform limit, a continuous path for every `ω`.

**Origin.** Copied from the repository LeanMonetaryEconomics, project
`MonetaryEconomics/Cochrane/Monetarism`, file `TidyR7BrownianSchauder.lean`
(copyright and licence as above; the construction on `[0,1]` comes from the repository
LeanDynamicProgramming, project `StochasticStability/LimitTheorems`). Only the namespace, the
docstrings and the selection of declarations differ.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The tent function on `[a, a + h]`: zero outside, slope `±1`, peak `h/2` at the midpoint. -/
def lcTent (a h x : ℝ) : ℝ := max 0 (min (x - a) (a + h - x))

/-- The tent function is nonnegative. -/
lemma lcTent_nonneg (a h x : ℝ) : 0 ≤ lcTent a h x := le_max_left _ _

/-- The tent function on an interval of length `h ≥ 0` is at most `h/2`. -/
lemma lcTent_le (a h x : ℝ) (hh : 0 ≤ h) : lcTent a h x ≤ h / 2 := by
  unfold lcTent
  refine max_le (by linarith) ?_
  rcases le_total (x - a) (a + h - x) with hc | hc
  · rw [min_eq_left hc]; linarith
  · rw [min_eq_right hc]; linarith

/-- The tent function vanishes left of its interval. -/
lemma lcTent_of_le {a h x : ℝ} (hx : x ≤ a) : lcTent a h x = 0 := by
  unfold lcTent
  exact max_eq_left (min_le_of_left_le (by linarith))

/-- The tent function vanishes right of its interval. -/
lemma lcTent_of_ge {a h x : ℝ} (hx : a + h ≤ x) : lcTent a h x = 0 := by
  unfold lcTent
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- On the left half of its interval the tent function is `x - a`. -/
lemma lcTent_of_left {a h x : ℝ} (h1 : a ≤ x) (h2 : x ≤ a + h / 2) : lcTent a h x = x - a := by
  unfold lcTent
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- On the right half of its interval the tent function is `a + h - x`. -/
lemma lcTent_of_right {a h x : ℝ} (h1 : a + h / 2 ≤ x) (h2 : x ≤ a + h) :
    lcTent a h x = a + h - x := by
  unfold lcTent
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Where the tent function is nonzero, `x` lies in the open interval. -/
lemma lcTent_mem_of_ne_zero {a h x : ℝ} (hx : lcTent a h x ≠ 0) : a < x ∧ x < a + h := by
  constructor
  · by_contra hc; exact hx (lcTent_of_le (not_lt.1 hc))
  · by_contra hc; exact hx (lcTent_of_ge (not_lt.1 hc))

/-- The tent function is continuous. -/
lemma continuous_lcTent (a h : ℝ) : Continuous (lcTent a h) := by
  unfold lcTent; fun_prop

/-- One term of the dyadic Brownian-bridge covariance: for `u ≤ v` it is the covariance of the
Brownian bridge on `[a, a + h]` at the times `u, v` (and zero unless both lie in the interval). -/
noncomputable def lcBridgeTerm (a h u v : ℝ) : ℝ := max 0 (u - a) * max 0 (a + h - v) / h

/-- The bridge term is nonnegative. -/
lemma lcBridgeTerm_nonneg (a h u v : ℝ) (hh : 0 ≤ h) : 0 ≤ lcBridgeTerm a h u v := by
  unfold lcBridgeTerm
  exact div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) hh

/-- The bridge covariance on `[a, a + h]` splits into the two bridge covariances on the halves
plus the product of the tent functions: the dyadic refinement step. -/
lemma lcBridgeTerm_split {a h u v : ℝ} (hh : 0 < h) (huv : u ≤ v) :
    lcBridgeTerm a h u v - lcBridgeTerm a (h / 2) u v - lcBridgeTerm (a + h / 2) (h / 2) u v
      = lcTent a h u * lcTent a h v / h := by
  unfold lcBridgeTerm
  rcases le_total u a with hu | hu
  · rw [max_eq_left (by linarith : u - a ≤ 0), max_eq_left (by linarith : u - (a + h / 2) ≤ 0),
      lcTent_of_le hu]
    ring
  rcases le_total (a + h) v with hv | hv
  · rw [max_eq_left (by linarith : a + h - v ≤ 0), max_eq_left (by linarith : a + h / 2 - v ≤ 0),
      max_eq_left (by linarith : a + h / 2 + h / 2 - v ≤ 0), lcTent_of_ge hv]
    ring
  rcases le_total v (a + h / 2) with hv2 | hv2
  · rw [max_eq_right (by linarith : 0 ≤ u - a), max_eq_left (by linarith : u - (a + h / 2) ≤ 0),
      max_eq_right (by linarith : 0 ≤ a + h - v), max_eq_right (by linarith : 0 ≤ a + h / 2 - v),
      lcTent_of_left hu (by linarith), lcTent_of_left (by linarith) hv2]
    field_simp
    ring
  rcases le_total u (a + h / 2) with hu2 | hu2
  · rw [max_eq_right (by linarith : 0 ≤ u - a), max_eq_left (by linarith : u - (a + h / 2) ≤ 0),
      max_eq_right (by linarith : 0 ≤ a + h - v), max_eq_left (by linarith : a + h / 2 - v ≤ 0),
      lcTent_of_left hu hu2, lcTent_of_right hv2 hv]
    field_simp
    ring
  · rw [max_eq_right (by linarith : 0 ≤ u - a), max_eq_right (by linarith : 0 ≤ u - (a + h / 2)),
      max_eq_right (by linarith : 0 ≤ a + h - v), max_eq_left (by linarith : a + h / 2 - v ≤ 0),
      max_eq_right (by linarith : 0 ≤ a + h / 2 + h / 2 - v),
      lcTent_of_right hu2 (by linarith), lcTent_of_right hv2 hv]
    field_simp
    ring

/-- A sum of terms bounded by `B ≥ 0`, at most one of which is nonzero, is at most `B`. -/
lemma lc_sum_le_of_atMostOne {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, f i ≤ B) (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i ∈ s, f i ≤ B := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by
      by_contra hc; exact hji (huniq j hj i hi hc hfi))]
    exact hf i hi
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact hB

/-- Splitting a sum over `Finset.range (2n)` into even and odd terms. -/
lemma lc_sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- Two dyadic intervals `(k h, (k+1) h)` containing ordered points `u ≤ v` coincide. -/
lemma lc_dyadic_unique {h u v : ℝ} (hh : 0 < h) (huv : u ≤ v) {i j : ℕ}
    (hi1 : (i : ℝ) * h < u) (hi2 : v < (i : ℝ) * h + h)
    (hj1 : (j : ℝ) * h < u) (hj2 : v < (j : ℝ) * h + h) : i = j := by
  have h1 : (i : ℝ) < j + 1 := by
    by_contra hc; push Not at hc; nlinarith
  have h2 : (j : ℝ) < i + 1 := by
    by_contra hc; push Not at hc; nlinarith
  have h1' : i < j + 1 := by exact_mod_cast h1
  have h2' : j < i + 1 := by exact_mod_cast h2
  omega

/-- The Schauder function of level `n` and position `k < 2ⁿ`: `2^{n/2}` times the tent on the
dyadic interval `[k/2ⁿ, (k+1)/2ⁿ]`; its peak is `2^{-n/2}/2`. -/
noncomputable def schauderLevel (n k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 ^ n) * lcTent (k / 2 ^ n) (1 / 2 ^ n) x

/-- The Schauder functions in one sequence: `schauder 0 x = x`, and for `m = 2ⁿ + k` with
`k < 2ⁿ`, `schauder m = schauderLevel n k`. -/
noncomputable def schauder (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then x else schauderLevel (Nat.log 2 m) (m - 2 ^ Nat.log 2 m) x

/-- The zeroth Schauder function is the identity, `schauder 0 x = x`. -/
lemma schauder_zero_apply (x : ℝ) : schauder 0 x = x := by simp [schauder]

/-- Re-indexing: `schauder (2^N + k) = schauderLevel N k` for `k < 2^N`. -/
lemma schauder_two_pow_add {N k : ℕ} (hk : k < 2 ^ N) :
    schauder (2 ^ N + k) = schauderLevel N k := by
  have hlog : Nat.log 2 (2 ^ N + k) = N :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  funext x
  have hne : 2 ^ N + k ≠ 0 := by positivity
  simp only [schauder, hne, ite_false, hlog, Nat.add_sub_cancel_left]

/-- The Schauder functions of positive level are nonnegative. -/
lemma schauderLevel_nonneg (n k : ℕ) (x : ℝ) : 0 ≤ schauderLevel n k x :=
  mul_nonneg (Real.sqrt_nonneg _) (lcTent_nonneg _ _ _)

/-- Every Schauder function is continuous. -/
lemma continuous_schauder (m : ℕ) : Continuous (schauder m) := by
  unfold schauder
  split_ifs
  · exact continuous_id
  · unfold schauderLevel
    exact continuous_const.mul (continuous_lcTent _ _)

/-- The level-`N` dyadic Brownian-bridge covariance. -/
noncomputable def lcBridge (N : ℕ) (s t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ N), lcBridgeTerm (k / 2 ^ N) (1 / 2 ^ N) (min s t) (max s t)

/-- A product of two tent values only depends on the unordered pair of points. -/
lemma lcTent_mul_comm_minmax (a h s t : ℝ) :
    lcTent a h s * lcTent a h t = lcTent a h (min s t) * lcTent a h (max s t) := by
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst, max_eq_right hst]
  · rw [min_eq_right hst, max_eq_left hst, mul_comm]

/-- One dyadic level of the Schauder product series is the drop of the bridge covariance. -/
lemma schauderLevel_sum_mul (N : ℕ) (s t : ℝ) :
    ∑ k ∈ Finset.range (2 ^ N), schauderLevel N k s * schauderLevel N k t
      = lcBridge N s t - lcBridge (N + 1) s t := by
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  unfold lcBridge
  rw [show 2 ^ (N + 1) = 2 * 2 ^ N by ring, lc_sum_range_two_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ((2 * k : ℕ) : ℝ) / 2 ^ (N + 1) = k / 2 ^ N := by
    push_cast; rw [pow_succ]; field_simp
  have e2 : ((2 * k + 1 : ℕ) : ℝ) / 2 ^ (N + 1) = k / 2 ^ N + 1 / 2 ^ N / 2 := by
    push_cast; rw [pow_succ]; field_simp
  have e3 : (1 : ℝ) / 2 ^ (N + 1) = 1 / 2 ^ N / 2 := by rw [pow_succ]; field_simp
  rw [e1, e2, e3, sub_add_eq_sub_sub,
    lcBridgeTerm_split (by positivity) (min_le_max), ← lcTent_mul_comm_minmax]
  unfold schauderLevel
  have hs : Real.sqrt (2 ^ N) * Real.sqrt (2 ^ N) = 2 ^ N := Real.mul_self_sqrt h2.le
  field_simp
  linear_combination (lcTent (k / 2 ^ N) (1 / 2 ^ N) s * lcTent (k / 2 ^ N) (1 / 2 ^ N) t) * hs

/-- **Schauder product series, partial sums.** For `s, t ∈ [0,1]`, the sum of
`schauder m s * schauder m t` over `m < 2^N` (levels `< N`) equals `min s t` minus the level-`N`
bridge covariance. -/
theorem schauder_sum_mul (N : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m ∈ Finset.range (2 ^ N), schauder m s * schauder m t = min s t - lcBridge N s t := by
  induction N with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, schauder_zero_apply, lcBridge, Nat.cast_zero,
      div_one, lcBridgeTerm, zero_add, sub_zero]
    rw [max_eq_right (le_min hs.1 ht.1), max_eq_right (by
      have := max_le hs.2 ht.2; linarith)]
    have := min_mul_max s t
    linarith
  | succ N ih =>
    rw [show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by ring, Finset.sum_range_add, ih]
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [schauder_two_pow_add (Finset.mem_range.1 hk)]), schauderLevel_sum_mul]
    ring

/-- The bridge term on an interval of length `h > 0` is at most `h`. -/
lemma lcBridgeTerm_le {a h u v : ℝ} (hh : 0 < h) (huv : u ≤ v) : lcBridgeTerm a h u v ≤ h := by
  unfold lcBridgeTerm
  rcases le_total u a with hu | hu
  · rw [max_eq_left (by linarith : u - a ≤ 0)]; simp [hh.le]
  rcases le_total (a + h) v with hv | hv
  · rw [max_eq_left (by linarith : a + h - v ≤ 0)]; simp [hh.le]
  rw [max_eq_right (by linarith : 0 ≤ u - a), max_eq_right (by linarith : 0 ≤ a + h - v),
    div_le_iff₀ hh]
  nlinarith

/-- A nonzero bridge term forces `a < u` and `v < a + h`. -/
lemma lcBridgeTerm_mem_of_ne_zero {a h u v : ℝ} (hne : lcBridgeTerm a h u v ≠ 0) :
    a < u ∧ v < a + h := by
  unfold lcBridgeTerm at hne
  constructor
  · by_contra hc; push Not at hc
    exact hne (by rw [max_eq_left (by linarith : u - a ≤ 0)]; simp)
  · by_contra hc; push Not at hc
    exact hne (by rw [max_eq_left (by linarith : a + h - v ≤ 0)]; simp)

/-- The bridge covariance is nonnegative. -/
lemma lcBridge_nonneg (N : ℕ) (s t : ℝ) : 0 ≤ lcBridge N s t :=
  Finset.sum_nonneg fun _ _ => lcBridgeTerm_nonneg _ _ _ _ (by positivity)

/-- The level-`N` bridge covariance is at most `2^{-N}` (only one dyadic interval contributes). -/
lemma lcBridge_le (N : ℕ) (s t : ℝ) : lcBridge N s t ≤ 1 / 2 ^ N := by
  have hh : (0 : ℝ) < 1 / 2 ^ N := by positivity
  refine lc_sum_le_of_atMostOne _ _ hh.le (fun k _ => lcBridgeTerm_le hh min_le_max) ?_
  intro i _ j _ hi hj
  obtain ⟨hi1, hi2⟩ := lcBridgeTerm_mem_of_ne_zero hi
  obtain ⟨hj1, hj2⟩ := lcBridgeTerm_mem_of_ne_zero hj
  refine lc_dyadic_unique hh min_le_max (u := min s t) (v := max s t) ?_ ?_ ?_ ?_ <;>
    · rwa [mul_one_div]

/-- **Schauder product series** (Lévy–Ciesielski covariance identity): for `s, t ∈ [0,1]`,
`Σ_m schauder m s * schauder m t = min s t`, as the limit of the partial sums over complete
dyadic levels. -/
theorem tendsto_schauder_sum_mul {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => ∑ m ∈ Finset.range (2 ^ N), schauder m s * schauder m t) atTop
      (𝓝 (min s t)) := by
  simp_rw [schauder_sum_mul _ hs ht]
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / 2 ^ N) atTop (𝓝 0) := by
    simp_rw [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hb : Tendsto (fun N => lcBridge N s t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun N => lcBridge_nonneg N s t) (fun N => lcBridge_le N s t)
  simpa using (tendsto_const_nhds (x := min s t)).sub hb

/-! ### The i.i.d. Gaussian sequence -/

/-- The law of an i.i.d. sequence of standard Gaussians: the product measure on `ℕ → ℝ`. -/
noncomputable def gaussSeq : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ => gaussianReal 0 1)

/-- `gaussSeq` is a probability measure. -/
lemma isProbabilityMeasure_gaussSeq : IsProbabilityMeasure gaussSeq := by
  unfold gaussSeq; infer_instance

/-- Each coordinate of the Gaussian sequence is standard Gaussian. -/
lemma hasLaw_gaussSeq_coord (j : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω j) (gaussianReal 0 1) gaussSeq :=
  (measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 1) j).hasLaw

/-- The scaled coordinates `a m * ω m` are independent under `gaussSeq`. -/
lemma iIndepFun_gaussSeq_mul (a : ℕ → ℝ) :
    iIndepFun (fun m (ω : ℕ → ℝ) => a m * ω m) gaussSeq :=
  iIndepFun_infinitePi (P := fun _ => gaussianReal 0 1) (X := fun m (x : ℝ) => a m * x)
    (fun _ => measurable_const.mul measurable_id)

/-- **Finite Gaussian sums.** `Σ_{m<M} a m ξ_m` for i.i.d. standard Gaussians `ξ` is centred
Gaussian with variance `Σ_{m<M} (a m)²`. -/
theorem gaussSeq_map_sum (a : ℕ → ℝ) (M : ℕ) :
    gaussSeq.map (fun ω => ∑ m ∈ Finset.range M, a m * ω m)
      = gaussianReal 0 (∑ m ∈ Finset.range M, a m ^ 2).toNNReal := by
  have := isProbabilityMeasure_gaussSeq
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ M ih =>
    have hfun : (fun ω : ℕ → ℝ => ∑ m ∈ Finset.range (M + 1), a m * ω m)
        = (fun ω => ∑ m ∈ Finset.range M, a m * ω m) + (fun ω => a M * ω M) := by
      funext ω; simp [Finset.sum_range_succ]
    have hind : IndepFun (fun ω : ℕ → ℝ => ∑ m ∈ Finset.range M, a m * ω m) (fun ω => a M * ω M)
        gaussSeq := by
      have h := (iIndepFun_gaussSeq_mul a).indepFun_finsetSum_of_notMem
        (fun m => measurable_const.mul (measurable_pi_apply m)) (s := Finset.range M) (i := M)
        (by simp)
      have he : (∑ j ∈ Finset.range M, fun ω : ℕ → ℝ => a j * ω j)
          = fun ω => ∑ m ∈ Finset.range M, a m * ω m := by
        funext ω; simp [Finset.sum_apply]
      rwa [he] at h
    have hX : HasLaw (fun ω : ℕ → ℝ => ∑ m ∈ Finset.range M, a m * ω m)
        (gaussianReal 0 (∑ m ∈ Finset.range M, a m ^ 2).toNNReal) gaussSeq :=
      ⟨(Finset.measurable_sum _ fun m _ =>
        measurable_const.mul (measurable_pi_apply m)).aemeasurable, ih⟩
    have hY := gaussianReal_const_mul (hasLaw_gaussSeq_coord M) (a M)
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind hX hY]
    congr 1
    · ring
    · rw [Finset.sum_range_succ, Real.toNNReal_add
        (Finset.sum_nonneg fun m _ => sq_nonneg (a m)) (sq_nonneg _)]
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg (a M))]

/-- **Limits of centred Gaussians.** If `Xₙ → Y` almost surely, each `Xₙ` is centred Gaussian with
variance `vₙ`, and `vₙ → w`, then `Y` is centred Gaussian with variance `w` (by characteristic
functions and dominated convergence). -/
theorem map_eq_gaussianReal_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ≥0} {w : ℝ≥0}
    (hX : ∀ n, AEMeasurable (X n) P) (hlaw : ∀ n, P.map (X n) = gaussianReal 0 (v n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hv : Tendsto v atTop (𝓝 w)) : P.map Y = gaussianReal 0 w := by
  have hY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae' hX hlim
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have hce : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I) := by fun_prop
  have h1 : Tendsto (fun n => charFun (P.map (X n)) u) atTop (𝓝 (charFun (P.map Y) u)) := by
    simp_rw [charFun_apply_real]
    rw [integral_map hY (by fun_prop)]
    simp_rw [fun n => integral_map (hX n) (f := fun x : ℝ => Complex.exp (u * x * Complex.I))
      (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact hce.comp_aestronglyMeasurable (hX n).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => le_of_eq ?_
      rw [show (u : ℂ) * (X n ω : ℂ) * Complex.I = ((u * X n ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    · filter_upwards [hlim] with ω hω
      exact (hce.tendsto _).comp hω
  have h2 : Tendsto (fun n => charFun (P.map (X n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 w) u)) := by
    simp_rw [hlaw, charFun_gaussianReal]
    have hc : Continuous fun r : ℝ => Complex.exp (u * 0 * Complex.I - r * u ^ 2 / 2) := by
      fun_prop
    exact (hc.tendsto _).comp (NNReal.continuous_coe.tendsto _ |>.comp hv)
  exact tendsto_nhds_unique h1 h2

/-! ### Uniform convergence of the series -/

/-- The Schauder functions as continuous functions on `[0,1]`. -/
noncomputable def schauderC (m : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => schauder m t, (continuous_schauder m).comp continuous_subtype_val⟩

/-- The Lévy–Ciesielski partial sum over the dyadic levels `< N`:
`Σ_{m<2^N} ω m • schauderC m`. -/
noncomputable def lcPartial (N : ℕ) (ω : ℕ → ℝ) : C(unitInterval, ℝ) :=
  ∑ m ∈ Finset.range (2 ^ N), ω m • schauderC m

/-- Evaluation of a partial sum. -/
lemma lcPartial_apply (N : ℕ) (ω : ℕ → ℝ) (t : unitInterval) :
    lcPartial N ω t = ∑ m ∈ Finset.range (2 ^ N), ω m * schauder m t := by
  simp [lcPartial, schauderC]

/-- Each partial sum is continuous in the coefficient sequence (product topology). -/
lemma continuous_lcPartial (N : ℕ) : Continuous (lcPartial N) := by
  unfold lcPartial
  exact continuous_finsetSum _ fun m _ => (continuous_apply m).smul continuous_const

/-- The weight bounding the sup norm of the level-`n` block: with `c = (6/5)ⁿ`,
`(5/7)ⁿ/2 · (c + Σ_{k<2ⁿ} ξ_{n,k}⁴ / c³)`. -/
noncomputable def lcWeight (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (5 / 7 : ℝ) ^ n / 2 *
    ((6 / 5 : ℝ) ^ n + ∑ k ∈ Finset.range (2 ^ n), ω (2 ^ n + k) ^ 4 / ((6 / 5 : ℝ) ^ n) ^ 3)

/-- The block weights are nonnegative. -/
lemma lcWeight_nonneg (n : ℕ) (ω : ℕ → ℝ) : 0 ≤ lcWeight n ω := by
  unfold lcWeight
  have : 0 ≤ ∑ k ∈ Finset.range (2 ^ n), ω (2 ^ n + k) ^ 4 / ((6 / 5 : ℝ) ^ n) ^ 3 :=
    Finset.sum_nonneg fun k _ => by positivity
  positivity

/-- The block weights are measurable. -/
lemma measurable_lcWeight (n : ℕ) : Measurable (lcWeight n) := by
  unfold lcWeight
  refine measurable_const.mul (measurable_const.add (Finset.measurable_sum _ fun k _ => ?_))
  exact ((measurable_pi_apply _).pow_const 4).div_const _

/-- `|x| ≤ c + x⁴/c³` for `c > 0`. -/
lemma lc_abs_le_add_pow_four (x : ℝ) {c : ℝ} (hc : 0 < c) : |x| ≤ c + x ^ 4 / c ^ 3 := by
  have hc3 : 0 < c ^ 3 := by positivity
  rw [← Even.pow_abs (by decide : Even 4) x]
  set y := |x| with hy
  have hy0 : 0 ≤ y := abs_nonneg x
  rw [← sub_le_iff_le_add', le_div_iff₀ hc3]
  rcases le_total y c with h | h
  · have : (y - c) * c ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hc3.le
    linarith [pow_nonneg hy0 4]
  · have h3 : c ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hc.le h 3
    have h4 : y * c ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_left h3 hy0
    have h5 : y ^ 4 = y * y ^ 3 := by ring
    nlinarith

/-- `2^{N/2} · 2^{-N}/2 ≤ (5/7)^N/2`, from `(7/5)² ≤ 2`. -/
lemma lc_sqrt_div_le (N : ℕ) : Real.sqrt (2 ^ N) * (1 / 2 ^ N / 2) ≤ (5 / 7 : ℝ) ^ N / 2 := by
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hs : 0 < Real.sqrt (2 ^ N) := Real.sqrt_pos.2 h2
  have hle : (7 / 5 : ℝ) ^ N ≤ Real.sqrt (2 ^ N) := by
    rw [Real.le_sqrt (by positivity) h2.le, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have hsq : Real.sqrt (2 ^ N) * Real.sqrt (2 ^ N) = 2 ^ N := Real.mul_self_sqrt h2.le
  have h75 : (5 / 7 : ℝ) ^ N * (7 / 5) ^ N = 1 := by rw [← mul_pow]; norm_num
  have key : Real.sqrt (2 ^ N) * (1 / 2 ^ N) ≤ (5 / 7 : ℝ) ^ N := by
    rw [show Real.sqrt (2 ^ N) * (1 / 2 ^ N) = 1 / Real.sqrt (2 ^ N) by
      field_simp; exact Real.sq_sqrt h2.le, div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hle (pow_pos (by norm_num : (0 : ℝ) < 5 / 7) N).le]
  calc Real.sqrt (2 ^ N) * (1 / 2 ^ N / 2) = Real.sqrt (2 ^ N) * (1 / 2 ^ N) / 2 := by ring
    _ ≤ (5 / 7 : ℝ) ^ N / 2 := div_le_div_of_nonneg_right key (by norm_num)

/-- The level-`N` block `lcPartial (N+1) - lcPartial N` as a sum over the positions. -/
lemma lcPartial_succ_sub (N : ℕ) (ω : ℕ → ℝ) :
    lcPartial (N + 1) ω - lcPartial N ω
      = ∑ k ∈ Finset.range (2 ^ N), ω (2 ^ N + k) • schauderC (2 ^ N + k) := by
  unfold lcPartial
  rw [show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by ring, Finset.sum_range_add, add_sub_cancel_left]

/-- **Block bound.** The sup norm of the level-`N` block is at most `lcWeight N ω` (disjoint
supports of the level-`N` Schauder functions). -/
theorem norm_lcPartial_succ_sub_le (N : ℕ) (ω : ℕ → ℝ) :
    ‖lcPartial (N + 1) ω - lcPartial N ω‖ ≤ lcWeight N ω := by
  set c : ℝ := (6 / 5 : ℝ) ^ N with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := c + ∑ k ∈ Finset.range (2 ^ N), ω (2 ^ N + k) ^ 4 / c ^ 3 with hC
  have hCk : ∀ k ∈ Finset.range (2 ^ N), |ω (2 ^ N + k)| ≤ C := fun k hk => by
    have h1 := lc_abs_le_add_pow_four (ω (2 ^ N + k)) hc0
    have h2 := Finset.single_le_sum (f := fun k => ω (2 ^ N + k) ^ 4 / c ^ 3)
      (fun j _ => by positivity) hk
    rw [hC]
    linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCk 0 (by simp))
  have hW : lcWeight N ω = (5 / 7 : ℝ) ^ N / 2 * C := rfl
  rw [lcPartial_succ_sub, hW]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, schauderC, ContinuousMap.coe_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh : (0 : ℝ) < 1 / 2 ^ N := by positivity
  calc ∑ k ∈ Finset.range (2 ^ N), |ω (2 ^ N + k) * schauder (2 ^ N + k) t|
      = ∑ k ∈ Finset.range (2 ^ N), |ω (2 ^ N + k)| * schauderLevel N k t := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [schauder_two_pow_add (Finset.mem_range.1 hk), abs_mul,
          abs_of_nonneg (schauderLevel_nonneg _ _ _)]
    _ ≤ C * (Real.sqrt (2 ^ N) * (1 / 2 ^ N / 2)) := by
        refine lc_sum_le_of_atMostOne _ _ (by positivity) (fun k hk => ?_) ?_
        · have h1 := mul_le_mul (hCk k hk) (lcTent_le (k / 2 ^ N) _ (t : ℝ) hh.le)
            (lcTent_nonneg _ _ _) hC0
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 ^ N))
          rw [schauderLevel]
          linarith
        · intro i _ j _ hi hj
          have hi' : lcTent (i / 2 ^ N) (1 / 2 ^ N) t ≠ 0 := fun h0 => hi (by
            rw [schauderLevel, h0]; ring)
          have hj' : lcTent (j / 2 ^ N) (1 / 2 ^ N) t ≠ 0 := fun h0 => hj (by
            rw [schauderLevel, h0]; ring)
          obtain ⟨hi1, hi2⟩ := lcTent_mem_of_ne_zero hi'
          obtain ⟨hj1, hj2⟩ := lcTent_mem_of_ne_zero hj'
          refine lc_dyadic_unique hh le_rfl (u := (t : ℝ)) (v := (t : ℝ)) ?_ ?_ ?_ ?_ <;>
            · rwa [mul_one_div]
    _ ≤ C * ((5 / 7 : ℝ) ^ N / 2) := mul_le_mul_of_nonneg_left (lc_sqrt_div_le N) hC0
    _ = (5 / 7 : ℝ) ^ N / 2 * C := mul_comm _ _

/-! ### Almost sure summability of the block bounds -/

/-- The fourth moment `∫ x⁴ dN(0,1)` of the standard Gaussian (its value, `3`, is not needed). -/
noncomputable def gaussFourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

/-- `x⁴` is integrable for the standard Gaussian. -/
lemma integrable_pow_four_gaussianReal :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((4 : ℕ) : ℝ≥0∞)
    (by simp)).integrable_norm_pow (by norm_num)
  simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h

/-- The fourth power of a coordinate is integrable under `gaussSeq`. -/
lemma integrable_gaussSeq_coord_pow (j : ℕ) :
    Integrable (fun ω : ℕ → ℝ => ω j ^ 4) gaussSeq := by
  have hi := integrable_pow_four_gaussianReal
  rw [← (hasLaw_gaussSeq_coord j).map_eq] at hi
  exact (integrable_map_measure (g := fun x : ℝ => x ^ 4)
    (by fun_prop : Continuous fun x : ℝ => x ^ 4).aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).1 hi

/-- The fourth moment of each coordinate under `gaussSeq` is `gaussFourth`. -/
lemma integral_gaussSeq_coord_pow (j : ℕ) : ∫ ω, ω j ^ 4 ∂gaussSeq = gaussFourth := by
  unfold gaussFourth
  rw [← (hasLaw_gaussSeq_coord j).map_eq, integral_map (measurable_pi_apply j).aemeasurable
    (by fun_prop)]

/-- The block weights are integrable. -/
lemma integrable_lcWeight (n : ℕ) : Integrable (lcWeight n) gaussSeq := by
  have := isProbabilityMeasure_gaussSeq
  unfold lcWeight
  exact ((integrable_const _).add (integrable_finsetSum _ fun k _ =>
    (integrable_gaussSeq_coord_pow _).div_const _)).const_mul _

/-- The expectation of the level-`n` block weight. -/
lemma integral_lcWeight (n : ℕ) :
    ∫ ω, lcWeight n ω ∂gaussSeq
      = (5 / 7 : ℝ) ^ n / 2 * ((6 / 5 : ℝ) ^ n + 2 ^ n * gaussFourth / ((6 / 5 : ℝ) ^ n) ^ 3) := by
  have := isProbabilityMeasure_gaussSeq
  unfold lcWeight
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ fun k _ =>
    (integrable_gaussSeq_coord_pow _).div_const _), integral_const, integral_finsetSum _
    fun k _ => (integrable_gaussSeq_coord_pow _).div_const _]
  simp_rw [integral_div, integral_gaussSeq_coord_pow]
  simp [Finset.sum_const, Finset.card_range]
  ring

/-- The expected block weights are summable (two geometric series, ratios `6/7` and `1250/1512`). -/
lemma summable_integral_lcWeight : Summable fun n => ∫ ω, lcWeight n ω ∂gaussSeq := by
  simp_rw [integral_lcWeight]
  have h1 : Summable fun n : ℕ => (1 / 2 : ℝ) * ((5 / 7 : ℝ) * (6 / 5)) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h2 : Summable fun n : ℕ => gaussFourth / 2 * ((5 / 7 : ℝ) * 2 / (6 / 5) ^ 3) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (h1.add h2).congr fun n => ?_
  have e : ((6 / 5 : ℝ) ^ 3) ^ n = ((6 / 5 : ℝ) ^ n) ^ 3 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [mul_pow (5 / 7 : ℝ) (6 / 5), div_pow (5 / 7 * 2 : ℝ), mul_pow (5 / 7 : ℝ) 2, e]
  ring

/-- The set where the block bounds are summable (it has full measure). -/
def lcGood : Set (ℕ → ℝ) := {ω | ∑' n, ENNReal.ofReal (lcWeight n ω) < ∞}

/-- The total block weight `Σ' ofReal (lcWeight n ω)` is measurable. -/
lemma measurable_lcWeight_tsum :
    Measurable fun ω : ℕ → ℝ => ∑' n, ENNReal.ofReal (lcWeight n ω) :=
  Measurable.tsum fun n => (measurable_lcWeight n).ennreal_ofReal

/-- The good set is measurable. -/
lemma measurableSet_lcGood : MeasurableSet lcGood :=
  measurableSet_lt measurable_lcWeight_tsum measurable_const

/-- Almost every Gaussian sequence lies in `lcGood`. -/
theorem ae_mem_lcGood : ∀ᵐ ω ∂gaussSeq, ω ∈ lcGood := by
  refine ae_lt_top measurable_lcWeight_tsum ?_
  rw [lintegral_tsum fun n => (measurable_lcWeight n).ennreal_ofReal.aemeasurable]
  have he : ∀ n, ∫⁻ ω, ENNReal.ofReal (lcWeight n ω) ∂gaussSeq
      = ENNReal.ofReal (∫ ω, lcWeight n ω ∂gaussSeq) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_lcWeight n)
      (Eventually.of_forall fun ω => lcWeight_nonneg n ω)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun ω => lcWeight_nonneg n ω)
    summable_integral_lcWeight]
  exact ENNReal.ofReal_ne_top

/-- On `lcGood` the block weights are summable. -/
lemma summable_lcWeight_of_mem {ω : ℕ → ℝ} (hω : ω ∈ lcGood) :
    Summable fun n => lcWeight n ω := by
  refine summable_of_sum_range_le (c := (∑' n, ENNReal.ofReal (lcWeight n ω)).toReal)
    (fun n => lcWeight_nonneg n ω) fun n => ?_
  have h : ∑ i ∈ Finset.range n, lcWeight i ω
      = (∑ i ∈ Finset.range n, ENNReal.ofReal (lcWeight i ω)).toReal := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => lcWeight_nonneg i ω,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => lcWeight_nonneg i ω)]
  rw [h]
  exact ENNReal.toReal_mono hω.ne (ENNReal.sum_le_tsum _)

/-! ### The Lévy–Ciesielski path -/

/-- On `lcGood` the partial sums are uniformly Cauchy. -/
lemma cauchySeq_lcPartial {ω : ℕ → ℝ} (hω : ω ∈ lcGood) :
    CauchySeq fun N => lcPartial N ω := by
  refine cauchySeq_of_summable_dist ((summable_lcWeight_of_mem hω).of_nonneg_of_le
    (fun n => dist_nonneg) fun n => ?_)
  rw [dist_comm, dist_eq_norm]
  exact norm_lcPartial_succ_sub_le n ω

open Classical in
/-- **The Lévy–Ciesielski path.** On `lcGood` it is the uniform limit of the partial sums
`lcPartial N ω`; off `lcGood` (a null set) it is `0`. Its paths are continuous for every `ω`. -/
noncomputable def levyPath (ω : ℕ → ℝ) : C(unitInterval, ℝ) :=
  if ω ∈ lcGood then limUnder atTop (fun N => lcPartial N ω) else 0

/-- On `lcGood` the partial sums converge uniformly to `levyPath ω`. -/
theorem tendsto_lcPartial_levyPath {ω : ℕ → ℝ} (hω : ω ∈ lcGood) :
    Tendsto (fun N => lcPartial N ω) atTop (𝓝 (levyPath ω)) := by
  simp only [levyPath, hω, ite_true]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_lcPartial hω))

/-- Pointwise form: `Σ_{m<2^N} ω m schauder m t → levyPath ω t` on `lcGood`. -/
theorem tendsto_lcPartial_apply {ω : ℕ → ℝ} (hω : ω ∈ lcGood) (t : unitInterval) :
    Tendsto (fun N => ∑ m ∈ Finset.range (2 ^ N), ω m * schauder m t) atTop (𝓝 (levyPath ω t)) := by
  simp_rw [← lcPartial_apply]
  exact ((continuous_eval_const t).tendsto _).comp (tendsto_lcPartial_levyPath hω)

/-- Every Schauder function vanishes at `0`. -/
lemma schauder_apply_zero (m : ℕ) : schauder m 0 = 0 := by
  unfold schauder
  split_ifs
  · rfl
  · rw [schauderLevel, lcTent_of_le (by positivity), mul_zero]

/-- The path starts at `0`, for every `ω`. -/
theorem levyPath_zero (ω : ℕ → ℝ) : levyPath ω 0 = 0 := by
  by_cases hω : ω ∈ lcGood
  · refine tendsto_nhds_unique (tendsto_lcPartial_apply hω 0) ?_
    simp [schauder_apply_zero]
  · simp [levyPath, hω]

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Brownian motion on `[0,1]`: a Gaussian process with covariance `min s t`

The path `levyPath` of `BrownianSchauder` is a Brownian motion on `[0,1]`, on the Gaussian
sequence space `(ℕ → ℝ, gaussSeq)`: continuity, measurability, the finite-dimensional Gaussian laws
and the covariance.

**Origin.** Copied from the repository LeanMonetaryEconomics, project
`MonetaryEconomics/Cochrane/Monetarism`, file `TidyR7BrownianUnit.lean`
(copyright and licence as above; the construction on `[0,1]` comes from the repository
LeanDynamicProgramming, project `StochasticStability/LimitTheorems`). Only the namespace, the
docstrings and the selection of declarations differ.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- **Brownian motion on `[0,1]`**, realised on the Gaussian sequence space `(ℕ → ℝ, gaussSeq)`:
`brownian t ω = levyPath ω t`. -/
noncomputable def brownian (t : unitInterval) (ω : ℕ → ℝ) : ℝ := levyPath ω t

/-- Every path of `brownian` is continuous. -/
theorem continuous_brownian (ω : ℕ → ℝ) : Continuous fun t => brownian t ω :=
  (levyPath ω).continuous

/-- Every path of `brownian` starts at `0`. -/
theorem brownian_zero (ω : ℕ → ℝ) : brownian 0 ω = 0 := levyPath_zero ω

open Classical in
/-- The truncated partial sums converge, for every `ω`, to `levyPath ω`. -/
lemma tendsto_lcPartial_ite (ω : ℕ → ℝ) :
    Tendsto (fun N => if ω ∈ lcGood then lcPartial N ω else 0) atTop (𝓝 (levyPath ω)) := by
  by_cases hω : ω ∈ lcGood
  · simpa [hω] using tendsto_lcPartial_levyPath hω
  · simp only [hω, ite_false, levyPath]
    exact tendsto_const_nhds

/-- The path map `ω ↦ levyPath ω` is measurable, for any Borel σ-algebra on the path space. -/
theorem measurable_levyPath [MeasurableSpace C(unitInterval, ℝ)]
    [BorelSpace C(unitInterval, ℝ)] : Measurable levyPath := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun N ω => if ω ∈ lcGood then lcPartial N ω else 0) (fun N => ?_)
    (tendsto_pi_nhds.2 tendsto_lcPartial_ite)
  exact Measurable.ite measurableSet_lcGood (continuous_lcPartial N).measurable measurable_const

/-- Each `brownian t` is measurable. -/
theorem measurable_brownian (t : unitInterval) : Measurable (brownian t) := by
  let : MeasurableSpace C(unitInterval, ℝ) := borel _
  have : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩
  exact (continuous_eval_const t).measurable.comp measurable_levyPath

/-- The variance `Σ_{i,j} c i c j min (t i) (t j)` of `Σ_i c i B(t i)`. -/
noncomputable def bmVar {ι : Type*} [Fintype ι] (t : ι → unitInterval) (c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * min (t i : ℝ) (t j)

/-- The coefficient of `ξ_m` in `Σ_i c i B(t i)` of the Schauder series. -/
noncomputable def bmCoeff {ι : Type*} [Fintype ι] (t : ι → unitInterval) (c : ι → ℝ) (m : ℕ) :
    ℝ :=
  ∑ i, c i * schauder m (t i)

/-- The partial variances converge: `Σ_{m<2^N} (bmCoeff t c m)² → bmVar t c`. -/
lemma tendsto_sum_bmCoeff_sq {ι : Type*} [Fintype ι] (t : ι → unitInterval) (c : ι → ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range (2 ^ N), bmCoeff t c m ^ 2) atTop (𝓝 (bmVar t c)) := by
  have he : ∀ N, ∑ m ∈ Finset.range (2 ^ N), bmCoeff t c m ^ 2
      = ∑ i, ∑ j, c i * c j * ∑ m ∈ Finset.range (2 ^ N), schauder m (t i) * schauder m (t j) := by
    intro N
    simp_rw [bmCoeff, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_schauder_sum_mul (t i).2 (t j).2).const_mul _

/-- **Finite-dimensional laws of Brownian motion.** For a finite family of times `t i` and
coefficients `c i`, `Σ_i c i B(t i)` is centred Gaussian with variance
`Σ_{i,j} c i c j min (t i) (t j)`. -/
theorem gaussSeq_map_sum_brownian {ι : Type*} [Fintype ι] (t : ι → unitInterval) (c : ι → ℝ) :
    gaussSeq.map (fun ω => ∑ i, c i * brownian (t i) ω) = gaussianReal 0 (bmVar t c).toNNReal := by
  have := isProbabilityMeasure_gaussSeq
  refine map_eq_gaussianReal_of_tendsto
    (X := fun N ω => ∑ m ∈ Finset.range (2 ^ N), bmCoeff t c m * ω m)
    (v := fun N => (∑ m ∈ Finset.range (2 ^ N), bmCoeff t c m ^ 2).toNNReal)
    (fun N => (Finset.measurable_sum _ fun m _ =>
      measurable_const.mul (measurable_pi_apply m)).aemeasurable)
    (fun N => gaussSeq_map_sum _ _) ?_
    ((continuous_real_toNNReal.tendsto _).comp (tendsto_sum_bmCoeff_sq t c))
  filter_upwards [ae_mem_lcGood] with ω hω
  have he : ∀ N, ∑ m ∈ Finset.range (2 ^ N), bmCoeff t c m * ω m
      = ∑ i, c i * ∑ m ∈ Finset.range (2 ^ N), ω m * schauder m (t i) := by
    intro N
    simp_rw [bmCoeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => (tendsto_lcPartial_apply hω (t i)).const_mul _

/-! ### Gaussian process and covariance -/

/-- Any finite vector `(B(u i))_i` of values of Brownian motion is jointly Gaussian. -/
theorem hasGaussianLaw_brownian_vec {ι : Type*} [Finite ι] (u : ι → unitInterval) :
    HasGaussianLaw (fun ω i => brownian (u i) ω) gaussSeq := by
  classical
  have := Fintype.ofFinite ι
  have hV : Measurable fun ω (i : ι) => brownian (u i) ω :=
    Measurable.of_eval fun i => measurable_brownian (u i)
  refine ⟨hV.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L =>
    ⟨0, (bmVar u fun i => L fun j => if i = j then 1 else 0).toNNReal, ?_⟩⟩
  rw [Measure.map_map L.continuous.measurable hV]
  have hL : (L ∘ fun ω (i : ι) => brownian (u i) ω)
      = fun ω => ∑ i, L (fun j => if i = j then 1 else 0) * brownian (u i) ω := by
    funext ω
    rw [Function.comp_apply, ← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp_rw [smul_eq_mul, mul_comm (brownian _ ω)]
  rw [hL]
  exact gaussSeq_map_sum_brownian u _

/-- Brownian motion is a Gaussian process (in Mathlib's sense, `IsGaussianProcess`). -/
theorem isGaussianProcess_brownian : IsGaussianProcess brownian gaussSeq :=
  ⟨fun I => hasGaussianLaw_brownian_vec (fun i : I => (i : unitInterval))⟩

/-- Each `B(t)` is square integrable. -/
lemma memLp_brownian (t : unitInterval) : MemLp (brownian t) 2 gaussSeq :=
  (isGaussianProcess_brownian.hasGaussianLaw_eval t).memLp_two

/-- The variance of a random variable with law `N(μ, v)` is `v`. -/
lemma variance_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {μ : ℝ} {v : ℝ≥0} (h : P.map X = gaussianReal μ v) :
    Var[X; P] = v := by
  have := variance_map (X := id) (μ := P) measurable_id.aemeasurable hX
  rw [h, variance_id_gaussianReal] at this
  exact this.symm

/-- `B(t)` has law `N(0, t)`. -/
theorem gaussSeq_map_brownian (t : unitInterval) :
    gaussSeq.map (brownian t) = gaussianReal 0 (t : ℝ).toNNReal := by
  have h := gaussSeq_map_sum_brownian (fun _ : Unit => t) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, bmVar, mul_one, min_self] at h
  exact h

/-- **Covariance of Brownian motion**: `Cov(B(s), B(t)) = min s t`. -/
theorem covariance_brownian (s t : unitInterval) :
    cov[brownian s, brownian t; gaussSeq] = min (s : ℝ) t := by
  have := isProbabilityMeasure_gaussSeq
  have hsum := gaussSeq_map_sum_brownian ![s, t] ![1, 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, bmVar,
    mul_one, min_self] at hsum
  have hvs := variance_of_map_eq_gaussianReal (measurable_brownian s).aemeasurable
    (gaussSeq_map_brownian s)
  have hvt := variance_of_map_eq_gaussianReal (measurable_brownian t).aemeasurable
    (gaussSeq_map_brownian t)
  have hv := variance_of_map_eq_gaussianReal
    ((measurable_brownian s).add (measurable_brownian t)).aemeasurable hsum
  have hadd := variance_add (memLp_brownian s) (memLp_brownian t)
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have hm0 : (0 : ℝ) ≤ min (s : ℝ) t := le_min hs0 ht0
  rw [Real.coe_toNNReal _ hs0] at hvs
  rw [Real.coe_toNNReal _ ht0] at hvt
  rw [min_comm (t : ℝ) s, Real.coe_toNNReal _ (by linarith)] at hv
  rw [hvs, hvt] at hadd
  linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Filtration, independent increments, martingales and moments of Brownian motion

For a pre-Brownian motion `W` (Mathlib's `IsPreBrownianReal W P`) with each `W t` measurable:
the second moment of the increments, the natural filtration `bmFiltration`, the independence of
increments from the past, and the martingales `W t`, `W t ^ 2 - t` and `exp (c W t - c² t / 2)`
(the last one in increment form).

**Origin.** Copied from the repository LeanMonetaryEconomics, project
`MonetaryEconomics/Cochrane/Monetarism`, file `TidyR7BrownianTools.lean`
and `TidyR9ExpMartingale.lean`
(copyright and licence as above; the construction on `[0,1]` comes from the repository
LeanDynamicProgramming, project `StochasticStability/LimitTheorems`). Only the namespace, the
docstrings and the selection of declarations differ.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Gaussian moments -/

/-- The second moment of `N(0, v)` is `v`. -/
theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- `nndist t s` as a real number is `|t − s|`.
Restates Mathlib `coe_nndist` with `NNReal.dist_eq`. -/
lemma coe_nndist_val (s t : ℝ≥0) : ((nndist t.1 s.1 : ℝ≥0) : ℝ) = |(t : ℝ) - s| := by
  rw [coe_nndist, Real.dist_eq]
  rfl

/-- For a
pre-Brownian motion, `E[(W t − W s)²] = |t − s|`. -/
theorem integral_increment_sq (hB : IsPreBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P = |(t : ℝ) - s| := by
  have h := (hB.hasLaw_sub t s).integral_comp (f := fun x : ℝ => x ^ 2)
    (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
  rw [integral_sq_gaussianReal, coe_nndist_val] at h
  simpa [Function.comp_def] using h

/-! ## The natural filtration and independent increments -/

/-- The natural filtration `𝓕_t = σ(W r, r ≤ t)` of a process with measurable values
(Mathlib's `Filtration.natural`). -/
noncomputable def bmFiltration (W : ℝ≥0 → Ω → ℝ) (hW : ∀ t, Measurable (W t)) :
    Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t => W t) fun t => (hW t).stronglyMeasurable

/-- `W` is adapted to its natural filtration.
Restates Mathlib `Filtration.stronglyAdapted_natural`. -/
theorem stronglyAdapted_bmFiltration (hW : ∀ t, Measurable (W t)) :
    StronglyAdapted (bmFiltration W hW) W :=
  Filtration.stronglyAdapted_natural _

/-- `𝓕_s` is the σ-algebra generated by the past path
`(W r)_{r ≤ s}`.
Restates Mathlib `Filtration.natural_eq_comap`. -/
theorem bmFiltration_eq_comap (hW : ∀ t, Measurable (W t)) (s : ℝ≥0) :
    bmFiltration W hW s
      = MeasurableSpace.comap (fun ω (r : Set.Iic s) => W r ω) inferInstance :=
  Filtration.natural_eq_comap _ _ s

/-- For `s ≤ t`,
`W t − W s` is independent of the past path `(W r)_{r ≤ s}`. -/
theorem indepFun_increment_past (hB : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => W t ω - W s ω) (fun ω (r : Set.Iic s) => W r ω) P := by
  have h := (hB.indepFun_shift s).comp (φ := fun f : ℝ≥0 → ℝ => f (t - s)) (ψ := id)
    (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (t - s)) measurable_id
  have e : s + (t - s) = t := add_tsub_cancel_of_le hst
  simpa [Function.comp_def, e] using h

/-- For `s ≤ t`, the σ-algebra of `W t − W s` is
independent of `𝓕_s`. -/
theorem indep_increment_bmFiltration (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance)
      (bmFiltration W hW s) P := by
  rw [bmFiltration_eq_comap, ← IndepFun_iff_Indep]
  exact indepFun_increment_past hB hst

/-- Conditional expectations given `𝓕_s` of functions of
the increment `W t − W s` are their unconditional means.
A special case of Mathlib `condExp_indep_eq`. -/
lemma condExp_fun_increment (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {s t : ℝ≥0} (hst : s ≤ t) (g : ℝ → ℝ) (hg : Measurable g) :
    P[fun ω => g (W t ω - W s ω) | bmFiltration W hW s]
      =ᵐ[P] fun _ => ∫ ω, g (W t ω - W s ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hle : MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance ≤ mΩ :=
    measurable_iff_comap_le.1 ((hW t).sub (hW s))
  refine condExp_indep_eq hle ((bmFiltration W hW).le s) ?_
    (indep_increment_bmFiltration hB hW hst)
  exact (hg.comp (comap_measurable _)).stronglyMeasurable

/-- `E[W t − W s | 𝓕_s] = 0` for `s ≤ t`. -/
theorem condExp_increment (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => W t ω - W s ω | bmFiltration W hW s] =ᵐ[P] 0 := by
  have h := condExp_fun_increment hB hW hst id measurable_id
  have hm : ∫ ω, (W t ω - W s ω) ∂P = 0 := by
    rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s), hB.integral_eval,
      hB.integral_eval, sub_zero]
  simp only [id] at h
  rw [hm] at h
  exact h

/-- For `s ≤ t`,
`E[(W t − W s)² | 𝓕_s] = t − s`. -/
theorem condExp_increment_sq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => (W t ω - W s ω) ^ 2 | bmFiltration W hW s] =ᵐ[P] fun _ => (t : ℝ) - s := by
  have h := condExp_fun_increment hB hW hst (fun x => x ^ 2) (measurable_id.pow_const 2)
  rw [integral_increment_sq hB, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at h
  exact h

/-! ## Martingales -/

/-- A pre-Brownian motion is a martingale for its natural filtration. -/
theorem martingale_bm (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t)) :
    Martingale W (bmFiltration W hW) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨stronglyAdapted_bmFiltration hW, fun s t hst => ?_⟩
  have hint := hB.integrable_eval
  have hWs : P[W s | bmFiltration W hW s] = W s :=
    condExp_of_stronglyMeasurable ((bmFiltration W hW).le s) (stronglyAdapted_bmFiltration hW s)
      (hint s)
  have hsplit : W t - W s + W s = W t := sub_add_cancel _ _
  have hadd := condExp_add ((hint t).sub (hint s)) (hint s) (bmFiltration W hW s) (μ := P)
  rw [hsplit, hWs] at hadd
  have hinc : P[W t - W s | bmFiltration W hW s] =ᵐ[P] 0 := condExp_increment hB hW hst
  filter_upwards [hadd, hinc] with ω h1 h2
  rw [h1, Pi.add_apply, h2]
  simp

/-- For a pre-Brownian motion,
`W t² − t` is a martingale for the natural filtration. -/
theorem martingale_bm_sq_sub (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t)) :
    Martingale (fun t ω => W t ω ^ 2 - (t : ℝ)) (bmFiltration W hW) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hAd := stronglyAdapted_bmFiltration hW
  refine ⟨fun t => (((hAd t).measurable.pow_const 2).sub_const _).stronglyMeasurable,
    fun s t hst => ?_⟩
  set F := bmFiltration W hW s
  have hL2 : ∀ r, MemLp (W r) 2 P := fun r => (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hD2 : MemLp (fun ω => W t ω - W s ω) 2 P := (hL2 t).sub (hL2 s)
  set A : Ω → ℝ := fun ω => (W t ω - W s ω) ^ 2 - ((t : ℝ) - s) with hA
  set B : Ω → ℝ := W s * fun ω => 2 * (W t ω - W s ω) with hBdef
  set C : Ω → ℝ := fun ω => W s ω ^ 2 - (s : ℝ) with hC
  have hsplit : (fun ω => W t ω ^ 2 - (t : ℝ)) = A + B + C := by
    funext ω; simp only [hA, hBdef, hC, Pi.add_apply, Pi.mul_apply]; ring
  have iA : Integrable A P := hD2.integrable_sq.sub (integrable_const _)
  have iG : Integrable (fun ω => 2 * (W t ω - W s ω)) P :=
    (hD2.integrable one_le_two).const_mul 2
  have iB : Integrable B P := (hL2 s).integrable_mul (hD2.const_mul 2)
  have iC : Integrable C P := (hL2 s).integrable_sq.sub (integrable_const _)
  have hA0 : P[A | F] =ᵐ[P] 0 := by
    have h := condExp_fun_increment hB hW hst (fun x => x ^ 2 - ((t : ℝ) - s))
      ((measurable_id.pow_const 2).sub_const _)
    have hm : ∫ ω, ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)) ∂P = 0 := by
      rw [integral_sub hD2.integrable_sq (integrable_const _), integral_increment_sq hB,
        abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), integral_const]
      simp
    rw [hm] at h
    exact h
  have hG0 : P[fun ω => 2 * (W t ω - W s ω) | F] =ᵐ[P] 0 := by
    have h := condExp_fun_increment hB hW hst (fun x => 2 * x) (measurable_id.const_mul 2)
    have hm : ∫ ω, 2 * (W t ω - W s ω) ∂P = 0 := by
      rw [integral_const_mul, integral_sub (hB.integrable_eval t) (hB.integrable_eval s),
        hB.integral_eval, hB.integral_eval]
      simp
    rw [hm] at h
    exact h
  have hB0 : P[B | F] =ᵐ[P] 0 := by
    have h := condExp_mul_of_stronglyMeasurable_left (m := F) (hAd s) iB iG
    filter_upwards [h, hG0] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
    simp
  have hCC : P[C | F] = C :=
    condExp_of_stronglyMeasurable ((bmFiltration W hW).le s) (μ := P)
      ((((hAd s).measurable.pow_const 2).sub_const _).stronglyMeasurable) iC
  have h1 := condExp_add (iA.add iB) iC F (μ := P)
  have h2 := condExp_add iA iB F (μ := P)
  change P[fun ω => W t ω ^ 2 - (t : ℝ) | F] =ᵐ[P] fun ω => W s ω ^ 2 - (s : ℝ)
  rw [hsplit]
  filter_upwards [h1, h2, hA0, hB0] with ω e1 e2 e3 e4
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, hCC]
  simp [hC]

/-! ## The exponential martingale -/

/-- For a pre-Brownian
motion and `s ≤ t`, `E[exp(σ(W_t − W_s) − σ²(t − s)/2)] = 1`.
Mathlib `mgf_gaussianReal` at the increment. -/
theorem integral_exp_increment (hB : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t)
    (σ : ℝ) :
    ∫ ω, Real.exp (σ * (W t ω - W s ω) - σ ^ 2 * ((t : ℝ) - s) / 2) ∂P = 1 := by
  have hm := mgf_gaussianReal (hB.hasLaw_sub t s) σ
  rw [coe_nndist_val, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at hm
  have e : (fun ω => Real.exp (σ * (W t ω - W s ω) - σ ^ 2 * ((t : ℝ) - s) / 2))
      = fun ω => Real.exp (σ * (W t - W s) ω) / Real.exp (σ ^ 2 * ((t : ℝ) - s) / 2) :=
    funext fun ω => by rw [Real.exp_sub]; rfl
  rw [e, integral_div]
  change mgf (W t - W s) P σ / _ = 1
  rw [hm, div_eq_one_iff_eq (Real.exp_pos _).ne']
  congr 1
  ring

/-- For a pre-Brownian
motion with its natural filtration and `s ≤ t`,
`E[exp(σ(W_t − W_s) − σ²(t − s)/2) | 𝓕_s] = 1` a.s., i.e. `Λ_u = exp(σW_u − σ²u/2)` satisfies
`E_s[Λ_t/Λ_s] = 1`.
Uses `condExp_fun_increment`. -/
theorem condExp_exp_increment (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {s t : ℝ≥0} (hst : s ≤ t) (σ : ℝ) :
    P[fun ω => Real.exp (σ * (W t ω - W s ω) - σ ^ 2 * ((t : ℝ) - s) / 2) | bmFiltration W hW s]
      =ᵐ[P] fun _ => 1 := by
  have h := condExp_fun_increment hB hW hst
    (fun x => Real.exp (σ * x - σ ^ 2 * ((t : ℝ) - s) / 2))
    (by fun_prop)
  rw [integral_exp_increment hB hst σ] at h
  exact h

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optional sampling in continuous time for processes with continuous paths

Tools for Strzalecki, *Stochastic Choice Theory*, Theorems 9.7 and 9.9 and Proposition 9.10
(pp. 126-130). Mathlib has optional stopping in discrete time and optional sampling at times with
countable range. Here a square-integrable variable `ξ` has conditional expectations
`Y t = E[ξ | F t]` with continuous paths, `τ` is a random time and `E` an event such that
`E ∩ {τ ≤ t}` is known at time `t`. Then `E[Y_τ; E] = E[ξ; E]` (`optional_sampling`). The proof
rounds `τ` up to the dyadic numbers and passes to the limit with a bound on second moments
(`tendsto_integral_of_sq_le`). `optional_sampling_upto` is the version for a martingale on a
bounded time interval.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A measurable function with a finite second moment is in `L²`. -/
theorem memLp_two_of_lintegral {h : Ω → ℝ} (hm : AEStronglyMeasurable h P)
    (hh : ∫⁻ ω, ‖h ω‖ₑ ^ 2 ∂P ≠ ∞) : MemLp h 2 P := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hm).2 ?_
  simpa using hh.lt_top

/-- A function in `L²` has a finite second moment. -/
theorem lintegral_sq_ne_top {h : Ω → ℝ} (hh : MemLp h 2 P) : ∫⁻ ω, ‖h ω‖ₑ ^ 2 ∂P ≠ ∞ := by
  have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hh.aestronglyMeasurable).1 hh
  simpa using h1.ne

/-- Convergence of integrals under a bound on second moments: if `f n → g` almost surely and the
second moments of the `f n` are bounded by a finite constant, then `g` is square integrable and
the integrals converge. -/
theorem tendsto_integral_of_sq_le [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hb : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ C)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    MemLp g 2 P ∧ Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hgm : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae _ hf hlim
  have hg2 : MemLp g 2 P := by
    refine memLp_two_of_lintegral hgm (ne_top_of_le_ne_top hC ?_)
    calc ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ∫⁻ ω, liminf (fun n => ‖f n ω‖ₑ ^ 2) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact ((ENNReal.continuous_pow 2).tendsto _ |>.comp hω.enorm).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P) atTop :=
          lintegral_liminf_le' fun n => ((hf n).enorm.pow_const 2)
      _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
          obtain ⟨n, hn⟩ := hb'.exists
          exact hn.trans (hb n)
  have hf2 : ∀ n, MemLp (f n) 2 P := fun n =>
    memLp_two_of_lintegral (hf n) (ne_top_of_le_ne_top hC (hb n))
  refine ⟨hg2, ?_⟩
  have hui : UnifIntegrable f 1 P := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
    refine ⟨(C / ε).toNNReal + 1, fun n => ?_⟩
    set K : ℝ≥0 := (C / ε).toNNReal + 1
    have hK : (K : ℝ≥0∞) ≠ 0 := by simp [K]
    have hmK : AEStronglyMeasurable ({x | K ≤ ‖f n x‖₊}.indicator (f n)) P :=
      (hf n).indicator₀ (nullMeasurableSet_le aemeasurable_const (hf n).aemeasurable.nnnorm)
    rw [eLpNorm_one_eq_lintegral_enorm hmK]
    calc ∫⁻ ω, ‖{x | K ≤ ‖f n x‖₊}.indicator (f n) ω‖ₑ ∂P
        ≤ ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ‖f n ω‖ₑ ^ 2 ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : K ≤ ‖f n ω‖₊
          · rw [Set.indicator_of_mem (by exact h)]
            have h' : (K : ℝ≥0∞) ≤ ‖f n ω‖ₑ := by exact_mod_cast h
            calc ‖f n ω‖ₑ = (K : ℝ≥0∞)⁻¹ * (K * ‖f n ω‖ₑ) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel hK ENNReal.coe_ne_top, one_mul]
              _ ≤ (K : ℝ≥0∞)⁻¹ * ‖f n ω‖ₑ ^ 2 := by
                  rw [sq]
                  gcongr
          · rw [Set.indicator_of_notMem (by exact h)]
            simp
      _ = (K : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hK)
      _ ≤ (K : ℝ≥0∞)⁻¹ * C := by gcongr; exact hb n
      _ ≤ ε := by
          rw [mul_comm, ← div_eq_mul_inv]
          refine ENNReal.div_le_of_le_mul ?_
          have h1 : C / ε ≤ K := by
            rw [← ENNReal.coe_toNNReal (ENNReal.div_ne_top hC hε.ne')]
            exact_mod_cast le_self_add
          by_cases he : ε = ∞
          · rw [he, ENNReal.top_mul hK]
            exact le_top
          · rwa [mul_comm, ← ENNReal.div_le_iff hε.ne' he]
  have h1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf
    (hg2.mono_exponent one_le_two) hui hlim
  exact tendsto_integral_of_L1' g
    (Eventually.of_forall fun n => (hf2 n).integrable one_le_two) h1

/-- The conditional expectation does not raise the second moment on an event of the smaller
σ-algebra. -/
theorem lintegral_sq_condExp_le [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ‖(P[ξ | m]) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω in A, ‖ξ ω‖ₑ ^ 2 ∂P := by
  have key : ∀ h : Ω → ℝ, AEStronglyMeasurable[mΩ] h P →
      ∫⁻ ω in A, ‖h ω‖ₑ ^ 2 ∂P = (eLpNorm (A.indicator h) 2 P) ^ 2 := by
    intro h hh
    have e := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := A.indicator h) (p := 2) two_ne_zero
      (hh.indicator (hm _ hA))
    norm_num at e
    rw [e, ← lintegral_indicator (hm _ hA)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [key _ (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable,
    key _ hξ.aestronglyMeasurable]
  have h1 : eLpNorm (A.indicator (P[ξ | m])) 2 P = eLpNorm (P[A.indicator ξ | m]) 2 P :=
    eLpNorm_congr_ae (condExp_indicator hξ hA).symm
  rw [h1]
  gcongr
  exact eLpNorm_condExp_le_eLpNorm _ one_le_two

/-- The time `t` rounded up to a multiple of `2⁻ⁿ`. -/
noncomputable def dyadicUp (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

/-- Rounding up does not lower a time. -/
theorem le_dyadicUp (n : ℕ) (t : ℝ≥0) : t ≤ dyadicUp n t := by
  rw [dyadicUp, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-- Rounding up raises a time by at most `2⁻ⁿ`. -/
theorem dyadicUp_le (n : ℕ) (t : ℝ≥0) : dyadicUp n t ≤ t + (1 / 2) ^ n := by
  rw [dyadicUp, div_le_iff₀ (by positivity), add_mul, one_div, inv_pow,
    inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The times rounded up converge to the time itself. -/
theorem tendsto_dyadicUp (t : ℝ≥0) : Tendsto (fun n => dyadicUp n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; norm_num))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => le_dyadicUp n t) (fun n => dyadicUp_le n t)

/-- An event that is known by time `t` on `{τ ≤ t}`, for every `t`, is an event. -/
theorem measurableSet_of_forall_inter_le {F : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} {E : Set Ω}
    (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) : MeasurableSet E := by
  have h : E = ⋃ n : ℕ, E ∩ {ω | τ ω ≤ n} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_and_left]
    exact ⟨fun h => ⟨h, exists_nat_ge (τ ω)⟩, fun h => h.1⟩
  rw [h]
  exact MeasurableSet.iUnion fun n => F.le _ _ (hE n)

/-- The part of `E` where the rounded time is `k / 2ⁿ` is known at time `k / 2ⁿ`. -/
theorem measurableSet_ceil_eq {F : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} {E : Set Ω}
    (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) (n k : ℕ) :
    MeasurableSet[F ((k : ℝ≥0) / 2 ^ n)] (E ∩ {ω | ⌈τ ω * 2 ^ n⌉₊ = k}) := by
  have hle : ∀ (ω : Ω) (j : ℕ), ⌈τ ω * 2 ^ n⌉₊ ≤ j ↔ τ ω ≤ (j : ℝ≥0) / 2 ^ n := fun ω j => by
    rw [Nat.ceil_le, le_div_iff₀ (by positivity)]
  rcases k with _ | k
  · convert! hE ((0 : ℕ) / 2 ^ n) using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← hle, Nat.le_zero]
  · have : E ∩ {ω | ⌈τ ω * 2 ^ n⌉₊ = k + 1}
        = (E ∩ {ω | τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n}) \ (E ∩ {ω | τ ω ≤ (k : ℝ≥0) / 2 ^ n}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← hle, Set.mem_sdiff]
      grind
    rw [this]
    refine (hE _).diff (F.mono ?_ _ (hE _))
    gcongr
    simp

/-- **Optional sampling in continuous time.** Let `ξ` be square integrable, let `Y t` be adapted
versions of `E[ξ | F t]` with continuous paths, and let the event `E` and the random time `τ` be
such that `E ∩ {τ ≤ t}` is known at time `t`. Then `Y_τ` is square integrable on `E` and
`E[Y_τ; E] = E[ξ; E]`. -/
theorem optional_sampling [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) (hY : ∀ t, Y t =ᵐ[P] P[ξ | F t])
    (had : ∀ t, StronglyMeasurable[F t] (Y t)) (hc : ∀ ω, Continuous fun t => Y t ω)
    {τ : Ω → ℝ≥0} {E : Set Ω} (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) :
    MemLp (fun ω => Y (τ ω) ω) 2 (P.restrict E) ∧
      ∫ ω in E, Y (τ ω) ω ∂P = ∫ ω in E, ξ ω ∂P := by
  have hEm := measurableSet_of_forall_inter_le hE
  set A : ℕ → ℕ → Set Ω := fun n k => E ∩ {ω | ⌈τ ω * 2 ^ n⌉₊ = k} with hA
  have hAF : ∀ n k : ℕ, MeasurableSet[F ((k : ℝ≥0) / 2 ^ n)] (A n k) := measurableSet_ceil_eq hE
  have hAm : ∀ n k, MeasurableSet (A n k) := fun n k => F.le _ _ (hAF n k)
  have hAu : ∀ n, ⋃ k, A n k = E := fun n => by
    ext ω; simp [hA]
  have hAd : ∀ n, Pairwise (Function.onFun Disjoint (A n)) := fun n i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    exact hij (h1.symm.trans h2)
  set f : ℕ → Ω → ℝ := fun n ω => Y (dyadicUp n (τ ω)) ω with hf
  have hfA : ∀ n k : ℕ, Set.EqOn (f n) (Y ((k : ℝ≥0) / 2 ^ n)) (A n k) := by
    rintro n k ω ⟨-, h⟩
    simp only [hf, dyadicUp]
    rw [h]
  have hfm : ∀ n, AEStronglyMeasurable (f n) (P.restrict E) := fun n => by
    rw [← hAu n, aestronglyMeasurable_iUnion_iff]
    exact fun k => (((had _).mono (F.le _)).aestronglyMeasurable).congr
      ((ae_restrict_iff' (hAm n k)).2 (Eventually.of_forall fun ω hω => (hfA n k hω).symm))
  have hsq : ∀ n, ∫⁻ ω in E, ‖f n ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω in E, ‖ξ ω‖ₑ ^ 2 ∂P := fun n => by
    rw [← hAu n, lintegral_iUnion (hAm n) (hAd n), lintegral_iUnion (hAm n) (hAd n)]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ∫⁻ ω in A n k, ‖f n ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω in A n k, ‖(P[ξ | F ((k : ℝ≥0) / 2 ^ n)]) ω‖ₑ ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hAm n k), ae_restrict_of_ae (hY ((k : ℝ≥0) / 2 ^ n))]
            with ω h1 h2
          rw [hfA n k h1, h2]
      _ ≤ _ := lintegral_sq_condExp_le (F.le _) (hξ.integrable one_le_two) (hAF n k)
  have hfin : ∫⁻ ω in E, ‖ξ ω‖ₑ ^ 2 ∂P ≠ ∞ := lintegral_sq_ne_top (hξ.restrict E)
  have hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (Y (τ ω) ω)) := fun ω =>
    ((hc ω).tendsto (τ ω)).comp (tendsto_dyadicUp (τ ω))
  obtain ⟨h2, h3⟩ := tendsto_integral_of_sq_le hfin hfm hsq (Eventually.of_forall hlim)
  refine ⟨h2, tendsto_nhds_unique h3 ?_⟩
  have hint : ∀ n, ∫ ω in E, f n ω ∂P = ∫ ω in E, ξ ω ∂P := fun n => by
    have hi : IntegrableOn (f n) (⋃ k, A n k) P := by
      rw [hAu n]
      exact (memLp_two_of_lintegral (hfm n)
        (ne_top_of_le_ne_top hfin (hsq n))).integrable one_le_two
    rw [← hAu n, integral_iUnion (hAm n) (hAd n) hi,
      integral_iUnion (hAm n) (hAd n) (hξ.integrable one_le_two).integrableOn]
    refine tsum_congr fun k => ?_
    rw [← setIntegral_condExp (F.le _) (hξ.integrable one_le_two) (hAF n k)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hAm n k), ae_restrict_of_ae (hY ((k : ℝ≥0) / 2 ^ n))]
      with ω h1 h2
    rw [hfA n k h1, h2]
  simp only [hint, tendsto_const_nhds]

/-- Optional sampling for a martingale `Y` with continuous paths, square integrable at time `T`:
if `E ∩ {τ ≤ t}` is known at time `t` and `τ ≤ T` on `E`, then `E[Y_τ; E] = E[Y_T; E]`. -/
theorem optional_sampling_upto [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y F P) {T : ℝ≥0} (h2 : MemLp (Y T) 2 P) (hc : ∀ ω, Continuous fun t => Y t ω)
    {τ : Ω → ℝ≥0} {E : Set Ω} (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t}))
    (hT : ∀ ω ∈ E, τ ω ≤ T) :
    MemLp (fun ω => Y (τ ω) ω) 2 (P.restrict E) ∧
      ∫ ω in E, Y (τ ω) ω ∂P = ∫ ω in E, Y T ω ∂P := by
  have hEm := measurableSet_of_forall_inter_le hE
  have h := optional_sampling (F := F) (Y := fun t => Y (min t T)) (ξ := Y T) h2 (fun t => ?_)
    (fun t => (hY.stronglyAdapted _).mono (F.mono (min_le_left t T)))
    (fun ω => (hc ω).comp (continuous_id.min continuous_const)) hE
  · have e : (fun ω => Y (min (τ ω) T) ω) =ᵐ[P.restrict E] fun ω => Y (τ ω) ω := by
      filter_upwards [ae_restrict_mem hEm] with ω hω
      rw [min_eq_left (hT ω hω)]
    exact ⟨(memLp_congr_ae e).1 h.1, (integral_congr_ae e).symm.trans h.2⟩
  · rcases le_total t T with ht | ht
    · rw [min_eq_left ht]
      exact (hY.condExp_ae_eq ht).symm
    · rw [min_eq_right ht, condExp_of_stronglyMeasurable (F.le t)
        ((hY.stronglyAdapted T).mono (F.mono ht)) (hY.integrable T)]

/-- **Averaging over an independent variable**: if `ξ` is independent of `Z`, the integral of a
function of `(ξ, Z)` may be computed by first averaging over `ξ`. -/
theorem lintegral_indep_step {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [IsProbabilityMeasure P] {ξ : Ω → α} {Z : Ω → β}
    (hξ : Measurable ξ) (hZ : Measurable Z) (hind : IndepFun ξ Z P)
    {Φ : α × β → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (ξ ω, Z ω) ∂P = ∫⁻ ω, ∫⁻ y, Φ (y, Z ω) ∂P.map ξ ∂P := by
  have h1 : IsProbabilityMeasure (P.map ξ) := ⟨by
    rw [Measure.map_apply hξ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h2 : IsProbabilityMeasure (P.map Z) := ⟨by
    rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← lintegral_map hΦ (hξ.prodMk hZ),
    (indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hZ.aemeasurable).1 hind,
    lintegral_prod_symm' _ hΦ, lintegral_map hΦ.lintegral_prod_left' hZ]

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The law of a Brownian path, and Brownian motion with drift

Tools for Strzalecki, *Stochastic Choice Theory*, Definitions 9.6 and 9.8 and Theorems 9.7 and
9.9 (pp. 126-129).

* `PathSpace`: continuous functions on `[0, ∞)` with the σ-algebra of the evaluations, and its
  filtration `pathFiltration`;
* `brownian_path_law_unique`: all Brownian motions with continuous paths have the same law on path
  space, whatever the probability space;
* `drift_law_eq_tilt`: on the information up to time `t`, the law of `W s + θ s` is the law of `W`
  with density `exp (θ W t - θ² t / 2)`. The proof compares moment generating functions of
  finite-dimensional distributions; no stochastic calculus is used.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Continuous paths on `[0, ∞)`, with the σ-algebra generated by the evaluations. -/
abbrev PathSpace : Type := {w : ℝ≥0 → ℝ // Continuous w}

/-- The path of a process with continuous paths. -/
def pathOf (X : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => X t ω) (ω : Ω) : PathSpace :=
  ⟨fun t => X t ω, hc ω⟩

/-- The path of a measurable process with continuous paths is a random element of path space. -/
theorem measurable_pathOf {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t => X t ω) : Measurable (pathOf X hc) :=
  (Measurable.of_eval hX).subtype_mk

/-- The coordinate process on path space is measurable. -/
theorem measurable_coordinate (t : ℝ≥0) : Measurable fun w : PathSpace => w.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- The filtration on path space generated by the coordinates. -/
noncomputable def pathFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace PathSpace) :=
  bmFiltration (fun t (w : PathSpace) => w.1 t) measurable_coordinate

/-- An event known at time `t` is an event about the path restricted to `[0, t]`. -/
theorem exists_restrict_of_pathFiltration {t : ℝ≥0} {E : Set PathSpace}
    (hE : MeasurableSet[pathFiltration t] E) :
    ∃ B : Set (Set.Iic t → ℝ), MeasurableSet B ∧ E = {w | (fun r : Set.Iic t => w.1 r) ∈ B} := by
  rw [pathFiltration, bmFiltration_eq_comap] at hE
  obtain ⟨B, hB, h⟩ := hE
  exact ⟨B, hB, h.symm⟩

/-- An event known at time `t` about the path of `X` is in the natural filtration of `X`. -/
theorem measurableSet_pathOf_preimage {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t => X t ω) {t : ℝ≥0} {E : Set PathSpace}
    (hE : MeasurableSet[pathFiltration t] E) :
    MeasurableSet[bmFiltration X hX t] {ω | pathOf X hc ω ∈ E} := by
  obtain ⟨B, hB, rfl⟩ := exists_restrict_of_pathFiltration hE
  rw [bmFiltration_eq_comap]
  exact ⟨B, hB, rfl⟩

/-- **Uniqueness in law.** Two Brownian motions with continuous paths, possibly on different
probability spaces, have the same law on path space. -/
theorem brownian_path_law_unique {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {W' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal W P) (hB' : IsPreBrownianReal W' P')
    (hW : ∀ t, Measurable (W t)) (hW' : ∀ t, Measurable (W' t))
    (hc : ∀ ω, Continuous fun t => W t ω) (hc' : ∀ ω, Continuous fun t => W' t ω) :
    P.map (pathOf W hc) = P'.map (pathOf W' hc') := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hP' : IsProbabilityMeasure P' := hB'.isGaussianProcess.isProbabilityMeasure
  have h1 := isProjectiveLimit_map (P := P) (X := W) (Measurable.of_eval hW).aemeasurable
  have h2 := isProjectiveLimit_map (P := P') (X := W') (Measurable.of_eval hW').aemeasurable
  have e : (fun I : Finset ℝ≥0 => P.map fun ω => I.restrict (W · ω))
      = fun I : Finset ℝ≥0 => P'.map fun ω => I.restrict (W' · ω) :=
    funext fun I => (hB.hasLaw I).map_eq.trans (hB'.hasLaw I).map_eq.symm
  rw [← e] at h2
  have hf : ∀ I : Finset ℝ≥0, IsFiniteMeasure (P.map fun ω => I.restrict (W · ω)) :=
    fun I => inferInstance
  have h3 := h1.unique h2
  refine Measure.ext fun E hE => ?_
  obtain ⟨B, hBm, rfl⟩ := hE
  rw [Measure.map_apply (measurable_pathOf hW hc) (measurable_subtype_coe hBm),
    Measure.map_apply (measurable_pathOf hW' hc') (measurable_subtype_coe hBm)]
  have h4 := congrArg (fun μ : Measure _ => μ B) h3
  beta_reduce at h4
  rwa [Measure.map_apply (Measurable.of_eval hW) hBm,
    Measure.map_apply (Measurable.of_eval hW') hBm] at h4

/-- The moment generating function of a centred Gaussian variable at `1`. -/
theorem integral_exp_of_gaussian {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, Real.exp (Y ω) ∂P = Real.exp (Var[Y; P] / 2) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have h := mgf_gaussianReal (⟨hY.aemeasurable, hY.map_eq_gaussianReal⟩ : HasLaw Y _ P) 1
  rw [h0, Real.coe_toNNReal _ (variance_nonneg _ _)] at h
  simpa [mgf] using h

/-- Exponential moments of Gaussian variables are finite. -/
theorem integrable_exp_of_gaussian {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * Y ω)) P := by
  have h := integrable_exp_mul_gaussianReal (μ := P[Y]) (v := Var[Y; P].toNNReal) c
  rw [← hY.map_eq_gaussianReal] at h
  exact (integrable_map_measure (by fun_prop) hY.aemeasurable).1 h

/-- Exponential tilting of a centred Gaussian pair `(U, V)`: under the density
`exp (V - Var V / 2)` the variable `U` has the law of `U + cov (U, V)`. -/
theorem gaussian_tilt_law {U V : Ω → ℝ} (h : HasGaussianLaw (fun ω => (U ω, V ω)) P)
    (hU : Measurable U) (hV : Measurable V) (hU0 : ∫ ω, U ω ∂P = 0) (hV0 : ∫ ω, V ω ∂P = 0) :
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (V ω - Var[V; P] / 2))).map U
      = P.map fun ω => U ω + cov[U, V; P] := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hUg := h.fst
  have hVg := h.snd
  have hUV : ∀ l : ℝ, HasGaussianLaw (fun ω => l * U ω + V ω) P := fun l =>
    h.map_fun (l • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hvar : ∀ l : ℝ, Var[fun ω => l * U ω + V ω; P]
      = l ^ 2 * Var[U; P] + 2 * (l * cov[U, V; P]) + Var[V; P] := fun l => by
    rw [variance_fun_add (hUg.memLp_two.const_mul l) hVg.memLp_two, variance_const_mul,
      covariance_const_mul_left]
  have hmean : ∀ l : ℝ, ∫ ω, (l * U ω + V ω) ∂P = 0 := fun l => by
    rw [integral_add (hUg.integrable.const_mul l) hVg.integrable, integral_const_mul, hU0, hV0]
    simp
  set d : Ω → ℝ := fun ω => Real.exp (V ω - Var[V; P] / 2) with hd
  have hdm : Measurable d := by fun_prop
  set Q := P.withDensity fun ω => ENNReal.ofReal (d ω) with hQ
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂Q = ∫ ω, d ω * f ω ∂P := fun f => by
    rw [hQ, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hmgf1 : ∀ l, mgf U Q l = Real.exp (l ^ 2 * Var[U; P] / 2 + l * cov[U, V; P]) := fun l => by
    rw [mgf, hint]
    have e : ∀ ω, d ω * Real.exp (l * U ω)
        = Real.exp (l * U ω + V ω) * Real.exp (-(Var[V; P] / 2)) := fun ω => by
      rw [hd, ← Real.exp_add, ← Real.exp_add]; ring_nf
    simp_rw [e]
    rw [integral_mul_const, integral_exp_of_gaussian (hUV l) (hmean l), hvar, ← Real.exp_add]
    ring_nf
  have hmgf2 : ∀ l, mgf (fun ω => U ω + cov[U, V; P]) P l
      = Real.exp (l ^ 2 * Var[U; P] / 2 + l * cov[U, V; P]) := fun l => by
    have e : ∀ ω, Real.exp (l * (U ω + cov[U, V; P]))
        = Real.exp (l * U ω) * Real.exp (l * cov[U, V; P]) := fun ω => by
      rw [← Real.exp_add]; ring_nf
    simp_rw [mgf, e]
    have hlU : HasGaussianLaw (fun ω => l * U ω) P := hUg.fun_smul l
    rw [integral_mul_const, integral_exp_of_gaussian hlU
      (by rw [integral_const_mul, hU0, mul_zero]), ← Real.exp_add, variance_const_mul]
  have hQf : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h1 : ∫ ω, d ω ∂P = 1 := by
      have := hmgf1 0
      rw [mgf, hint] at this
      simpa using this
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun ω => (Real.exp_pos _).le),
      h1, ENNReal.ofReal_one]
    by_contra hn
    rw [integral_undef hn] at h1
    exact zero_ne_one h1
  have hset : ∀ (R : Measure Ω) (Y : Ω → ℝ), (∀ l, mgf Y R l ≠ 0) →
      integrableExpSet Y R = Set.univ := fun R Y hn => by
    refine Set.eq_univ_of_forall fun l => ?_
    by_contra hc
    exact hn l (integral_undef hc)
  refine Measure.ext_of_complexMGF_eq hU.aemeasurable (by fun_prop) ?_
  have h3 := eqOn_complexMGF_of_mgf (X := U) (μ := Q) (Y := fun ω => U ω + cov[U, V; P]) (μ' := P)
    (funext fun l => (hmgf1 l).trans (hmgf2 l).symm)
  rw [hset Q U fun l => by rw [hmgf1]; exact (Real.exp_pos _).ne', interior_univ] at h3
  exact funext fun z => h3 (Set.mem_univ _)

/-- A linear functional of finitely many values of a Brownian motion and one more value: they are
jointly Gaussian, centred, and their covariance is the functional of the covariances. -/
theorem brownian_functional (hB : IsPreBrownianReal W P) (I : Finset ℝ≥0)
    (L : StrongDual ℝ (I → ℝ)) (c : ℝ) (t : ℝ≥0) :
    HasGaussianLaw (fun ω => (L (I.restrict (W · ω)), c * W t ω)) P ∧
      ∫ ω, L (I.restrict (W · ω)) ∂P = 0 ∧
      cov[fun ω => L (I.restrict (W · ω)), fun ω => c * W t ω; P]
        = L fun i => c * min (i : ℝ) t := by
  classical
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨a, hL⟩ : ∃ a : I → ℝ, ∀ x : I → ℝ, L x = ∑ i, x i * a i :=
    ⟨fun i => L fun j => if i = j then 1 else 0, fun x => by
      simpa using! LinearMap.pi_apply_eq_sum_univ L.toLinearMap x⟩
  have hLp : ∀ i : I, MemLp (fun ω => W i ω * a i) 2 P := fun i =>
    ((hB.isGaussianProcess.hasGaussianLaw_eval i).memLp_two).mul_const _
  refine ⟨?_, ?_, ?_⟩
  · set J : Finset ℝ≥0 := insert t I
    have hIJ : I ⊆ J := Finset.subset_insert _ _
    let R : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i.1, hIJ i.2⟩
    exact (hB.isGaussianProcess.hasGaussianLaw J).map_fun
      ((L.comp R).prod (c • ContinuousLinearMap.proj ⟨t, Finset.mem_insert_self _ _⟩))
  · simp_rw [hL, Finset.restrict_def]
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const]
    have := hB.integral_eval i
    rw [this, zero_mul]
  · simp_rw [hL, Finset.restrict_def]
    rw [covariance_const_mul_right, covariance_fun_sum_left' (fun i _ => hLp i)
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hB.covariance_fun_eval i t
    rw [covariance_mul_const_left, h1]
    push_cast
    ring

/-- **Brownian motion with drift** has, on the information up to time `t`, the law of Brownian
motion with density `exp (θ W t - θ² t / 2)`. -/
theorem drift_law_eq_tilt (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) (θ : ℝ)
    (hcθ : ∀ ω, Continuous fun t : ℝ≥0 => W t ω + θ * t) (t : ℝ≥0) {E : Set PathSpace}
    (hE : MeasurableSet[pathFiltration t] E) :
    P {ω | pathOf (fun t ω => W t ω + θ * t) hcθ ω ∈ E}
      = ∫⁻ ω in {ω | pathOf W hc ω ∈ E},
          ENNReal.ofReal (Real.exp (θ * W t ω - θ ^ 2 * t / 2)) ∂P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hBm, rfl⟩ := exists_restrict_of_pathFiltration hE
  set Q := P.withDensity fun ω => ENNReal.ofReal (Real.exp (θ * W t ω - θ ^ 2 * t / 2)) with hQ
  have hvar : Var[fun ω => θ * W t ω; P] = θ ^ 2 * t := by
    rw [variance_const_mul]
    congr 1
    have h1 := hB.covariance_eval t t
    rw [covariance_self (hW t).aemeasurable] at h1
    simpa using h1
  have hQP : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h1 := gaussian_tilt_law (brownian_functional hB ∅ 0 θ t).1 (by fun_prop)
      ((hW t).const_mul θ) (by simp) (by rw [integral_const_mul, hB.integral_eval, mul_zero])
    rw [hvar] at h1
    have h2 := congrArg (fun μ : Measure ℝ => μ Set.univ) h1
    beta_reduce at h2
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Measure.map_apply (by fun_prop) MeasurableSet.univ] at h2
    simpa [hQ] using h2
  set X : Set.Iic t → Ω → ℝ := fun r ω => W r ω + θ * (r : ℝ≥0) with hX
  have hXm : Measurable fun ω => (X · ω) :=
    Measurable.of_eval fun r => (hW r).add_const _
  set Z : Set.Iic t → Ω → ℝ := fun r ω => W r ω with hZ
  have hZm : Measurable fun ω => (Z · ω) := Measurable.of_eval fun r => hW r
  have h1 := isProjectiveLimit_map (P := P) (X := X) hXm.aemeasurable
  have h2 := isProjectiveLimit_map (P := Q) (X := Z) hZm.aemeasurable
  have e : (fun I : Finset (Set.Iic t) => P.map fun ω => I.restrict (X · ω))
      = fun I : Finset (Set.Iic t) => Q.map fun ω => I.restrict (Z · ω) := by
    funext I
    have hXI : Measurable fun ω => I.restrict (X · ω) := (Finset.measurable_restrict I).comp hXm
    have hZI : Measurable fun ω => I.restrict (Z · ω) := (Finset.measurable_restrict I).comp hZm
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
      Measure.map_map (by fun_prop) hXI, Measure.map_map (by fun_prop) hZI]
    congr 1
    set J : Finset ℝ≥0 := I.map (Function.Embedding.subtype _) with hJ
    have hmem : ∀ i : I, (i.1 : ℝ≥0) ∈ J := fun i => Finset.mem_map_of_mem _ i.2
    let R : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨(i.1 : ℝ≥0), hmem i⟩
    obtain ⟨g1, g2, g3⟩ := brownian_functional hB J (L.comp R) θ t
    have g4 := gaussian_tilt_law g1 (by
      exact (L.comp R).continuous.measurable.comp
        ((Finset.measurable_restrict J).comp (Measurable.of_eval hW)))
      ((hW t).const_mul θ) g2 (by rw [integral_const_mul, hB.integral_eval, mul_zero])
    rw [hvar, g3] at g4
    refine Eq.trans ?_ g4.symm
    congr 1
    funext ω
    have e1 : I.restrict (X · ω)
        = R (J.restrict (W · ω)) + R fun i => θ * min (i : ℝ) t := by
      funext i
      have hi : ((i.1 : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 i.1.2
      simp [hX, R, min_eq_left hi]
    simp only [Function.comp_apply]
    rw [e1, map_add]
    rfl
  rw [← e] at h2
  have h3 := h1.unique h2
  have h4 := congrArg (fun μ : Measure _ => μ B) h3
  beta_reduce at h4
  rw [Measure.map_apply hXm hBm, Measure.map_apply hZm hBm, hQ,
    withDensity_apply _ (hZm hBm)] at h4
  exact h4

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hitting times of a symmetric boundary

Strzalecki, *Stochastic Choice Theory*, Definitions 9.6 and 9.8 (pp. 126, 128) stop a path `m` at
`τ = inf {t ≥ 0 : |m t| ≥ c t}`. This module treats `τ` for one path (`Hits`, `hitTime`): the
infimum is attained, and with a continuous boundary `|m τ| = c τ`. For a process with continuous
paths it proves that the hitting event, the hitting time and the value of the process at that time
are known when the hitting occurs (`measurableSet_hit_event`). Mathlib has hitting times with these
properties for discrete time only.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The path `m` reaches the boundary `c`, above or below, at some time. -/
def Hits (c m : ℝ≥0 → ℝ) : Prop := ∃ t, c t ≤ |m t|

/-- The first time the path `m` reaches the boundary `c`, above or below: the infimum of
`{t : |m t| ≥ c t}` (Strzalecki, pp. 126 and 128). It is `0` if the boundary is never reached. -/
noncomputable def hitTime (c m : ℝ≥0 → ℝ) : ℝ≥0 := sInf {t | c t ≤ |m t|}

/-- Before the hitting time the path is strictly inside the boundary. -/
theorem lt_boundary_of_lt_hitTime {c m : ℝ≥0 → ℝ} {t : ℝ≥0} (h : t < hitTime c m) :
    |m t| < c t := by
  by_contra hn
  exact absurd h (not_lt.2 (csInf_le (OrderBot.bddBelow _) (not_lt.1 hn)))

/-- The hitting time is at most any time at which the path is at or beyond the boundary. -/
theorem hitTime_le {c m : ℝ≥0 → ℝ} {t : ℝ≥0} (h : c t ≤ |m t|) : hitTime c m ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

/-- The boundary is reached at the hitting time. -/
theorem boundary_le_hitTime {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (h : Hits c m) :
    c (hitTime c m) ≤ |m (hitTime c m)| :=
  hcl.csInf_mem h (OrderBot.bddBelow _)

/-- For a continuous path and a continuous boundary the set of hitting times is closed. -/
theorem isClosed_hitSet {c m : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Continuous m) :
    IsClosed {t | c t ≤ |m t|} := isClosed_le hc hm.abs

/-- The boundary is reached by time `t` if and only if it is reached and the hitting time is at
most `t`. -/
theorem hits_and_hitTime_le_iff {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (t : ℝ≥0) :
    (Hits c m ∧ hitTime c m ≤ t) ↔ ∃ s ≤ t, c s ≤ |m s| :=
  ⟨fun h => ⟨_, h.2, boundary_le_hitTime hcl h.1⟩,
    fun ⟨s, hs, h⟩ => ⟨⟨s, h⟩, (hitTime_le h).trans hs⟩⟩

/-- With a continuous boundary, a continuous path that starts inside is exactly on the boundary at
the hitting time. -/
theorem abs_eq_boundary {c m : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Continuous m)
    (h0 : |m 0| ≤ c 0) (h : Hits c m) : |m (hitTime c m)| = c (hitTime c m) := by
  refine le_antisymm ?_ (boundary_le_hitTime (isClosed_hitSet hc hm) h)
  rcases eq_or_ne (hitTime c m) 0 with h1 | h1
  · rwa [h1]
  · have hne : (𝓝[<] (hitTime c m)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h1⟩
    have h2 : Tendsto (fun t => |m t|) (𝓝[<] (hitTime c m)) (𝓝 |m (hitTime c m)|) :=
      hm.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto c (𝓝[<] (hitTime c m)) (𝓝 (c (hitTime c m))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ t in 𝓝[<] (hitTime c m), |m t| ≤ c t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (lt_boundary_of_lt_hitTime ht).le
    exact le_of_tendsto_of_tendsto h2 h3 h4

/-! ## The hitting time, capped at a fixed time -/

open Classical in
/-- The hitting time if the boundary is reached by time `t`, and `t` otherwise. -/
noncomputable def cappedHit (c m : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  if ∃ s ≤ t, c s ≤ |m s| then hitTime c m else t

/-- The capped hitting time is at most the cap. -/
theorem cappedHit_le (c m : ℝ≥0 → ℝ) (t : ℝ≥0) : cappedHit c m t ≤ t := by
  unfold cappedHit
  split_ifs with h
  · obtain ⟨s, hs, h1⟩ := h
    exact (hitTime_le h1).trans hs
  · exact le_rfl

/-- If the boundary is reached, the capped hitting time is at most the hitting time. -/
theorem cappedHit_le_hitTime {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (h : Hits c m)
    (t : ℝ≥0) : cappedHit c m t ≤ hitTime c m := by
  unfold cappedHit
  split_ifs with h1
  · exact le_rfl
  · by_contra hn
    exact h1 ((hits_and_hitTime_le_iff hcl t).1 ⟨h, (not_le.1 hn).le⟩)

/-- If the boundary is reached, the capped hitting time is the hitting time for large caps. -/
theorem cappedHit_eq {c m : ℝ≥0 → ℝ} (hcl : IsClosed {t | c t ≤ |m t|}) (h : Hits c m)
    {t : ℝ≥0} (ht : hitTime c m ≤ t) : cappedHit c m t = hitTime c m :=
  ite_eq_left ((hits_and_hitTime_le_iff hcl t).1 ⟨h, ht⟩)

/-- If the boundary is never reached, the capped hitting time is the cap. -/
theorem cappedHit_of_not_hits {c m : ℝ≥0 → ℝ} (h : ¬ Hits c m) (t : ℝ≥0) :
    cappedHit c m t = t :=
  ite_eq_right fun ⟨s, _, h1⟩ => h ⟨s, h1⟩

/-- Up to the capped hitting time a continuous path that starts inside a continuous boundary does
not leave it. -/
theorem abs_cappedHit_le {c m : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Continuous m)
    (h0 : |m 0| ≤ c 0) (t : ℝ≥0) : |m (cappedHit c m t)| ≤ c (cappedHit c m t) := by
  unfold cappedHit
  split_ifs with h
  · obtain ⟨s, hs, h1⟩ := h
    exact (abs_eq_boundary hc hm h0 ⟨s, h1⟩).le
  · by_contra hn
    exact h ⟨t, le_rfl, (not_le.1 hn).le⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Whether a process with continuous paths becomes nonnegative by time `t` is known at time
`t`. -/
theorem measurableSet_exists_nonneg {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (had : ∀ t, Measurable[F t] (Y t)) (hc : ∀ ω, Continuous fun t => Y t ω) (t : ℝ≥0) :
    MeasurableSet[F t] {ω | ∃ s ≤ t, 0 ≤ Y s ω} := by
  have : Nonempty (Set.Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  set u : ℕ → Set.Iic t := TopologicalSpace.denseSeq (Set.Iic t) with hu
  have hK : CompactSpace (Set.Iic t) := by
    rw [← isCompact_iff_compactSpace, ← Set.Icc_bot]
    exact isCompact_Icc
  have e : {ω | ∃ s ≤ t, 0 ≤ Y s ω} = ⋂ n : ℕ, ⋃ k : ℕ, {ω | -(1 / ((n : ℝ) + 1)) < Y (u k) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hYc : Continuous fun s : Set.Iic t => Y s ω := (hc ω).comp continuous_subtype_val
    constructor
    · rintro ⟨s, hs, h⟩ n
      have ho : IsOpen {r : Set.Iic t | -(1 / ((n : ℝ) + 1)) < Y r ω} :=
        isOpen_lt continuous_const hYc
      have hne : ({r : Set.Iic t | -(1 / ((n : ℝ) + 1)) < Y r ω}).Nonempty := ⟨⟨s, hs⟩, by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [Set.mem_ofPred_eq]
        linarith⟩
      exact (TopologicalSpace.denseRange_denseSeq (Set.Iic t)).exists_mem_open ho hne
    · intro h
      obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hYc.continuousOn
      refine ⟨s, s.2, ?_⟩
      have hl : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      refine le_of_tendsto hl (Eventually.of_forall fun n => ?_)
      obtain ⟨k, hk⟩ := h n
      exact hk.le.trans (hs (Set.mem_univ (u k)))
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  exact F.mono (u k).2 _ (measurableSet_lt measurable_const (had (u k)))

/-- Whether a process with continuous paths reaches a continuous boundary by time `t` is known at
time `t`. -/
theorem measurableSet_exists_hit {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ}
    (had : ∀ t, Measurable[F t] (X t)) (hX : ∀ ω, Continuous fun t => X t ω) (hc : Continuous c)
    (t : ℝ≥0) : MeasurableSet[F t] {ω | ∃ s ≤ t, c s ≤ |X s ω|} := by
  have h := measurableSet_exists_nonneg (F := F) (Y := fun t ω => |X t ω| - c t)
    (fun t => (continuous_abs.measurable.comp (had t)).sub_const _) (fun ω => (hX ω).abs.sub hc) t
  simpa only [sub_nonneg] using h

/-- **The hitting time and the value of the process at that time are known when the boundary is
reached.** For a boundary `c` such that the hitting sets are closed and the event of hitting by
time `t` is known at time `t`, and every Borel set `B` of pairs of a time and a value, the event
that the boundary is reached by time `t` with `(τ, X_τ) ∈ B` is known at time `t`. -/
theorem measurableSet_hit_event {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ}
    (had : ∀ t, Measurable[F t] (X t)) (hX : ∀ ω, Continuous fun t => X t ω)
    (hcl : ∀ ω, IsClosed {t | c t ≤ |X t ω|})
    (hm : ∀ t, MeasurableSet[F t] {ω | ∃ s ≤ t, c s ≤ |X s ω|})
    {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) (t : ℝ≥0) :
    MeasurableSet[F t] ({ω | Hits c (X · ω) ∧
      (hitTime c (X · ω), X (hitTime c (X · ω)) ω) ∈ B} ∩ {ω | hitTime c (X · ω) ≤ t}) := by
  classical
  set A : Set Ω := {ω | ∃ s ≤ t, c s ≤ |X s ω|} with hA
  have hiff := fun ω s => hits_and_hitTime_le_iff (hcl ω) s
  set g : Ω → ℝ≥0 := fun ω => if ω ∈ A then hitTime c (X · ω) else t with hg
  have hgle : ∀ ω, g ω ≤ t := fun ω => by
    simp only [hg]
    split_ifs with h
    · exact ((hiff ω t).2 h).2
    · exact le_rfl
  have hgm : Measurable[F t] g := by
    refine measurable_of_Iic fun s => ?_
    rcases le_or_gt t s with hs | hs
    · have : g ⁻¹' Set.Iic s = Set.univ := Set.eq_univ_of_forall fun ω => (hgle ω).trans hs
      rw [this]
      exact MeasurableSet.univ
    · have : g ⁻¹' Set.Iic s = {ω | ∃ r ≤ s, c r ≤ |X r ω|} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hg]
        constructor
        · intro h
          split_ifs at h with hω
          · exact (hiff ω s).1 ⟨((hiff ω t).2 hω).1, h⟩
          · exact absurd h (not_le.2 hs)
        · intro h
          have h1 := (hiff ω s).2 h
          have hω : ω ∈ A := (hiff ω t).1 ⟨h1.1, h1.2.trans hs.le⟩
          rw [ite_eq_left hω]
          exact h1.2
      rw [this]
      exact F.mono hs.le _ (hm s)
  have hXm : Measurable[F t] fun ω => X (min (g ω) t) ω := by
    have h1 := @measurable_uncurry_of_continuous_of_measurable Ω ℝ ℝ≥0 _ _ _ _ _ _ _ _ _ (F t)
      (fun s ω => X (min s t) ω) (fun ω => (hX ω).comp (continuous_id.min continuous_const))
      (fun s => (had _).mono (F.mono (min_le_right s t)) le_rfl)
    exact h1.comp (hgm.prodMk (@measurable_id Ω (F t)))
  have e : {ω | Hits c (X · ω) ∧ (hitTime c (X · ω), X (hitTime c (X · ω)) ω) ∈ B} ∩
      {ω | hitTime c (X · ω) ≤ t} = A ∩ {ω | (g ω, X (min (g ω) t) ω) ∈ B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hω : ω ∈ A
    · have h1 := (hiff ω t).2 hω
      have h2 : g ω = hitTime c (X · ω) := ite_eq_left hω
      rw [h2, min_eq_left h1.2]
      simp only [h1.1, h1.2, hω, true_and, and_true]
    · have h1 : ¬ (Hits c (X · ω) ∧ hitTime c (X · ω) ≤ t) := fun h => hω ((hiff ω t).1 h)
      simp only [hω, false_and, iff_false]
      tauto
  rw [e]
  exact (hm t).inter ((hgm.prodMk hXm) hB)

/-- Whether the capped hitting time is at most `s` is known at time `s`. -/
theorem measurableSet_cappedHit_le {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → ℝ}
    (hcl : ∀ ω, IsClosed {t | c t ≤ |X t ω|})
    (hm : ∀ t, MeasurableSet[F t] {ω | ∃ s ≤ t, c s ≤ |X s ω|}) (t s : ℝ≥0) :
    MeasurableSet[F s] {ω | cappedHit c (X · ω) t ≤ s} := by
  rcases le_or_gt t s with hs | hs
  · have : {ω | cappedHit c (X · ω) t ≤ s} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (cappedHit_le _ _ _).trans hs
    rw [this]
    exact MeasurableSet.univ
  · have : {ω | cappedHit c (X · ω) t ≤ s} = {ω | ∃ r ≤ s, c r ≤ |X r ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        unfold cappedHit at h
        split_ifs at h with hω
        · exact (hits_and_hitTime_le_iff (hcl ω) s).1
            ⟨((hits_and_hitTime_le_iff (hcl ω) t).2 hω).1, h⟩
        · exact absurd h (not_le.2 hs)
      · intro h
        have h1 := (hits_and_hitTime_le_iff (hcl ω) s).2 h
        exact (cappedHit_le_hitTime (hcl ω) h1.1 t).trans h1.2
    rw [this]
    exact hm s

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Where and when a Brownian motion with drift reaches a symmetric boundary

The probabilistic core of Strzalecki, *Stochastic Choice Theory*, Theorems 9.7 and 9.9
(pp. 127-129). On path space with the law of Brownian motion (`wienerMeasure`) let `a` be a
continuous boundary. `hitMeasure a` is the law of the hitting time on the event that the
driftless motion leaves through the upper boundary. By the symmetry of Brownian motion it is also
the law on the event of leaving through the lower one. The change of measure
`exp (θ W - θ² t / 2)`, evaluated at the hitting time by optional sampling, shows that with
drift `θ` the two laws have densities `exp (θ a t - θ² t / 2)` and `exp (-θ a t - θ² t / 2)` with
respect to `hitMeasure a` (`drift_upper_law`, `drift_lower_law`). The logit formulas of the
chapter are the ratio of these densities.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## The exponential martingale -/

/-- The process `exp (c W t - c² t / 2)` is a martingale for the natural filtration of `W`. -/
theorem martingale_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t)) (c : ℝ) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (c * W t ω - c ^ 2 * t / 2)) (bmFiltration W hW) P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hAd := stronglyAdapted_bmFiltration hW
  have hsm : ∀ t : ℝ≥0, StronglyMeasurable[bmFiltration W hW t]
      fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2) := fun t =>
    (Real.continuous_exp.measurable.comp
      (((hAd t).measurable.const_mul c).sub_const _)).stronglyMeasurable
  have hint : ∀ t : ℝ≥0, Integrable (fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2)) P := fun t => by
    simp_rw [Real.exp_sub]
    exact (integrable_exp_of_gaussian (hB.isGaussianProcess.hasGaussianLaw_eval t) c).div_const _
  refine ⟨hsm, fun s t hst => ?_⟩
  set D : Ω → ℝ := fun ω => Real.exp (c * (W t ω - W s ω) - c ^ 2 * ((t : ℝ) - s) / 2) with hD
  have e : (fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2))
      = (fun ω => Real.exp (c * W s ω - c ^ 2 * s / 2)) * D := by
    funext ω
    rw [Pi.mul_apply, hD, ← Real.exp_add]
    ring_nf
  have hDi : Integrable D P := by
    by_contra hn
    have := integral_exp_increment hB hst c
    rw [integral_undef hn] at this
    exact zero_ne_one this
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (hsm s) (e ▸ hint t) hDi
  rw [← e] at h1
  filter_upwards [h1, condExp_exp_increment hB hW hst c] with ω h2 h3
  rw [h2, Pi.mul_apply, h3, mul_one]

/-- The exponential martingale is square integrable. -/
theorem memLp_exp_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) (c : ℝ) (t : ℝ≥0) :
    MemLp (fun ω => Real.exp (c * W t ω - c ^ 2 * t / 2)) 2 P := by
  have hm := hB.aemeasurable t
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (integrable_exp_of_gaussian (hB.isGaussianProcess.hasGaussianLaw_eval t)
    (2 * c)).mul_const (Real.exp (-(c ^ 2 * t)))
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-! ## The law of Brownian motion on path space -/

/-- The law of Brownian motion on path space. -/
noncomputable def wienerMeasure : Measure PathSpace :=
  gaussSeq.map (pathOf bmPath continuous_bmPath)

/-- The law of Brownian motion is a probability measure. -/
theorem isProbabilityMeasure_wienerMeasure : IsProbabilityMeasure wienerMeasure := by
  have := isProbabilityMeasure_gaussSeq
  have hm := measurable_pathOf measurable_bmPath continuous_bmPath
  refine ⟨?_⟩
  rw [wienerMeasure, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- The coordinate process is a Brownian motion under `wienerMeasure`. -/
theorem isPreBrownianReal_coordinate :
    IsPreBrownianReal (fun t (w : PathSpace) => w.1 t) wienerMeasure := by
  have hm : ∀ I : Finset ℝ≥0, Measurable fun w : PathSpace => I.restrict (w.1 ·) := fun I =>
    Measurable.of_eval fun i => measurable_coordinate i.1
  refine ⟨fun I => ⟨(hm I).aemeasurable, ?_⟩⟩
  rw [wienerMeasure, Measure.map_map (hm I) (measurable_pathOf measurable_bmPath _)]
  exact (isPreBrownianReal_bmPath.hasLaw I).map_eq

/-- Every Brownian motion with continuous paths has the law `wienerMeasure` on path space. -/
theorem map_pathOf_eq_wienerMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) : P.map (pathOf W hc) = wienerMeasure :=
  brownian_path_law_unique hB isPreBrownianReal_bmPath hW measurable_bmPath hc continuous_bmPath

/-- The path with the opposite sign. -/
def negPath (w : PathSpace) : PathSpace := ⟨fun t => -w.1 t, w.2.neg⟩

/-- The path with a linear drift added. -/
def driftPath (θ : ℝ) (w : PathSpace) : PathSpace :=
  ⟨fun t => w.1 t + θ * t, w.2.add (continuous_const.mul NNReal.continuous_coe)⟩

/-- Changing the sign of a path is measurable. -/
theorem measurable_negPath : Measurable negPath :=
  (Measurable.of_eval fun t => (measurable_coordinate t).neg).subtype_mk

/-- Adding a drift to a path is measurable. -/
theorem measurable_driftPath (θ : ℝ) : Measurable (driftPath θ) :=
  (Measurable.of_eval fun t => (measurable_coordinate t).add_const _).subtype_mk

/-- **Symmetry**: the law of Brownian motion does not change when the sign of the path is
changed. -/
theorem map_negPath_wienerMeasure : wienerMeasure.map negPath = wienerMeasure :=
  map_pathOf_eq_wienerMeasure (W := fun t (w : PathSpace) => -w.1 t)
    isPreBrownianReal_coordinate.neg (fun t => (measurable_coordinate t).neg) fun w => w.2.neg

/-! ## Leaving through the upper or the lower boundary -/

/-- The paths that reach the boundary, and are on the upper one at that time. -/
def upperHit (a : ℝ≥0 → ℝ) : Set PathSpace :=
  {w | Hits a w.1 ∧ w.1 (hitTime a w.1) = a (hitTime a w.1)}

/-- The paths that reach the boundary, and are on the lower one at that time. -/
def lowerHit (a : ℝ≥0 → ℝ) : Set PathSpace :=
  {w | Hits a w.1 ∧ w.1 (hitTime a w.1) = -a (hitTime a w.1)}

/-- A path and its mirror image reach the boundary together. -/
theorem hits_neg (a m : ℝ≥0 → ℝ) : Hits a (fun t => -m t) ↔ Hits a m := by simp [Hits]

/-- A path and its mirror image reach the boundary at the same time. -/
theorem hitTime_neg (a m : ℝ≥0 → ℝ) : hitTime a (fun t => -m t) = hitTime a m := by simp [hitTime]

/-- The mirror image leaves through the upper boundary if and only if the path leaves through the
lower one. -/
theorem negPath_mem_upperHit {a : ℝ≥0 → ℝ} {w : PathSpace} :
    negPath w ∈ upperHit a ↔ w ∈ lowerHit a := by
  simp only [upperHit, lowerHit, negPath, Set.mem_ofPred_eq, hits_neg, hitTime_neg,
    neg_eq_iff_eq_neg]

/-- Events about the hitting time and the value at that time are known when the boundary is
reached. -/
theorem measurableSet_path_hit_event {a : ℝ≥0 → ℝ} (ha : Continuous a) {B : Set (ℝ≥0 × ℝ)}
    (hB : MeasurableSet B) (t : ℝ≥0) :
    MeasurableSet[pathFiltration t] ({w : PathSpace | Hits a w.1 ∧
      (hitTime a w.1, w.1 (hitTime a w.1)) ∈ B} ∩ {w | hitTime a w.1 ≤ t}) :=
  measurableSet_hit_event (F := pathFiltration) (X := fun t (w : PathSpace) => w.1 t)
    (fun t => (stronglyAdapted_bmFiltration measurable_coordinate t).measurable) (fun w => w.2)
    (fun w => isClosed_hitSet ha w.2)
    (measurableSet_exists_hit
      (fun t => (stronglyAdapted_bmFiltration measurable_coordinate t).measurable)
      (fun w => w.2) ha) hB t

/-- Events about the hitting time and the value at that time are measurable. -/
theorem measurableSet_path_hit {a : ℝ≥0 → ℝ} (ha : Continuous a) {B : Set (ℝ≥0 × ℝ)}
    (hB : MeasurableSet B) : MeasurableSet {w : PathSpace | Hits a w.1 ∧
      (hitTime a w.1, w.1 (hitTime a w.1)) ∈ B} :=
  measurableSet_of_forall_inter_le (measurableSet_path_hit_event ha hB)

/-- The paths that reach the boundary form an event. -/
theorem measurableSet_hits {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MeasurableSet {w : PathSpace | Hits a w.1} := by
  simpa using measurableSet_path_hit ha MeasurableSet.univ

/-- The hitting time is a random variable on path space. -/
theorem measurable_hitTime {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    Measurable fun w : PathSpace => hitTime a w.1 := by
  intro S hS
  have e : (fun w : PathSpace => hitTime a w.1) ⁻¹' S
      = {w : PathSpace | Hits a w.1 ∧ (hitTime a w.1, w.1 (hitTime a w.1)) ∈ Prod.fst ⁻¹' S} ∪
        ({w : PathSpace | Hits a w.1}ᶜ ∩ {_w | (0 : ℝ≥0) ∈ S}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases h : Hits a w.1
    · simp [h]
    · have h0 : hitTime a w.1 = 0 := by
        have : {t | a t ≤ |w.1 t|} = ∅ := Set.eq_empty_of_forall_notMem fun t ht => h ⟨t, ht⟩
        rw [hitTime, this, NNReal.sInf_empty]
      simp [h, h0]
  rw [e]
  exact (measurableSet_path_hit ha (measurable_fst hS)).union
    ((measurableSet_hits ha).compl.inter (MeasurableSet.const _))

/-- Leaving through the upper boundary at a time in `S`, by time `t`, is known at time `t`. -/
theorem measurableSet_upperHit_event {a : ℝ≥0 → ℝ} (ha : Continuous a) {S : Set ℝ≥0}
    (hS : MeasurableSet S) (t : ℝ≥0) :
    MeasurableSet[pathFiltration t]
      ({w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} ∩ {w | hitTime a w.1 ≤ t}) := by
  have hB : MeasurableSet {p : ℝ≥0 × ℝ | p.2 = a p.1 ∧ p.1 ∈ S} :=
    (measurableSet_eq_fun measurable_snd (ha.measurable.comp measurable_fst)).inter
      (measurable_fst hS)
  convert! measurableSet_path_hit_event ha hB t using 3
  simp only [upperHit, Set.mem_ofPred_eq, and_assoc]

/-- Leaving through the upper boundary at a time in `S` is an event. -/
theorem measurableSet_upperHit {a : ℝ≥0 → ℝ} (ha : Continuous a) {S : Set ℝ≥0}
    (hS : MeasurableSet S) : MeasurableSet {w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} :=
  measurableSet_of_forall_inter_le (measurableSet_upperHit_event ha hS)

/-- Leaving through the lower boundary at a time in `S` is an event. -/
theorem measurableSet_lowerHit {a : ℝ≥0 → ℝ} (ha : Continuous a) {S : Set ℝ≥0}
    (hS : MeasurableSet S) : MeasurableSet {w | w ∈ lowerHit a ∧ hitTime a w.1 ∈ S} := by
  have h := measurable_negPath (measurableSet_upperHit ha hS)
  convert! h using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, negPath_mem_upperHit]
  rw [show hitTime a (negPath w).1 = hitTime a w.1 from hitTime_neg a w.1]

/-- Leaving through the upper boundary is an event. -/
theorem measurableSet_upperHit_self {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MeasurableSet (upperHit a) := by
  have h := measurableSet_upperHit ha MeasurableSet.univ
  simp only [Set.mem_univ, and_true] at h
  exact h

/-- Leaving through the lower boundary is an event. -/
theorem measurableSet_lowerHit_self {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MeasurableSet (lowerHit a) := by
  have h := measurableSet_lowerHit ha MeasurableSet.univ
  simp only [Set.mem_univ, and_true] at h
  exact h

/-- The law of the hitting time of the driftless Brownian motion on the event of leaving through
the upper boundary. -/
noncomputable def hitMeasure (a : ℝ≥0 → ℝ) : Measure ℝ≥0 :=
  (wienerMeasure.restrict (upperHit a)).map fun w => hitTime a w.1

/-- `hitMeasure a` is a finite measure. -/
theorem isFiniteMeasure_hitMeasure (a : ℝ≥0 → ℝ) : IsFiniteMeasure (hitMeasure a) := by
  have := isProbabilityMeasure_wienerMeasure
  unfold hitMeasure
  infer_instance

/-- The density of the law of the hitting time with drift `θ` on the event of leaving through the
upper boundary, with respect to `hitMeasure a`. -/
noncomputable def hitDensity (a : ℝ≥0 → ℝ) (θ : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (θ * a t - θ ^ 2 * t / 2)

/-- The density is measurable. -/
theorem measurable_hitDensity {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) :
    Measurable (hitDensity a θ) := by
  have := ha.measurable
  unfold hitDensity
  fun_prop

/-- **Leaving through the upper boundary, with drift.** The Brownian motion with drift `θ` leaves
through the upper boundary at a time in `S` with probability
`∫_S exp (θ a t - θ² t / 2) d(hitMeasure a)`. -/
theorem drift_upper_law {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) {S : Set ℝ≥0}
    (hS : MeasurableSet S) :
    wienerMeasure {w | driftPath θ w ∈ upperHit a ∧ hitTime a (driftPath θ w).1 ∈ S}
      = ∫⁻ t in S, ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have hdm := (measurable_hitDensity ha θ).ennreal_ofReal
  have key : ∀ n : ℕ,
      wienerMeasure {w | driftPath θ w ∈ upperHit a ∧
          hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)}
        = ∫⁻ t in S ∩ Set.Iic (n : ℝ≥0), ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a := by
    intro n
    set E : Set PathSpace :=
      {w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} ∩ {w | hitTime a w.1 ≤ (n : ℝ≥0)} with hE
    have hEF : MeasurableSet[pathFiltration (n : ℝ≥0)] E := measurableSet_upperHit_event ha hS _
    have hEm : MeasurableSet E := pathFiltration.le _ _ hEF
    have h1 := drift_law_eq_tilt hB measurable_coordinate (fun w => w.2) θ
      (fun w => (driftPath θ w).2) (n : ℝ≥0) hEF
    have e1 : {w | driftPath θ w ∈ upperHit a ∧
          hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)}
        = {w | pathOf (fun t (w : PathSpace) => w.1 t + θ * t)
            (fun w => (driftPath θ w).2) w ∈ E} := by
      ext w
      simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, and_assoc]
      rfl
    rw [e1, h1]
    change ∫⁻ w in E, _ ∂wienerMeasure = _
    have hEt : ∀ t : ℝ≥0, MeasurableSet[pathFiltration t] (E ∩ {w | hitTime a w.1 ≤ t}) := by
      intro t
      have e2 : E ∩ {w | hitTime a w.1 ≤ t} = {w | w ∈ upperHit a ∧ hitTime a w.1 ∈ S} ∩
          {w | hitTime a w.1 ≤ min (n : ℝ≥0) t} := by
        ext w
        simp only [hE, Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff, and_assoc]
      rw [e2]
      exact pathFiltration.mono (min_le_right _ _) _ (measurableSet_upperHit_event ha hS _)
    obtain ⟨h2, h3⟩ := optional_sampling_upto (martingale_exp hB measurable_coordinate θ)
      (memLp_exp_martingale hB θ (n : ℝ≥0)) (fun w => by have := w.2; fun_prop)
      (τ := fun w => hitTime a w.1) hEt (fun w hw => hw.2)
    have h4 : ∫⁻ w in E, ENNReal.ofReal
        (Real.exp (θ * w.1 (n : ℝ≥0) - θ ^ 2 * ((n : ℝ≥0) : ℝ) / 2)) ∂wienerMeasure
        = ∫⁻ w in E, ENNReal.ofReal (hitDensity a θ (hitTime a w.1)) ∂wienerMeasure := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_exp_martingale hB θ (n : ℝ≥0)).integrable one_le_two).integrableOn
        (Eventually.of_forall fun w => (Real.exp_pos _).le), ← h3,
        ofReal_integral_eq_lintegral_ofReal (h2.integrable one_le_two)
          (Eventually.of_forall fun w => (Real.exp_pos _).le)]
      refine setLIntegral_congr_fun hEm fun w hw => ?_
      simp only [hitDensity]
      rw [hw.1.1.2]
    rw [h4, hitMeasure, Measure.restrict_map (measurable_hitTime ha) (hS.inter measurableSet_Iic),
      lintegral_map hdm (measurable_hitTime ha), Measure.restrict_restrict
        (measurable_hitTime ha (hS.inter measurableSet_Iic))]
    congr 2
    ext w
    simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, Set.mem_preimage]
    tauto
  have hU : ⋃ n : ℕ, S ∩ Set.Iic (n : ℝ≥0) = S := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic, exists_and_left]
    exact ⟨fun h => h.1, fun h => ⟨h, exists_nat_ge t⟩⟩
  have hmono : Monotone fun n : ℕ => S ∩ Set.Iic (n : ℝ≥0) := fun m n hmn =>
    Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 (by exact_mod_cast hmn))
  have hL : {w | driftPath θ w ∈ upperHit a ∧ hitTime a (driftPath θ w).1 ∈ S}
      = ⋃ n : ℕ, {w | driftPath θ w ∈ upperHit a ∧
          hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)} := by
    ext w
    have hw := Set.ext_iff.1 hU (hitTime a (driftPath θ w).1)
    simp only [Set.mem_iUnion] at hw
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_left, hw]
  have hmono' : Monotone fun n : ℕ => {w | driftPath θ w ∈ upperHit a ∧
      hitTime a (driftPath θ w).1 ∈ S ∩ Set.Iic (n : ℝ≥0)} := fun m n hmn w hw =>
    ⟨hw.1, hmono hmn hw.2⟩
  rw [hL, hmono'.measure_iUnion]
  have hR : ∫⁻ t in S, ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a
      = ⨆ n : ℕ, ∫⁻ t in S ∩ Set.Iic (n : ℝ≥0),
          ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a := by
    have h5 := hmono.measure_iUnion
      (μ := (hitMeasure a).withDensity fun t => ENNReal.ofReal (hitDensity a θ t))
    rw [hU, withDensity_apply _ hS] at h5
    rw [h5]
    exact iSup_congr fun n => withDensity_apply _ (hS.inter measurableSet_Iic)
  rw [hR]
  exact iSup_congr key

/-- **Leaving through the lower boundary, with drift.** By symmetry the density is that of the
upper boundary with the drift `-θ`. -/
theorem drift_lower_law {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) {S : Set ℝ≥0}
    (hS : MeasurableSet S) :
    wienerMeasure {w | driftPath θ w ∈ lowerHit a ∧ hitTime a (driftPath θ w).1 ∈ S}
      = ∫⁻ t in S, ENNReal.ofReal (hitDensity a (-θ) t) ∂hitMeasure a := by
  rw [← drift_upper_law ha (-θ) hS]
  have hm : MeasurableSet
      {w | driftPath (-θ) w ∈ upperHit a ∧ hitTime a (driftPath (-θ) w).1 ∈ S} :=
    measurable_driftPath (-θ) (measurableSet_upperHit ha hS)
  conv_rhs => rw [← map_negPath_wienerMeasure, Measure.map_apply measurable_negPath hm]
  congr 1
  ext w
  have e : driftPath (-θ) (negPath w) = negPath (driftPath θ w) := by
    refine Subtype.ext (funext fun t => ?_)
    simp only [driftPath, negPath]
    ring
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, e, negPath_mem_upperHit]
  rw [show hitTime a (negPath (driftPath θ w)).1 = hitTime a (driftPath θ w).1 from hitTime_neg a _]

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Joint distributions of choice and response time

Strzalecki, *Stochastic Choice Theory*, Section 9.2 (pp. 122-124). The analyst observes a joint
distribution `ρ` on `A × T`, for a menu `A` and a set `T` of times.

* `timeLaw ρ`, `choiceLaw ρ`: the two marginals;
* `choiceAt ρ`: the conditional choice probabilities `ρ_t`, a regular conditional distribution;
* `IsChoiceGiven ρ κ`: `κ` is a version of `ρ_t`. The book assumes that every `ρ_t` can be computed.
  With continuous time `ρ_t` is determined for almost all `t` only, and `IsChoiceGiven` is the
  exact form of "`ρ_t(x) = κ t x`" (`isChoiceGiven_iff`);
* `accuracy`: Definition 9.4;
* `logitShare`: the logit probability `e^u / (e^u + e^(-u))` of Theorems 9.7 and 9.9.

For a binary menu `{ℓ, r}` the type of options is `Bool`, with `ℓ = true` and `r = false`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]

/-- The marginal distribution of the response time. -/
noncomputable def timeLaw (ρ : Measure (A × T)) : Measure T := ρ.map Prod.snd

/-- The marginal distribution of the choice. -/
noncomputable def choiceLaw (ρ : Measure (A × T)) : Measure A := ρ.map Prod.fst

/-- The conditional choice probabilities `ρ_t` (Strzalecki, p. 122): a regular conditional
distribution of the choice given the time. -/
noncomputable def choiceAt [StandardBorelSpace A] [Nonempty A] (ρ : Measure (A × T))
    [IsFiniteMeasure ρ] : Kernel T A := (ρ.map Prod.swap).condKernel

/-- `κ t x` is a version of the conditional probability `ρ_t(x)`: the probability of choosing `x`
at a time in `S` is the integral of `κ t x` over `S` with respect to the law of the response
time. -/
def IsChoiceGiven (ρ : Measure (A × T)) (κ : T → A → ℝ) : Prop :=
  (∀ x, Measurable fun t => κ t x) ∧ (∀ t x, 0 ≤ κ t x) ∧ ∀ x (S : Set T), MeasurableSet S →
    ρ ({x} ×ˢ S) = ∫⁻ t in S, ENNReal.ofReal (κ t x) ∂timeLaw ρ

/-- The law of the response time of a finite measure is finite. -/
theorem isFiniteMeasure_timeLaw (ρ : Measure (A × T)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (timeLaw ρ) := by
  unfold timeLaw
  infer_instance

/-- The probability of a set of times. -/
theorem timeLaw_apply (ρ : Measure (A × T)) {S : Set T} (hS : MeasurableSet S) :
    timeLaw ρ S = ρ (Set.univ ×ˢ S) := by
  rw [timeLaw, Measure.map_apply measurable_snd hS, Set.univ_prod]

/-- The probability of a set of options. -/
theorem choiceLaw_apply (ρ : Measure (A × T)) {B : Set A} (hB : MeasurableSet B) :
    choiceLaw ρ B = ρ (B ×ˢ Set.univ) := by
  rw [choiceLaw, Measure.map_apply measurable_fst hB, Set.prod_univ]

/-- The disintegration of `ρ` into the law of the response time and the conditional choice
probabilities `ρ_t`. -/
theorem measure_prod_eq_lintegral_choiceAt [StandardBorelSpace A] [Nonempty A]
    (ρ : Measure (A × T)) [IsFiniteMeasure ρ] {B : Set A} (hB : MeasurableSet B) {S : Set T}
    (hS : MeasurableSet S) : ρ (B ×ˢ S) = ∫⁻ t in S, choiceAt ρ t B ∂timeLaw ρ := by
  have h1 : (ρ.map Prod.swap).fst = timeLaw ρ := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    rfl
  have h2 := (ρ.map Prod.swap).disintegrate (ρ.map Prod.swap).condKernel
  have hf := isFiniteMeasure_timeLaw ρ
  have h3 := congrArg (fun μ : Measure (T × A) => μ (S ×ˢ B)) h2
  beta_reduce at h3
  rw [h1, Measure.compProd_apply_prod hS hB, Measure.map_apply measurable_swap (hS.prod hB),
    Set.preimage_swap_prod] at h3
  exact h3.symm

/-- The conditional choice probabilities `choiceAt ρ` are a version in the sense of
`IsChoiceGiven`. -/
theorem isChoiceGiven_choiceAt [StandardBorelSpace A] [Nonempty A] [MeasurableSingletonClass A]
    (ρ : Measure (A × T)) [IsFiniteMeasure ρ] :
    IsChoiceGiven ρ fun t x => (choiceAt ρ t).real {x} := by
  have hK : IsMarkovKernel (choiceAt ρ) := by unfold choiceAt; infer_instance
  refine ⟨fun x => ((choiceAt ρ).measurable_coe (measurableSet_singleton x)).ennreal_toReal,
    fun _ _ => measureReal_nonneg, fun x S hS => ?_⟩
  rw [measure_prod_eq_lintegral_choiceAt ρ (measurableSet_singleton x) hS]
  refine lintegral_congr fun t => ?_
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- `κ` is a version of the conditional choice probabilities if and only if it is measurable,
nonnegative and equal to `ρ_t` for almost all times `t`. -/
theorem isChoiceGiven_iff [StandardBorelSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [Countable A] (ρ : Measure (A × T)) [IsFiniteMeasure ρ] (κ : T → A → ℝ) :
    IsChoiceGiven ρ κ ↔ (∀ x, Measurable fun t => κ t x) ∧ (∀ t x, 0 ≤ κ t x) ∧
      ∀ᵐ t ∂timeLaw ρ, ∀ x, (choiceAt ρ t).real {x} = κ t x := by
  have hf := isFiniteMeasure_timeLaw ρ
  obtain ⟨h1, h2, h3⟩ := isChoiceGiven_choiceAt ρ
  constructor
  · rintro ⟨k1, k2, k3⟩
    refine ⟨k1, k2, ae_all_iff.2 fun x => ?_⟩
    have h := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := timeLaw ρ)
      (h1 x).ennreal_ofReal (k1 x).ennreal_ofReal
      fun S hS _ => (h3 x S hS).symm.trans (k3 x S hS)
    filter_upwards [h] with t ht
    exact (ENNReal.ofReal_eq_ofReal_iff (h2 t x) (k2 t x)).1 ht
  · rintro ⟨k1, k2, k3⟩
    refine ⟨k1, k2, fun x S hS => ?_⟩
    rw [h3 x S hS]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [k3] with t ht
    rw [ht x]

/-- If the time `t` has positive probability, `ρ_t(x)` is the elementary conditional
probability. -/
theorem choiceAt_of_timeLaw_ne_zero [StandardBorelSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSingletonClass T] (ρ : Measure (A × T))
    [IsFiniteMeasure ρ] {t : T} (ht : timeLaw ρ {t} ≠ 0) (x : A) :
    choiceAt ρ t {x} = ρ {(x, t)} / timeLaw ρ {t} := by
  have hf := isFiniteMeasure_timeLaw ρ
  have h := measure_prod_eq_lintegral_choiceAt ρ (measurableSet_singleton x)
    (measurableSet_singleton t)
  rw [Set.singleton_prod_singleton, lintegral_singleton] at h
  rw [h, ENNReal.mul_div_cancel_right ht (measure_ne_top _ _)]

/-- **Definition 9.4** (Strzalecki, p. 124). Accuracy in state `s` at time `t`: the conditional
probability `ρ^s_t(x_s)` of the correct option `x_s`, given the state and the response time. -/
noncomputable def accuracy {S : Type*} [StandardBorelSpace A] [Nonempty A]
    (ρ : S → Measure (A × T)) [∀ s, IsFiniteMeasure (ρ s)] (correct : S → A) (s : S) (t : T) : ℝ :=
  (choiceAt (ρ s) t).real {correct s}

/-- If a version of the conditional choice probabilities does not depend on time, the choice and
the time are independent: `ρ` is the product of its marginals, and the constant probabilities are
the marginal choice probabilities. -/
theorem isChoiceGiven_const [MeasurableSingletonClass A] [Countable A] {ρ : Measure (A × T)}
    [IsProbabilityMeasure ρ] {p : A → ℝ} (h : IsChoiceGiven ρ fun _ x => p x) :
    ρ = (choiceLaw ρ).prod (timeLaw ρ) ∧ ∀ x, (choiceLaw ρ).real {x} = p x := by
  have hT : IsProbabilityMeasure (timeLaw ρ) := by
    refine ⟨?_⟩
    rw [timeLaw_apply ρ MeasurableSet.univ, Set.univ_prod_univ, measure_univ]
  have hC : IsProbabilityMeasure (choiceLaw ρ) := by
    refine ⟨?_⟩
    rw [choiceLaw_apply ρ MeasurableSet.univ, Set.univ_prod_univ, measure_univ]
  obtain ⟨-, h2, h3⟩ := h
  have h4 : ∀ x, choiceLaw ρ {x} = ENNReal.ofReal (p x) := fun x => by
    rw [choiceLaw_apply ρ (measurableSet_singleton x), h3 x _ MeasurableSet.univ,
      lintegral_const, Measure.restrict_univ, measure_univ, mul_one]
  constructor
  · refine Measure.ext_prod_iff.2 ?_
    intro B S hB hS
    rw [Measure.prod_prod]
    have e : B ×ˢ S = ⋃ x ∈ B, {x} ×ˢ S := by
      ext ⟨x, t⟩; simp
    have e' : B = ⋃ x ∈ B, {x} := (Set.biUnion_of_singleton B).symm
    rw [e, measure_biUnion B.to_countable (fun x _ y _ hxy => ?_)
      fun x _ => (measurableSet_singleton x).prod hS]
    · conv_rhs => rw [e', measure_biUnion B.to_countable (fun x _ y _ hxy => by simpa using hxy)
        fun x _ => measurableSet_singleton x, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [h3 _ S hS, h4, setLIntegral_const]
    · rw [Function.onFun, Set.disjoint_left]
      rintro ⟨a, t⟩ ⟨h5, -⟩ ⟨h6, -⟩
      exact hxy (h5.symm.trans h6)
  · intro x
    rw [Measure.real, h4, ENNReal.toReal_ofReal (h2 (Classical.choice (by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have : (Set.univ : Set T) = ∅ := Set.eq_empty_of_isEmpty _
      have h5 := measure_univ (μ := timeLaw ρ)
      rw [this, measure_empty] at h5
      exact zero_ne_one h5)) x)]

/-! ## The logit probability -/

/-- The logit probability `e^u / (e^u + e^(-u))`. -/
noncomputable def logitShare (u : ℝ) : ℝ := Real.exp u / (Real.exp u + Real.exp (-u))

/-- The logit probability is positive. -/
theorem logitShare_pos (u : ℝ) : 0 < logitShare u := by unfold logitShare; positivity

/-- The probabilities of the two options add up to one. -/
theorem logitShare_add_neg (u : ℝ) : logitShare u + logitShare (-u) = 1 := by
  unfold logitShare
  rw [neg_neg, add_comm (Real.exp (-u)), ← add_div, div_self (by positivity)]

/-- The logit probability is below one. -/
theorem logitShare_lt_one (u : ℝ) : logitShare u < 1 := by
  have h1 := logitShare_add_neg u
  have h2 := logitShare_pos (-u)
  linarith

/-- At `u = 0` both options have probability one half. -/
theorem logitShare_zero : logitShare 0 = 1 / 2 := by
  norm_num [logitShare]

/-- The logit probability in the form `1 / (1 + e^(-2u))`. -/
theorem logitShare_eq (u : ℝ) : logitShare u = 1 / (1 + Real.exp (-(2 * u))) := by
  have h : Real.exp (-u) = Real.exp u * Real.exp (-(2 * u)) := by
    rw [← Real.exp_add]; ring_nf
  rw [logitShare, h, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The logit probability is strictly increasing. -/
theorem strictMono_logitShare : StrictMono logitShare := fun u v huv => by
  rw [logitShare_eq, logitShare_eq]
  have : Real.exp (-(2 * v)) < Real.exp (-(2 * u)) := Real.exp_lt_exp.2 (by linarith)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The logit probability is a continuous function. -/
theorem continuous_logitShare : Continuous logitShare := by
  unfold logitShare
  exact Real.continuous_exp.div (by fun_prop) fun u => by positivity

/-- The difference of the two logit probabilities is the hyperbolic tangent. -/
theorem logitShare_sub_neg (u : ℝ) : logitShare u - logitShare (-u) = Real.tanh u := by
  unfold logitShare
  rw [neg_neg, add_comm (Real.exp (-u)), ← sub_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq]
  field_simp

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The mean time to reach a constant boundary

The second half of Strzalecki, *Stochastic Choice Theory*, Theorem 9.7 (p. 127), on path space.
A Brownian motion with drift `θ` reaches the levels `±a`, `a > 0`, with probability one
(`ae_hits_const`), it leaves through the upper one with the logit probability `logitShare (θ a)`
(`upper_const`), and the mean time is `(a / θ) tanh (θ a)`, or `a²` if `θ = 0`
(`integral_hitTime_const`). The means come from the martingales `W t` and `W t ^ 2 - t`, stopped at
the hitting time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The path with drift is known at time `t` up to time `t`. -/
theorem measurable_driftPath_apply (θ : ℝ) (t : ℝ≥0) :
    Measurable[pathFiltration t] fun w : PathSpace => (driftPath θ w).1 t :=
  (stronglyAdapted_bmFiltration measurable_coordinate t).measurable.add_const _

/-- Whether the capped hitting time of the path with drift is at most `s` is known at time
`s`. -/
theorem measurableSet_drift_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t s : ℝ≥0) :
    MeasurableSet[pathFiltration s] {w : PathSpace | cappedHit a (driftPath θ w).1 t ≤ s} :=
  measurableSet_cappedHit_le (X := fun t (w : PathSpace) => (driftPath θ w).1 t)
    (fun w => isClosed_hitSet ha (driftPath θ w).2)
    (measurableSet_exists_hit (measurable_driftPath_apply θ) (fun w => (driftPath θ w).2) ha) t s

/-- The capped hitting time of the path with drift is a random variable. -/
theorem measurable_drift_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    Measurable fun w : PathSpace => cappedHit a (driftPath θ w).1 t :=
  measurable_of_Iic fun s => pathFiltration.le s _ (measurableSet_drift_cappedHit ha θ t s)

/-- The square of Brownian motion at a fixed time is square integrable. -/
theorem memLp_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal W P) (t : ℝ≥0) : MemLp (fun ω => W t ω ^ 2 - (t : ℝ)) 2 P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hm := hB.aemeasurable t
  have h4 : MemLp (W t) 4 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp (by norm_num)
  have h2 : MemLp (fun ω => W t ω ^ 2) 2 P := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h5 := h4.integrable_norm_pow (by norm_num)
    refine h5.congr (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [Even.pow_abs (by decide), ← pow_mul]
  exact h2.sub (memLp_const _)

/-- Brownian motion stopped at the capped hitting time has mean zero. -/
theorem integral_stopped_coordinate {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    Integrable (fun w : PathSpace => w.1 (cappedHit a (driftPath θ w).1 t)) wienerMeasure ∧
      ∫ w : PathSpace, w.1 (cappedHit a (driftPath θ w).1 t) ∂wienerMeasure = 0 := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  obtain ⟨h1, h2⟩ := optional_sampling_upto (martingale_bm hB measurable_coordinate) (T := t)
    (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two (fun w => w.2)
    (τ := fun w => cappedHit a (driftPath θ w).1 t) (E := Set.univ)
    (fun s => by rw [Set.univ_inter]; exact measurableSet_drift_cappedHit ha θ t s)
    (fun w _ => cappedHit_le _ _ _)
  rw [Measure.restrict_univ] at h1 h2
  exact ⟨h1.integrable one_le_two, h2.trans (hB.integral_eval t)⟩

/-- The mean of the square of Brownian motion stopped at the capped hitting time is the mean of
that time. -/
theorem integral_stopped_coordinate_sq {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    ∫ w : PathSpace, (w.1 (cappedHit a (driftPath θ w).1 t) ^ 2
      - (cappedHit a (driftPath θ w).1 t : ℝ)) ∂wienerMeasure = 0 := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have h2 := (optional_sampling_upto (martingale_bm_sq_sub hB measurable_coordinate) (T := t)
    (memLp_sq_sub hB t) (fun w => (w.2.pow 2).sub NNReal.continuous_coe)
    (τ := fun w => cappedHit a (driftPath θ w).1 t) (E := Set.univ)
    (fun s => by rw [Set.univ_inter]; exact measurableSet_drift_cappedHit ha θ t s)
    (fun w _ => cappedHit_le _ _ _)).2
  rw [Measure.restrict_univ] at h2
  rw [h2, integral_sub (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_sq
    (integrable_const _)]
  have h3 := integral_increment_sq hB 0 t
  have h4 : ∀ᵐ w ∂wienerMeasure, w.1 0 = 0 := hB.eval_zero_ae_eq_zero
  have h5 : ∫ w : PathSpace, w.1 t ^ 2 ∂wienerMeasure = t := by
    rw [NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [h4] with w hw
    rw [hw, sub_zero]
  rw [h5]
  simp

/-- The capped hitting time is an integrable random variable. -/
theorem integrable_drift_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    Integrable (fun w : PathSpace => (cappedHit a (driftPath θ w).1 t : ℝ)) wienerMeasure := by
  have hP := isProbabilityMeasure_wienerMeasure
  refine Integrable.of_bound
    (measurable_drift_cappedHit ha θ t).coe_nnreal_real.aestronglyMeasurable (t : ℝ)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.2 (cappedHit_le _ _ _)

/-- Almost every path with drift starts at zero. -/
theorem ae_driftPath_zero (θ : ℝ) : ∀ᵐ w ∂wienerMeasure, (driftPath θ w).1 0 = 0 := by
  filter_upwards [isPreBrownianReal_coordinate.eval_zero_ae_eq_zero] with w hw
  simp only [driftPath, NNReal.coe_zero, mul_zero, add_zero]
  exact hw

/-- The drift times the mean capped hitting time is the mean of the stopped process. -/
theorem drift_mul_integral_cappedHit {a : ℝ≥0 → ℝ} (ha : Continuous a) (θ : ℝ) (t : ℝ≥0) :
    θ * ∫ w : PathSpace, (cappedHit a (driftPath θ w).1 t : ℝ) ∂wienerMeasure
      = ∫ w : PathSpace, (driftPath θ w).1 (cappedHit a (driftPath θ w).1 t) ∂wienerMeasure := by
  obtain ⟨h1, h2⟩ := integral_stopped_coordinate ha θ t
  have h3 := integral_add h1 ((integrable_drift_cappedHit ha θ t).const_mul θ)
  rw [h2, zero_add, integral_const_mul] at h3
  exact h3.symm

/-- The mean capped hitting time of the levels `±a` is bounded, uniformly in the cap. -/
theorem exists_bound_cappedHit {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∃ C : ℝ, ∀ t, ∫ w : PathSpace, (cappedHit (fun _ => a) (driftPath θ w).1 t : ℝ)
      ∂wienerMeasure ≤ C := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hb : ∀ t, ∀ᵐ w ∂wienerMeasure,
      |(driftPath θ w).1 (cappedHit (fun _ => a) (driftPath θ w).1 t)| ≤ a := fun t => by
    filter_upwards [ae_driftPath_zero θ] with w hw
    exact abs_cappedHit_le continuous_const (driftPath θ w).2 (by rw [hw, abs_zero]; exact ha.le) t
  rcases eq_or_ne θ 0 with rfl | hθ
  · refine ⟨a ^ 2, fun t => ?_⟩
    have h1 := integral_stopped_coordinate_sq (a := fun _ => a) continuous_const 0 t
    have e : ∀ w : PathSpace, (driftPath 0 w).1 = w.1 := fun w => by
      funext s; simp [driftPath]
    simp only [e] at h1 hb ⊢
    have hi := integrable_drift_cappedHit (a := fun _ => a) continuous_const 0 t
    simp only [e] at hi
    by_cases hsq : Integrable
        (fun w : PathSpace => w.1 (cappedHit (fun _ => a) w.1 t) ^ 2) wienerMeasure
    · rw [integral_sub hsq hi, sub_eq_zero] at h1
      rw [← h1]
      calc ∫ w : PathSpace, w.1 (cappedHit (fun _ => a) w.1 t) ^ 2 ∂wienerMeasure
          ≤ ∫ _w : PathSpace, a ^ 2 ∂wienerMeasure := by
            refine integral_mono_ae hsq (integrable_const _) ?_
            filter_upwards [hb t] with w hw
            exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
        _ = a ^ 2 := by simp
    · refine absurd ?_ hsq
      refine Integrable.of_bound (C := a ^ 2) ?_ ?_
      · have h5 := (integral_stopped_coordinate (a := fun _ => a) continuous_const 0 t).1
        simp only [e] at h5
        exact h5.aestronglyMeasurable.pow 2
      · filter_upwards [hb t] with w hw
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
  · refine ⟨a / |θ|, fun t => ?_⟩
    have h1 := drift_mul_integral_cappedHit (a := fun _ => a) continuous_const θ t
    have h2 : |∫ w : PathSpace, (driftPath θ w).1 (cappedHit (fun _ => a) (driftPath θ w).1 t)
        ∂wienerMeasure| ≤ a := by
      have h3 : ∀ᵐ w ∂wienerMeasure,
          ‖(driftPath θ w).1 (cappedHit (fun _ => a) (driftPath θ w).1 t)‖ ≤ a := hb t
      simpa using norm_integral_le_of_norm_le_const h3
    rw [← h1, abs_mul] at h2
    rw [le_div_iff₀ (abs_pos.2 hθ), mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans h2

/-- **A constant boundary is reached with probability one**, whatever the drift. -/
theorem ae_hits_const {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∀ᵐ w ∂wienerMeasure, Hits (fun _ => a) (driftPath θ w).1 := by
  have hP := isProbabilityMeasure_wienerMeasure
  obtain ⟨C, hC⟩ := exists_bound_cappedHit ha θ
  set N : Set PathSpace := {w | ¬ Hits (fun _ => a) (driftPath θ w).1} with hN
  have hNm : MeasurableSet N :=
    (measurable_driftPath θ (measurableSet_hits continuous_const)).compl
  have h1 : ∀ n : ℕ, (n : ℝ) * wienerMeasure.real N ≤ C := fun n => by
    refine le_trans ?_ (hC n)
    calc (n : ℝ) * wienerMeasure.real N = ∫ w, N.indicator (fun _ => (n : ℝ)) w ∂wienerMeasure := by
          rw [integral_indicator_const _ hNm, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).indicator hNm)
            (integrable_drift_cappedHit continuous_const θ n) fun w => ?_
          by_cases hw : w ∈ N
          · rw [Set.indicator_of_mem hw]
            simp only
            rw [cappedHit_of_not_hits hw]
            simp
          · rw [Set.indicator_of_notMem hw]
            exact NNReal.coe_nonneg _
  have h2 : wienerMeasure.real N = 0 := by
    by_contra hne
    have hpos : 0 < wienerMeasure.real N := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / wienerMeasure.real N)
    rw [div_lt_iff₀ hpos] at hn
    exact absurd (h1 n) (not_le.2 hn)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2

/-- The path with drift leaves through the upper or the lower level. -/
theorem ae_upper_or_lower {a : ℝ} (ha : 0 < a) (θ : ℝ) : ∀ᵐ w ∂wienerMeasure,
    driftPath θ w ∈ upperHit (fun _ => a) ∨ driftPath θ w ∈ lowerHit fun _ => a := by
  filter_upwards [ae_hits_const ha θ, ae_driftPath_zero θ] with w hw h0
  have h1 := abs_eq_boundary continuous_const (driftPath θ w).2
    (by rw [h0, abs_zero]; exact ha.le) hw
  rcases abs_choice ((driftPath θ w).1 (hitTime (fun _ => a) (driftPath θ w).1)) with h | h
  · exact Or.inl ⟨hw, h.symm.trans h1⟩
  · exact Or.inr ⟨hw, by change _ = -a; linarith⟩

/-- **Gambler's ruin**: with drift `θ` the upper level `a` is reached before `-a` with the logit
probability `e^(θ a) / (e^(θ a) + e^(-θ a))`, and the lower one with the complementary
probability. -/
theorem upper_const {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    wienerMeasure.real {w | driftPath θ w ∈ upperHit fun _ => a} = logitShare (θ * a) ∧
      wienerMeasure.real {w | driftPath θ w ∈ lowerHit fun _ => a} = logitShare (-(θ * a)) := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hc : Continuous fun _ : ℝ≥0 => a := continuous_const
  have hu := drift_upper_law hc θ MeasurableSet.univ
  have hl := drift_lower_law hc θ MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Measure.restrict_univ] at hu hl
  set I : ℝ≥0∞ := ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ ^ 2 * t / 2)))
    ∂hitMeasure fun _ => a with hI
  have hfac : ∀ c : ℝ, c ^ 2 = θ ^ 2 →
      ∫⁻ t, ENNReal.ofReal (hitDensity (fun _ => a) c t) ∂hitMeasure (fun _ => a)
        = ENNReal.ofReal (Real.exp (c * a)) * I := fun c hc => by
    rw [hI, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hitDensity, hc]
    ring_nf
  rw [hfac θ rfl] at hu
  rw [hfac (-θ) (by ring)] at hl
  have hmu : MeasurableSet {w | driftPath θ w ∈ upperHit fun _ => a} :=
    measurable_driftPath θ (measurableSet_upperHit_self hc)
  have hml : MeasurableSet {w | driftPath θ w ∈ lowerHit fun _ => a} :=
    measurable_driftPath θ (measurableSet_lowerHit_self hc)
  have hdis : Disjoint {w | driftPath θ w ∈ upperHit fun _ => a}
      {w | driftPath θ w ∈ lowerHit fun _ => a} := by
    rw [Set.disjoint_left]
    rintro w ⟨-, h1⟩ ⟨-, h2⟩
    have := h1.symm.trans h2
    linarith
  have hsum : wienerMeasure.real {w | driftPath θ w ∈ upperHit fun _ => a}
      + wienerMeasure.real {w | driftPath θ w ∈ lowerHit fun _ => a} = 1 := by
    rw [← measureReal_union hdis hml]
    have h1 : {w | driftPath θ w ∈ upperHit fun _ => a} ∪ {w | driftPath θ w ∈ lowerHit fun _ => a}
        =ᵐ[wienerMeasure] Set.univ := by
      rw [ae_eq_univ, ← mem_ae_iff]
      exact ae_upper_or_lower ha θ
    rw [measureReal_congr h1]
    simp
  have hu' : wienerMeasure.real {w | driftPath θ w ∈ upperHit fun _ => a}
      = Real.exp (θ * a) * I.toReal := by
    rw [Measure.real, hu, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hl' : wienerMeasure.real {w | driftPath θ w ∈ lowerHit fun _ => a}
      = Real.exp (-(θ * a)) * I.toReal := by
    rw [Measure.real, hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul]
  rw [hu', hl'] at hsum ⊢
  have h1 : I.toReal = 1 / (Real.exp (θ * a) + Real.exp (-(θ * a))) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [h1]
  unfold logitShare
  rw [neg_neg, add_comm (Real.exp (-(θ * a))) (Real.exp (θ * a))]
  exact ⟨mul_one_div _ _, mul_one_div _ _⟩

/-- The mean time to reach `±a` with drift `θ`: `(a / θ) tanh (θ a)`, and its limit `a²` for
`θ = 0`. -/
noncomputable def meanHit (θ a : ℝ) : ℝ := if θ = 0 then a ^ 2 else a / θ * Real.tanh (θ * a)

/-- **The mean time to reach the levels `±a`** is finite and equal to `meanHit θ a`. -/
theorem integral_hitTime_const {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable (fun w : PathSpace => (hitTime (fun _ => a) (driftPath θ w).1 : ℝ)) wienerMeasure ∧
      ∫ w : PathSpace, (hitTime (fun _ => a) (driftPath θ w).1 : ℝ) ∂wienerMeasure
        = meanHit θ a := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hc : Continuous fun _ : ℝ≥0 => a := continuous_const
  obtain ⟨C, hC⟩ := exists_bound_cappedHit ha θ
  set τ : PathSpace → ℝ≥0 := fun w => hitTime (fun _ => a) (driftPath θ w).1 with hτ
  set g : ℕ → PathSpace → ℝ≥0 := fun n w => cappedHit (fun _ => a) (driftPath θ w).1 n with hg
  have hτm : Measurable τ := (measurable_hitTime hc).comp (measurable_driftPath θ)
  have hgm : ∀ n, Measurable (g n) := fun n => measurable_drift_cappedHit hc θ n
  have hgi : ∀ n, Integrable (fun w => (g n w : ℝ)) wienerMeasure := fun n =>
    integrable_drift_cappedHit hc θ n
  have heq : ∀ᵐ w ∂wienerMeasure, ∀ᶠ n : ℕ in atTop, g n w = τ w := by
    filter_upwards [ae_hits_const ha θ] with w hw
    obtain ⟨N, hN⟩ := exists_nat_ge (τ w)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact cappedHit_eq (isClosed_hitSet hc (driftPath θ w).2) hw
      (hN.trans (by exact_mod_cast hn))
  have hle : ∀ n, ∀ᵐ w ∂wienerMeasure, g n w ≤ τ w := fun n => by
    filter_upwards [ae_hits_const ha θ] with w hw
    exact cappedHit_le_hitTime (isClosed_hitSet hc (driftPath θ w).2) hw _
  have hτi : Integrable (fun w => (τ w : ℝ)) wienerMeasure := by
    refine ⟨hτm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ w, ‖(τ w : ℝ)‖ₑ ∂wienerMeasure
        ≤ liminf (fun n => ∫⁻ w, ‖(g n w : ℝ)‖ₑ ∂wienerMeasure) atTop := by
      refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun n => (hgm n).coe_nnreal_real.enorm)
      refine lintegral_congr_ae ?_
      filter_upwards [heq] with w hw
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [hw] with n hn
      rw [hn]
    refine lt_of_le_of_lt (h1.trans (liminf_le_of_le (by isBoundedDefault) (a := ENNReal.ofReal C)
      fun b hb => ?_)) ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hgi n)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.norm_eq]
    exact hC n
  refine ⟨hτi, ?_⟩
  have hlim1 : Tendsto (fun n => ∫ w, (g n w : ℝ) ∂wienerMeasure) atTop
      (𝓝 (∫ w, (τ w : ℝ) ∂wienerMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => (τ w : ℝ))
      (fun n => (hgi n).aestronglyMeasurable) hτi (fun n => ?_) ?_
    · filter_upwards [hle n] with w hw
      rw [NNReal.norm_eq]
      exact NNReal.coe_le_coe.2 hw
    · filter_upwards [heq] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with n hn
      rw [hn]
  have hXm : ∀ n, AEStronglyMeasurable (fun w => (driftPath θ w).1 (g n w)) wienerMeasure :=
    fun n => ((integral_stopped_coordinate hc θ n).1.add
      ((hgi n).const_mul θ)).aestronglyMeasurable
  have hb : ∀ n, ∀ᵐ w ∂wienerMeasure, |(driftPath θ w).1 (g n w)| ≤ a := fun n => by
    filter_upwards [ae_driftPath_zero θ] with w hw
    exact abs_cappedHit_le hc (driftPath θ w).2 (by rw [hw, abs_zero]; exact ha.le) _
  have hlimX : ∀ᵐ w ∂wienerMeasure, Tendsto (fun n => (driftPath θ w).1 (g n w)) atTop
      (𝓝 ((driftPath θ w).1 (τ w))) := by
    filter_upwards [heq] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw] with n hn
    rw [hn]
  have habs : ∀ᵐ w ∂wienerMeasure, |(driftPath θ w).1 (τ w)| = a := by
    filter_upwards [ae_hits_const ha θ, ae_driftPath_zero θ] with w hw h0
    exact abs_eq_boundary hc (driftPath θ w).2 (by rw [h0, abs_zero]; exact ha.le) hw
  unfold meanHit
  split_ifs with hθ
  · subst hθ
    have e : ∀ w : PathSpace, (driftPath 0 w).1 = w.1 := fun w => by
      funext s; simp [driftPath]
    have h1 : ∀ n : ℕ, ∫ w : PathSpace, ((driftPath 0 w).1 (g n w)) ^ 2 ∂wienerMeasure
        = ∫ w, (g n w : ℝ) ∂wienerMeasure := fun n => by
      have h2 := integral_stopped_coordinate_sq hc 0 n
      have hsq : Integrable (fun w => ((driftPath 0 w).1 (g n w)) ^ 2) wienerMeasure := by
        refine Integrable.of_bound (C := a ^ 2) ((hXm n).pow 2) ?_
        filter_upwards [hb n] with w hw
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
      have h3 := integral_sub hsq (hgi n)
      have h4 : ∫ w : PathSpace, (((driftPath 0 w).1 (g n w)) ^ 2 - (g n w : ℝ))
          ∂wienerMeasure = 0 := by
        refine Eq.trans ?_ h2
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [e, hg]
      linarith
    have hlim2 : Tendsto (fun n => ∫ w, ((driftPath 0 w).1 (g n w)) ^ 2 ∂wienerMeasure) atTop
        (𝓝 (∫ w, ((driftPath 0 w).1 (τ w)) ^ 2 ∂wienerMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => a ^ 2)
        (fun n => (hXm n).pow 2) (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [hb n] with w hw
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
      · filter_upwards [hlimX] with w hw
        exact hw.pow 2
    simp only [h1] at hlim2
    rw [tendsto_nhds_unique hlim1 hlim2]
    have h3 : (fun w => ((driftPath 0 w).1 (τ w)) ^ 2) =ᵐ[wienerMeasure] fun _ => a ^ 2 := by
      filter_upwards [habs] with w hw
      rw [← sq_abs, hw]
    rw [integral_congr_ae h3]
    simp
  · have hlim2 : Tendsto (fun n => ∫ w, (driftPath θ w).1 (g n w) ∂wienerMeasure) atTop
        (𝓝 (∫ w, (driftPath θ w).1 (τ w) ∂wienerMeasure)) :=
      tendsto_integral_of_dominated_convergence (fun _ => a) hXm (integrable_const _)
        (fun n => by filter_upwards [hb n] with w hw; exact hw) hlimX
    have h1 : ∀ n : ℕ, ∫ w, (driftPath θ w).1 (g n w) ∂wienerMeasure
        = θ * ∫ w, (g n w : ℝ) ∂wienerMeasure := fun n =>
      (drift_mul_integral_cappedHit hc θ n).symm
    simp only [h1] at hlim2
    have h2 := tendsto_nhds_unique (hlim1.const_mul θ) hlim2
    obtain ⟨hu, hl⟩ := upper_const ha θ
    have hmu : MeasurableSet {w | driftPath θ w ∈ upperHit fun _ => a} :=
      measurable_driftPath θ (measurableSet_upperHit_self hc)
    have hml : MeasurableSet {w | driftPath θ w ∈ lowerHit fun _ => a} :=
      measurable_driftPath θ (measurableSet_lowerHit_self hc)
    have h3 : (fun w => (driftPath θ w).1 (τ w)) =ᵐ[wienerMeasure] fun w =>
        {w | driftPath θ w ∈ upperHit fun _ => a}.indicator (fun _ => a) w
          - {w | driftPath θ w ∈ lowerHit fun _ => a}.indicator (fun _ => a) w := by
      filter_upwards [ae_upper_or_lower ha θ] with w hw
      rcases hw with hw | hw
      · have h4 : w ∉ {w | driftPath θ w ∈ lowerHit fun _ => a} := fun h => by
          have := hw.2.symm.trans h.2
          linarith
        rw [Set.indicator_of_mem (by exact hw), Set.indicator_of_notMem h4, sub_zero]
        exact hw.2
      · have h4 : w ∉ {w | driftPath θ w ∈ upperHit fun _ => a} := fun h => by
          have := h.2.symm.trans hw.2
          linarith
        rw [Set.indicator_of_notMem h4, Set.indicator_of_mem (by exact hw), zero_sub]
        exact hw.2
    rw [integral_congr_ae h3, integral_sub ((integrable_const _).indicator hmu)
      ((integrable_const _).indicator hml), integral_indicator_const _ hmu,
      integral_indicator_const _ hml, hu, hl, smul_eq_mul, smul_eq_mul, ← sub_mul,
      logitShare_sub_neg] at h2
    rw [div_mul_eq_mul_div, eq_div_iff hθ]
    linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The drift-diffusion model with a time-dependent boundary

Strzalecki, *Stochastic Choice Theory*, Sections 9.4 and 9.5 (pp. 126-129).

* `ddmSignal`: equation (9.5), `M t = t δ + σ B t` (`claim_9_4_signal_law`);
* `InducedBy`: a joint distribution of choice and time is induced by a process and a boundary;
* `IsDDMPlus`: **Definition 9.8**, the time-dependent drift-diffusion model;
* `theorem_9_9`: at almost every time `t` the conditional probability of `ℓ` is the logit
  probability with `δ b(t) / σ²`;
* `isDDMPlus_exists`, `isDDMPlus_unique`: a bounded continuous boundary has exactly one
  distribution;
* `corollary_9_9_decreasing_accuracy`: a decreasing boundary gives decreasing accuracy.

**Hypotheses.** Theorem 9.9 is printed for an arbitrary boundary `b : T → ℝ₊`. It needs `b` to be
continuous, with `b 0 > 0`: see `BoundaryCounterexamples`. That the boundary is reached with
probability one is part of the statement that `ρ` is a probability distribution on `A × T`. The
boundary may reach zero later (a collapsing boundary). With continuous time, `ρ_t` is determined
for almost every `t` only, with respect to the distribution of the response time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Equation (9.5)** (Strzalecki, p. 126): the cumulative signal `M t = t δ + σ B t`. -/
def ddmSignal (B : ℝ≥0 → Ω → ℝ) (δ σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := t * δ + σ * B t ω

/-- The signal of equation (9.5) has the law `N(t δ, t σ²)` (Strzalecki, p. 126). -/
theorem claim_9_4_signal_law {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (δ σ : ℝ) (t : ℝ≥0) :
    HasLaw (ddmSignal B δ σ t) (gaussianReal (t * δ) (.mk (σ ^ 2) (sq_nonneg σ) * t)) P := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (hB.toIsPreBrownianReal.hasLaw_eval t) σ)
    (t * δ)
  simp only [mul_zero, zero_add] at h
  exact h

/-- The joint distribution `ρ` of choice and time is induced by the process `M` and the boundary
`b`: `τ` is the first time at which `|M t| ≥ b t`, it is finite almost surely, the choice `χ` is a
random variable, `ℓ` (`true`) if `M τ = b τ` and `r` (`false`) if `M τ = -b τ`, and `ρ` is the law
of `(χ, τ)`. As in the book, nothing is said about the choice when `M τ` is neither `b τ` nor
`-b τ`. -/
def InducedBy (ρ : Measure (Bool × ℝ≥0)) (b : ℝ≥0 → ℝ) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ χ : Ω → Bool, AEMeasurable χ P ∧ (∀ᵐ ω ∂P, Hits b (M · ω)) ∧
    (∀ᵐ ω ∂P, M (hitTime b (M · ω)) ω = b (hitTime b (M · ω)) → χ ω = true) ∧
    (∀ᵐ ω ∂P, M (hitTime b (M · ω)) ω = -b (hitTime b (M · ω)) → χ ω = false) ∧
    ρ = P.map fun ω => (χ ω, hitTime b (M · ω))

/-- **Definition 9.8** (Strzalecki, p. 128). The probability distribution `ρ` on `{ℓ, r} × [0, ∞)`
has a time-dependent drift-diffusion representation, `ρ ∼ DDM⁺(δ, σ, b)`: it is induced by the
boundary `b` and the signal `M t = δ t + σ B t` of a Brownian motion `B`. -/
def IsDDMPlus (ρ : Measure (Bool × ℝ≥0)) (δ σ : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P ∧ (∀ t, Measurable (B t)) ∧
      InducedBy ρ b P (ddmSignal B δ σ)

/-! ## Reduction to path space -/

/-- A Brownian motion is almost surely equal, at all times together, to a measurable process all
of whose paths are continuous. -/
theorem exists_continuous_modification {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) : ∃ Φ : Ω → PathSpace, Measurable Φ ∧
      P.map Φ = wienerMeasure ∧ ∀ᵐ ω ∂P, (Φ ω).1 = (B · ω) := by
  classical
  set N : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact hB.cont
  set B' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else B t ω with hB'
  have hc : ∀ ω, Continuous fun t => B' t ω := fun ω => by
    by_cases h : ω ∈ N
    · simp only [hB', h, ↓reduceIte]
      exact continuous_const
    · simp only [hB', h, ↓reduceIte]
      by_contra hn
      exact h (subset_toMeasurable _ _ hn)
  have hm' : ∀ t, Measurable (B' t) := fun t => Measurable.ite hNm measurable_const (hm t)
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hpre : IsPreBrownianReal B' P := hB.toIsPreBrownianReal.congr fun t => by
    filter_upwards [hae] with ω hω
    simp only [hB', hω, ↓reduceIte]
  refine ⟨pathOf B' hc, measurable_pathOf hm' hc, map_pathOf_eq_wienerMeasure hpre hm' hc, ?_⟩
  filter_upwards [hae] with ω hω
  funext t
  simp only [pathOf, hB', hω, ↓reduceIte]

/-- Dividing a path and a boundary by the same positive number does not change whether the
boundary is reached. -/
theorem hits_scale {σ : ℝ} (hσ : 0 < σ) {b m m' : ℝ≥0 → ℝ} (h : ∀ t, m t = σ * m' t) :
    Hits b m ↔ Hits (fun t => b t / σ) m' := by
  simp only [Hits, h, abs_mul, abs_of_pos hσ, div_le_iff₀ hσ, mul_comm σ]

/-- Dividing a path and a boundary by the same positive number does not change the hitting
time. -/
theorem hitTime_scale {σ : ℝ} (hσ : 0 < σ) {b m m' : ℝ≥0 → ℝ} (h : ∀ t, m t = σ * m' t) :
    hitTime b m = hitTime (fun t => b t / σ) m' := by
  simp only [hitTime, h, abs_mul, abs_of_pos hσ, div_le_iff₀ hσ, mul_comm σ]

/-- A path that reaches a continuous nonnegative boundary, positive at the start, is almost surely
off zero at that time: the upper and the lower boundary are reached at different points. -/
theorem ae_boundary_pos {a : ℝ≥0 → ℝ} (ha : Continuous a) (h0 : 0 < a 0) (hn : ∀ t, 0 ≤ a t)
    (θ : ℝ) : ∀ᵐ w ∂wienerMeasure, Hits a (driftPath θ w).1 →
      0 < a (hitTime a (driftPath θ w).1) := by
  have hP := isProbabilityMeasure_wienerMeasure
  set z : ℝ≥0 := sInf {t | a t = 0} with hz
  have hcl : IsClosed {t | a t = 0} := isClosed_eq ha continuous_const
  have hnull : z ≠ 0 → ∀ᵐ w ∂wienerMeasure, (driftPath θ w).1 z ≠ 0 := fun hz0 => by
    have h1 := isPreBrownianReal_coordinate.hasLaw_eval z
    have h2 : NullSingletonClass (gaussianReal 0 z) := nullSingletonClass_gaussianReal hz0
    have h3 : wienerMeasure {w | w.1 z = -(θ * z)} = 0 := by
      have h4 : (gaussianReal 0 z) {-(θ * z)} = 0 := measure_singleton _
      rw [← h1.map_eq,
        Measure.map_apply (measurable_coordinate z) (measurableSet_singleton _)] at h4
      exact h4
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with w hw hw2
    refine hw ?_
    simp only [driftPath] at hw2
    linarith
  by_cases hz0 : z = 0
  · refine Eventually.of_forall fun w _ => lt_of_le_of_ne (hn _) fun h => ?_
    have h1 : a z = 0 := hcl.csInf_mem ⟨_, h.symm⟩ (OrderBot.bddBelow _)
    rw [hz0] at h1
    exact h0.ne' h1
  · filter_upwards [hnull hz0] with w hw hh
    refine lt_of_le_of_ne (hn _) fun h => hw ?_
    have h1 : a z = 0 := hcl.csInf_mem ⟨_, h.symm⟩ (OrderBot.bddBelow _)
    have h2 : z ≤ hitTime a (driftPath θ w).1 := csInf_le (OrderBot.bddBelow _) h.symm
    have h3 : hitTime a (driftPath θ w).1 ≤ z := hitTime_le (by rw [h1]; exact abs_nonneg _)
    have h4 := le_antisymm h2 h3
    by_cases hs : (driftPath θ w).1 0 = 0 ∨ |(driftPath θ w).1 0| ≤ a 0
    · have h5 := abs_eq_boundary ha (driftPath θ w).2
        (by rcases hs with hs | hs
            · rw [hs, abs_zero]; exact h0.le
            · exact hs) hh
      rw [← h4, h1] at h5
      exact abs_eq_zero.1 h5
    · push Not at hs
      have h5 : hitTime a (driftPath θ w).1 ≤ 0 := hitTime_le hs.2.le
      rw [← h4] at h5
      exact absurd (nonpos_iff_eq_zero.1 h5) hz0

/-- **The time-dependent model on path space.** If `ρ ∼ DDM⁺(δ, σ, b)` with a continuous
nonnegative boundary, positive at the start, then the boundary `b / σ` is reached almost surely by
Brownian motion with drift `δ / σ`, and `ρ` gives `ℓ` and `r` with a time in `S` the probabilities
of leaving through the upper and the lower boundary at such a time. -/
theorem isDDMPlus_path_law {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) :
    (∀ᵐ w ∂wienerMeasure, Hits (fun t => b t / σ) (driftPath (δ / σ) w).1) ∧
    ∀ S : Set ℝ≥0, MeasurableSet S →
      ρ ({true} ×ˢ S) = wienerMeasure {w | driftPath (δ / σ) w ∈ upperHit (fun t => b t / σ) ∧
        hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 ∈ S} ∧
      ρ ({false} ×ˢ S) = wienerMeasure {w | driftPath (δ / σ) w ∈ lowerHit (fun t => b t / σ) ∧
        hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 ∈ S} := by
  obtain ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, hhit, hup, hlow, hmap⟩ := h
  obtain ⟨Φ, hΦm, hΦ, hΦB⟩ := exists_continuous_modification hB hBm
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have ha0 : 0 < a 0 := div_pos h0 hσ
  have han : ∀ t, 0 ≤ a t := fun t => div_nonneg (hn t) hσ.le
  have hscale : ∀ᵐ ω ∂P, ∀ t, ddmSignal B δ σ t ω = σ * (driftPath θ (Φ ω)).1 t := by
    filter_upwards [hΦB] with ω hω t
    simp only [ddmSignal, driftPath, hω, hθ]
    field_simp
    ring
  have hset : ∀ E : Set PathSpace, MeasurableSet E → wienerMeasure E = P (Φ ⁻¹' E) := fun E hE => by
    rw [← hΦ, Measure.map_apply hΦm hE]
  have hhits : ∀ᵐ w ∂wienerMeasure, Hits a (driftPath θ w).1 := by
    have hE : MeasurableSet {w : PathSpace | Hits a (driftPath θ w).1} :=
      measurable_driftPath θ (measurableSet_hits hac)
    rw [ae_iff]
    refine (hset _ hE.compl).trans (ae_iff.1 ?_)
    filter_upwards [hhit, hscale] with ω h1 h2
    exact (hits_scale hσ h2).1 h1
  refine ⟨hhits, fun S hS => ?_⟩
  have hpos : ∀ᵐ ω ∂P, Hits a (driftPath θ (Φ ω)).1 →
      0 < a (hitTime a (driftPath θ (Φ ω)).1) :=
    ae_of_ae_map hΦm.aemeasurable (by rw [hΦ]; exact ae_boundary_pos hac ha0 han θ)
  have hzero : ∀ᵐ ω ∂P, (driftPath θ (Φ ω)).1 0 = 0 :=
    ae_of_ae_map hΦm.aemeasurable (by rw [hΦ]; exact ae_driftPath_zero θ)
  have hall : ∀ᵐ ω ∂P, hitTime b (ddmSignal B δ σ · ω) = hitTime a (driftPath θ (Φ ω)).1 ∧
      (χ ω = true ↔ driftPath θ (Φ ω) ∈ upperHit a) ∧
      (χ ω = false ↔ driftPath θ (Φ ω) ∈ lowerHit a) := by
    filter_upwards [hhit, hup, hlow, hscale, hpos, hzero] with ω k1 k2 k3 k4 k5 k6
    have e1 := hitTime_scale (b := b) hσ k4
    have k7 : Hits a (driftPath θ (Φ ω)).1 := (hits_scale hσ k4).1 k1
    have k8 := abs_eq_boundary hac (driftPath θ (Φ ω)).2 (by rw [k6, abs_zero]; exact ha0.le) k7
    have k9 := k5 k7
    rw [e1, k4] at k2 k3
    set T := hitTime a (driftPath θ (Φ ω)).1 with hT
    have e2 : b T = σ * a T := by rw [ha]; field_simp
    rw [e2] at k2 k3
    refine ⟨e1, ?_⟩
    simp only [upperHit, lowerHit, Set.mem_ofPred_eq, k7, true_and]
    rw [← hT]
    rcases abs_choice ((driftPath θ (Φ ω)).1 T) with h1 | h1
    · have h2 : (driftPath θ (Φ ω)).1 T = a T := h1.symm.trans k8
      have h3 := k2 (by rw [h2])
      refine ⟨by simp [h2, h3], ?_⟩
      rw [h3, h2]
      constructor
      · intro h4; exact absurd h4 (by decide)
      · intro h4; linarith
    · have h2 : (driftPath θ (Φ ω)).1 T = -a T := by linarith
      have h3 := k3 (by rw [h2]; ring)
      refine ⟨?_, by simp [h2, h3]⟩
      rw [h3, h2]
      constructor
      · intro h4; exact absurd h4 (by decide)
      · intro h4; linarith
  have hpair : AEMeasurable (fun ω => (χ ω, hitTime b (ddmSignal B δ σ · ω))) P := by
    refine hχ.prodMk ⟨fun ω => hitTime a (driftPath θ (Φ ω)).1,
      (measurable_hitTime hac).comp ((measurable_driftPath θ).comp hΦm), ?_⟩
    filter_upwards [hall] with ω hω using hω.1
  have hmeas : ∀ x : Bool, ρ ({x} ×ˢ S)
      = P {ω | χ ω = x ∧ hitTime b (ddmSignal B δ σ · ω) ∈ S} := fun x => by
    rw [hmap, Measure.map_apply_of_aemeasurable hpair ((measurableSet_singleton x).prod hS)]
    rfl
  constructor
  · refine (hmeas _).trans (Eq.trans ?_
      (hset _ (measurable_driftPath θ (measurableSet_upperHit hac hS))).symm)
    refine measure_congr ?_
    filter_upwards [hall] with ω hω
    refine propext ?_
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hω.1, hω.2.1]
  · refine (hmeas _).trans (Eq.trans ?_
      (hset _ (measurable_driftPath θ (measurableSet_lowerHit hac hS))).symm)
    refine measure_congr ?_
    filter_upwards [hall] with ω hω
    refine propext ?_
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [hω.1, hω.2.2]

/-- The probability of a set of times is the sum over the two options. -/
theorem timeLaw_bool (ρ : Measure (Bool × ℝ≥0)) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    timeLaw ρ S = ρ ({true} ×ˢ S) + ρ ({false} ×ˢ S) := by
  rw [timeLaw_apply ρ hS, ← measure_union ?_ ((measurableSet_singleton _).prod hS)]
  · congr 1
    ext ⟨x, t⟩
    cases x <;> simp
  · rw [Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨h1, -⟩ ⟨h2, -⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- Two measures on `{ℓ, r} × T` that agree on each option and each set of times are equal. -/
theorem measure_bool_ext {ρ ρ' : Measure (Bool × ℝ≥0)} (h : ∀ (x : Bool) (S : Set ℝ≥0),
    MeasurableSet S → ρ ({x} ×ˢ S) = ρ' ({x} ×ˢ S)) : ρ = ρ' := by
  refine Measure.ext fun E hE => ?_
  have e : E = ({true} ×ˢ {t | (true, t) ∈ E}) ∪ ({false} ×ˢ {t | (false, t) ∈ E}) := by
    ext ⟨x, t⟩
    cases x <;> simp
  have hm : ∀ x : Bool, MeasurableSet {t | (x, t) ∈ E} := fun x => measurable_prodMk_left hE
  have hd : Disjoint ({true} ×ˢ {t | (true, t) ∈ E} : Set (Bool × ℝ≥0))
      ({false} ×ˢ {t | (false, t) ∈ E}) := by
    rw [Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨h1, -⟩ ⟨h2, -⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  rw [e, measure_union hd ((measurableSet_singleton _).prod (hm _)),
    measure_union hd ((measurableSet_singleton _).prod (hm _)), h _ _ (hm _), h _ _ (hm _)]

/-- **The distribution of the response time** in the time-dependent model is the distribution of
the first time at which Brownian motion with drift `δ / σ` reaches the boundary `b / σ`. -/
theorem isDDMPlus_timeLaw {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) :
    timeLaw ρ = wienerMeasure.map
      fun w => hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 := by
  obtain ⟨hh, hlaw⟩ := isDDMPlus_path_law hσ hb h0 hn h
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have ha0 : 0 < a 0 := div_pos h0 hσ
  have hpos := ae_boundary_pos hac ha0 (fun t => div_nonneg (hn t) hσ.le) θ
  refine Measure.ext fun S hS => ?_
  have hm : MeasurableSet {w | driftPath θ w ∈ lowerHit a ∧
      hitTime a (driftPath θ w).1 ∈ S} := measurable_driftPath θ (measurableSet_lowerHit hac hS)
  have hm' : Measurable fun w => hitTime a (driftPath θ w).1 :=
    (measurable_hitTime hac).comp (measurable_driftPath θ)
  rw [timeLaw_bool ρ hS, (hlaw S hS).1, (hlaw S hS).2, ← measure_union₀ hm.nullMeasurableSet,
    Measure.map_apply hm' hS]
  · refine measure_congr ?_
    filter_upwards [hh, ae_driftPath_zero θ] with w hw h1
    refine propext ?_
    change (_ ∧ _ ∨ _ ∧ _) ↔ _ ∈ S
    rw [← or_and_right]
    refine and_iff_right ?_
    have h2 := abs_eq_boundary hac (driftPath θ w).2 (by rw [h1, abs_zero]; exact ha0.le) hw
    rcases abs_choice ((driftPath θ w).1 (hitTime a (driftPath θ w).1)) with h3 | h3
    · exact Or.inl ⟨hw, h3.symm.trans h2⟩
    · exact Or.inr ⟨hw, by linarith⟩
  · refine measure_mono_null ?_ (ae_iff.1 hpos)
    rintro w ⟨⟨h1, -⟩, h2, -⟩ h3
    have h4 := h3 h1.1
    have h5 := h1.2.symm.trans h2.2
    linarith

/-- Multiplying the drift, the noise and the boundary by the same positive number does not change
the distribution of choice and time. -/
theorem isDDMPlus_scale {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} {c : ℝ} (hc : 0 < c)
    (h : IsDDMPlus ρ δ σ b) : IsDDMPlus ρ (c * δ) (c * σ) fun t => c * b t := by
  obtain ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, hhit, hup, hlow, hmap⟩ := h
  have hs : ∀ ω t, ddmSignal B (c * δ) (c * σ) t ω = c * ddmSignal B δ σ t ω := fun ω t => by
    simp only [ddmSignal]; ring
  have e : (fun t => c * b t / c) = b := by funext t; field_simp
  have hτ : ∀ ω, hitTime (fun t => c * b t) (ddmSignal B (c * δ) (c * σ) · ω)
      = hitTime b (ddmSignal B δ σ · ω) := fun ω => by
    rw [hitTime_scale hc (hs ω), e]
  refine ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hhit] with ω hω
    rw [hits_scale hc (hs ω), e]
    exact hω
  · filter_upwards [hup] with ω hω h1
    rw [hτ, hs] at h1
    exact hω (mul_left_cancel₀ hc.ne' h1)
  · filter_upwards [hlow] with ω hω h1
    rw [hτ, hs, ← mul_neg] at h1
    exact hω (mul_left_cancel₀ hc.ne' h1)
  · simp only [hτ]
    exact hmap

/-- Exchanging the two options changes the sign of the drift. -/
theorem isDDMPlus_swap {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ}
    (hb : Continuous b) (h : IsDDMPlus ρ δ σ b) :
    IsDDMPlus (ρ.map (Prod.map not id)) (-δ) σ b := by
  obtain ⟨hρ, Ω, mΩ, P, B, hB, hBm, χ, hχ, hhit, hup, hlow, hmap⟩ := h
  have hs : ∀ ω t, ddmSignal (-B) (-δ) σ t ω = -ddmSignal B δ σ t ω := fun ω t => by
    simp only [ddmSignal, Pi.neg_apply]; ring
  have hτ : ∀ ω, hitTime b (ddmSignal (-B) (-δ) σ · ω) = hitTime b (ddmSignal B δ σ · ω) :=
    fun ω => by simp only [hitTime, hs, abs_neg]
  have hm : Measurable (Prod.map not id : Bool × ℝ≥0 → Bool × ℝ≥0) :=
    (measurable_of_countable not).prodMap measurable_id
  have hae : AEMeasurable (fun ω => (χ ω, hitTime b (ddmSignal B δ σ · ω))) P := by
    obtain ⟨Φ, hΦm, -, hΦB⟩ := exists_continuous_modification hB hBm
    have hX : ∀ t, Measurable fun ω => t * δ + σ * (Φ ω).1 t := fun t =>
      ((measurable_coordinate t).comp hΦm).const_mul σ |>.const_add _
    have hXc : ∀ ω, Continuous fun t : ℝ≥0 => (t : ℝ) * δ + σ * (Φ ω).1 t := fun ω =>
      (NNReal.continuous_coe.mul_const δ).add ((Φ ω).2.const_mul σ)
    refine hχ.prodMk ⟨_, (measurable_hitTime hb).comp (measurable_pathOf hX hXc), ?_⟩
    filter_upwards [hΦB] with ω hω
    simp only [Function.comp, pathOf, ddmSignal, hω]
  refine ⟨?_, Ω, mΩ, P, -B, hB.neg, fun t => (hBm t).neg, fun ω => !χ ω,
    (measurable_of_countable not).comp_aemeasurable hχ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · filter_upwards [hhit] with ω hω
    simp only [Hits, hs, abs_neg]
    exact hω
  · filter_upwards [hlow] with ω hω h1
    rw [hτ, hs] at h1
    simp [hω (by linarith)]
  · filter_upwards [hup] with ω hω h1
    rw [hτ, hs] at h1
    simp [hω (by linarith)]
  · simp only [hτ]
    rw [hmap, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hae]
    rfl

/-! ## Theorem 9.9 -/

/-- The conditional choice probabilities of Theorem 9.9: logit in `δ b(t) / σ²`. -/
noncomputable def ddmChoice (δ σ : ℝ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) (x : Bool) : ℝ :=
  if x then logitShare (δ * b t / σ ^ 2) else logitShare (-(δ * b t / σ ^ 2))

/-- **Theorem 9.9** (Fudenberg, Strack and Strzalecki; Strzalecki, p. 129). If
`ρ ∼ DDM⁺(δ, σ, b)`, with a continuous boundary `b ≥ 0` and `b 0 > 0`, then
`ρ_t(ℓ) = e^(δ b(t) / σ²) / (e^(δ b(t) / σ²) + e^(-δ b(t) / σ²))`. -/
theorem theorem_9_9 {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) :
    IsChoiceGiven ρ (ddmChoice δ σ b) := by
  obtain ⟨-, hlaw⟩ := isDDMPlus_path_law hσ hb h0 hn h
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have hup : ∀ S, MeasurableSet S →
      ρ ({true} ×ˢ S) = ∫⁻ t in S, ENNReal.ofReal (hitDensity a θ t) ∂hitMeasure a :=
    fun S hS => (hlaw S hS).1.trans (drift_upper_law hac θ hS)
  have hlow : ∀ S, MeasurableSet S →
      ρ ({false} ×ˢ S) = ∫⁻ t in S, ENNReal.ofReal (hitDensity a (-θ) t) ∂hitMeasure a :=
    fun S hS => (hlaw S hS).2.trans (drift_lower_law hac θ hS)
  have hd1 := (measurable_hitDensity hac θ).ennreal_ofReal
  have hd2 := (measurable_hitDensity hac (-θ)).ennreal_ofReal
  have hT : timeLaw ρ = (hitMeasure a).withDensity
      fun t => ENNReal.ofReal (hitDensity a θ t) + ENNReal.ofReal (hitDensity a (-θ) t) := by
    refine Measure.ext fun S hS => ?_
    rw [timeLaw_bool ρ hS, hup S hS, hlow S hS, withDensity_apply _ hS, lintegral_add_left hd1]
  have hκm : ∀ s : ℝ, Measurable fun t => logitShare (s * (δ * b t / σ ^ 2)) := fun s =>
    continuous_logitShare.measurable.comp (by have := hb.measurable; fun_prop)
  have hκ : ∀ x, Measurable fun t => ddmChoice δ σ b t x := fun x => by
    cases x
    · simpa [ddmChoice] using hκm (-1)
    · simpa [ddmChoice] using hκm 1
  have hshare : ∀ (c : ℝ) (t : ℝ≥0), c ^ 2 = θ ^ 2 → ENNReal.ofReal (hitDensity a c t)
      = (ENNReal.ofReal (hitDensity a c t) + ENNReal.ofReal (hitDensity a (-c) t))
        * ENNReal.ofReal (logitShare (c * a t)) := fun c t hc => by
    have p1 : ∀ c' : ℝ, 0 < hitDensity a c' t := fun c' => Real.exp_pos _
    rw [← ENNReal.ofReal_add (p1 _).le (p1 _).le, ← ENNReal.ofReal_mul (add_pos (p1 _) (p1 _)).le]
    congr 1
    have e1 : ∀ c' : ℝ, hitDensity a c' t = Real.exp (c' * a t) * Real.exp (-(c' ^ 2 * t / 2)) :=
      fun c' => by rw [hitDensity, sub_eq_add_neg, Real.exp_add]
    rw [e1, e1, logitShare, neg_sq, neg_mul]
    field_simp
  have harg : ∀ t, θ * a t = δ * b t / σ ^ 2 := fun t => by
    rw [hθ, ha]; field_simp
  refine ⟨hκ, fun t x => ?_, fun x S hS => ?_⟩
  · unfold ddmChoice
    split_ifs <;> exact (logitShare_pos _).le
  · have h5 := setLIntegral_withDensity_eq_setLIntegral_mul (hitMeasure a) (hd1.add hd2)
      (hκ x).ennreal_ofReal hS
    rw [hT]
    refine Eq.trans ?_ h5.symm
    cases x
    · rw [hlow S hS]
      refine lintegral_congr fun t => ?_
      refine (hshare (-θ) t (by ring)).trans ?_
      rw [neg_neg, add_comm, neg_mul, harg]
      simp [ddmChoice]
    · rw [hup S hS]
      refine lintegral_congr fun t => ?_
      refine (hshare θ t rfl).trans ?_
      rw [harg]
      simp [ddmChoice]

/-- **Theorem 9.9** for the conditional distribution: for almost every response time `t`, the
regular conditional probability `ρ_t(ℓ)` is the logit probability. -/
theorem theorem_9_9_conditional {ρ : Measure (Bool × ℝ≥0)} [IsFiniteMeasure ρ] {δ σ : ℝ}
    {b : ℝ≥0 → ℝ} (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t)
    (h : IsDDMPlus ρ δ σ b) : ∀ᵐ t ∂timeLaw ρ, (choiceAt ρ t).real {true}
      = Real.exp (δ * b t / σ ^ 2)
        / (Real.exp (δ * b t / σ ^ 2) + Real.exp (-(δ * b t / σ ^ 2))) := by
  have h1 := ((isChoiceGiven_iff ρ _).1 (theorem_9_9 hσ hb h0 hn h)).2.2
  filter_upwards [h1] with t ht
  exact ht true

/-- The distribution of the time-dependent model is determined by its parameters. -/
theorem isDDMPlus_unique {ρ ρ' : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ)
    (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b)
    (h' : IsDDMPlus ρ' δ σ b) : ρ = ρ' := by
  refine measure_bool_ext fun x S hS => ?_
  have h1 := (isDDMPlus_path_law hσ hb h0 hn h).2 S hS
  have h2 := (isDDMPlus_path_law hσ hb h0 hn h').2 S hS
  cases x
  · exact h1.2.trans h2.2.symm
  · exact h1.1.trans h2.1.symm

/-- A boundary with a finite upper bound is reached almost surely, whatever the drift. -/
theorem ae_hits_of_bounded {a : ℝ≥0 → ℝ} {K : ℝ} (hK : ∀ t, a t ≤ K) (θ : ℝ) :
    ∀ᵐ w ∂wienerMeasure, Hits a (driftPath θ w).1 := by
  filter_upwards [ae_hits_const (a := max K 1) (by positivity) θ] with w hw
  obtain ⟨t, ht⟩ := hw
  exact ⟨t, ((hK t).trans (le_max_left _ _)).trans ht⟩

/-- **Existence.** For every drift, every noise `σ > 0` and every continuous boundary that is
reached with probability one, there is a distribution `ρ ∼ DDM⁺(δ, σ, b)`. -/
theorem isDDMPlus_exists_of_hits {δ σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ) (hb : Continuous b)
    (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t)
    (hh : ∀ᵐ w ∂wienerMeasure, Hits (fun t => b t / σ) (driftPath (δ / σ) w).1) :
    ∃ ρ, IsDDMPlus ρ δ σ b := by
  classical
  have hP := isProbabilityMeasure_wienerMeasure
  set a : ℝ≥0 → ℝ := fun t => b t / σ with ha
  set θ : ℝ := δ / σ with hθ
  have hac : Continuous a := hb.div_const σ
  have han : ∀ t, 0 ≤ a t := fun t => div_nonneg (hn t) hσ.le
  set W : ℝ≥0 → PathSpace → ℝ := fun t w => w.1 t with hW
  have hB : IsBrownianReal W wienerMeasure :=
    ⟨isPreBrownianReal_coordinate, Eventually.of_forall fun w => w.2⟩
  have hscale : ∀ (w : PathSpace) t, ddmSignal W δ σ t w = σ * (driftPath θ w).1 t := fun w t => by
    simp only [ddmSignal, driftPath, hW, hθ]
    field_simp
    ring
  set χ : PathSpace → Bool := fun w => decide (driftPath θ w ∈ upperHit a) with hχ
  have hχm : Measurable χ := by
    refine measurable_to_bool ?_
    have e : χ ⁻¹' {true} = driftPath θ ⁻¹' upperHit a := by
      ext w; simp [hχ]
    rw [e]
    exact measurable_driftPath θ (measurableSet_upperHit_self hac)
  have hτ : (fun w => hitTime b (ddmSignal W δ σ · w)) = fun w => hitTime a (driftPath θ w).1 :=
    funext fun w => hitTime_scale hσ (hscale w)
  have hτm : Measurable fun w => hitTime b (ddmSignal W δ σ · w) := by
    rw [hτ]
    exact (measurable_hitTime hac).comp (measurable_driftPath θ)
  refine ⟨wienerMeasure.map fun w => (χ w, hitTime b (ddmSignal W δ σ · w)), ?_,
    PathSpace, inferInstance, wienerMeasure, W, hB, measurable_coordinate, χ,
    hχm.aemeasurable, ?_, ?_, ?_, rfl⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply (hχm.prodMk hτm) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · filter_upwards [hh] with w hw
    exact (hits_scale hσ (hscale w)).2 hw
  · filter_upwards [hh] with w hw h1
    rw [congrFun hτ w, hscale] at h1
    refine decide_eq_true ⟨hw, ?_⟩
    change _ = b _ / σ
    rw [← h1]
    field_simp
  · filter_upwards [hh, ae_boundary_pos hac (div_pos h0 hσ) han θ] with w hw h2 h1
    rw [congrFun hτ w, hscale] at h1
    refine decide_eq_false fun h3 => ?_
    have h4 := h2 hw
    have h5 : b (hitTime a (driftPath θ w).1) = σ * a (hitTime a (driftPath θ w).1) := by
      rw [ha]; field_simp
    rw [h3.2, h5] at h1
    have := mul_pos hσ h4
    linarith

/-- A bounded continuous boundary has a distribution `ρ ∼ DDM⁺(δ, σ, b)`. -/
theorem isDDMPlus_exists (δ : ℝ) {σ : ℝ} {b : ℝ≥0 → ℝ} (hσ : 0 < σ) (hb : Continuous b)
    (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) {K : ℝ} (hK : ∀ t, b t ≤ K) : ∃ ρ, IsDDMPlus ρ δ σ b :=
  isDDMPlus_exists_of_hits hσ hb h0 hn
    (ae_hits_of_bounded (K := K / σ) (fun t => div_le_div_of_nonneg_right (hK t) hσ.le) _)

/-- **A decreasing boundary gives decreasing accuracy** (Strzalecki, p. 129). For a drift
`δ > 0`, so that `ℓ` is the correct option, `ρ_t(ℓ)` is a decreasing function of the response
time `t`; it is strictly decreasing where the boundary is. For `δ < 0` the same holds for
`ρ_t(r)`. -/
theorem corollary_9_9_decreasing_accuracy {ρ : Measure (Bool × ℝ≥0)} {δ σ : ℝ} {b : ℝ≥0 → ℝ}
    (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0) (hn : ∀ t, 0 ≤ b t) (hanti : Antitone b)
    (h : IsDDMPlus ρ δ σ b) : IsChoiceGiven ρ (ddmChoice δ σ b) ∧
      (0 < δ → (Antitone fun t => ddmChoice δ σ b t true) ∧
        ∀ s t, b t < b s → ddmChoice δ σ b t true < ddmChoice δ σ b s true) ∧
      (δ < 0 → (Antitone fun t => ddmChoice δ σ b t false) ∧
        ∀ s t, b t < b s → ddmChoice δ σ b t false < ddmChoice δ σ b s false) := by
  have hs2 : 0 < σ ^ 2 := by positivity
  refine ⟨theorem_9_9 hσ hb h0 hn h, fun hδ => ⟨fun s t hst => ?_, fun s t hst => ?_⟩,
    fun hδ => ⟨fun s t hst => ?_, fun s t hst => ?_⟩⟩
  · simp only [ddmChoice, ↓reduceIte]
    refine strictMono_logitShare.monotone ?_
    have := hanti hst
    gcongr
  · simp only [ddmChoice, ↓reduceIte]
    refine strictMono_logitShare ?_
    gcongr
  · simp only [ddmChoice, Bool.false_eq_true, ↓reduceIte]
    refine strictMono_logitShare.monotone ?_
    rw [← neg_div, ← neg_div, ← neg_mul, ← neg_mul]
    have h1 := hanti hst
    have h2 : 0 < -δ := neg_pos.2 hδ
    gcongr
  · simp only [ddmChoice, Bool.false_eq_true, ↓reduceIte]
    refine strictMono_logitShare ?_
    rw [← neg_div, ← neg_div, ← neg_mul, ← neg_mul]
    have h2 : 0 < -δ := neg_pos.2 hδ
    gcongr

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The drift-diffusion model

Strzalecki, *Stochastic Choice Theory*, Section 9.4 (pp. 126-128).

* `IsDDM`: **Definition 9.6**, the drift-diffusion model with a constant boundary;
* `theorem_9_7`: the gambler's ruin theorem: parameters unique up to a common positive multiple,
  `ρ` a product measure, logit choice probabilities, and `E τ = (b / δ) tanh (b δ / σ²)`;
* `isDDM_exists`: every `δ`, `σ > 0`, `b > 0` has exactly one `ρ`;
* the claims on pp. 127-128: the link with the Wald model, the vacuity of the definition for a
  general process, the chronometric and the psychometric function, and choice tasks.

**Departure.** The formula for `E τ` is `0 / 0` at `δ = 0`. There the mean time is `b² / σ²`,
which is also the limit of the formula (`claim_9_4_mean_time_limit`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- **Definition 9.6** (Strzalecki, p. 126). The probability distribution `ρ` on `{ℓ, r} × [0, ∞)`
has a drift-diffusion representation, `ρ ∼ DDM(δ, σ, b)`: `σ, b > 0`, and `ρ` is induced by the
constant boundary `b` and the signal `M t = t δ + σ B t`. -/
def IsDDM (ρ : Measure (Bool × ℝ≥0)) (δ σ b : ℝ) : Prop :=
  0 < σ ∧ 0 < b ∧ IsDDMPlus ρ δ σ fun _ => b

/-! ## The function `tanh x / x` -/

/-- The function `tanh x / x`, with its limit `1` at `x = 0`. -/
noncomputable def tanhRatio (x : ℝ) : ℝ := if x = 0 then 1 else Real.tanh x / x

/-- The function `tanh x / x` is positive. -/
theorem tanhRatio_pos (x : ℝ) : 0 < tanhRatio x := by
  unfold tanhRatio
  split_ifs with h
  · exact one_pos
  · rcases lt_or_gt_of_ne h with h1 | h1
    · refine div_pos_of_neg_of_neg ?_ h1
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 h1) (Real.cosh_pos x)
    · refine div_pos ?_ h1
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 h1) (Real.cosh_pos x)

/-- The function `tanh x / x` depends on `|x|` only. -/
theorem tanhRatio_abs (x : ℝ) : tanhRatio |x| = tanhRatio x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]
    simp only [tanhRatio, neg_eq_zero, Real.tanh_neg, neg_div_neg_eq]

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.sinh / Real.cosh = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  convert! h using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]
  ring

/-- The function `tanh x / x` tends to `1` at zero. -/
theorem tendsto_tanh_div : Tendsto (fun x => Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_tanh 0)
  simp only [zero_add, Real.tanh_zero, sub_zero, smul_eq_mul, Real.cosh_zero] at h
  norm_num at h
  exact h.congr fun x => by ring

/-- The function `tanhRatio` is continuous at zero. -/
theorem continuousAt_tanhRatio_zero : ContinuousAt tanhRatio 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have e : tanhRatio 0 = 1 := by simp [tanhRatio]
  rw [e]
  refine tendsto_tanh_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ite_eq_right hx).symm

/-- The function `tanh x / x` is strictly decreasing for `x ≥ 0`. -/
theorem strictAntiOn_tanhRatio : StrictAntiOn tanhRatio (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | h
    · exact continuousAt_tanhRatio_zero.continuousWithinAt
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun x => Real.tanh x / x) x :=
        (hasDerivAt_tanh x).continuousAt.div continuousAt_id h.ne'
      refine h1.congr ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact (ite_eq_right hy.ne').symm
  · intro x hx
    rw [interior_Ici] at hx
    have h : 0 < x := hx
    have h1 := (hasDerivAt_tanh x).div (hasDerivAt_id x) h.ne'
    have h2 : HasDerivAt tanhRatio ((1 / Real.cosh x ^ 2 * x - Real.tanh x * 1) / x ^ 2) x := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact ite_eq_right hy.ne'
    rw [h2.deriv]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have h3 := Real.cosh_pos x
    have h4 : x < Real.sinh x * Real.cosh x := by
      have h5 : 2 * x < Real.sinh (2 * x) := Real.self_lt_sinh_iff.2 (by linarith)
      rw [Real.sinh_two_mul] at h5
      linarith
    rw [Real.tanh_eq_sinh_div_cosh, mul_one, sub_neg, one_div_mul_eq_div,
      div_lt_div_iff₀ (by positivity) h3]
    nlinarith [mul_lt_mul_of_pos_right h4 h3]

/-- The function `tanh x / x` is strictly decreasing in `|x|`. -/
theorem tanhRatio_lt {x y : ℝ} (h : |x| < |y|) : tanhRatio y < tanhRatio x := by
  rw [← tanhRatio_abs x, ← tanhRatio_abs y]
  exact strictAntiOn_tanhRatio (abs_nonneg x) (abs_nonneg y) h

/-- The mean hitting time in terms of `tanh x / x`. -/
theorem meanHit_eq (θ a : ℝ) : meanHit θ a = a ^ 2 * tanhRatio (θ * a) := by
  unfold meanHit tanhRatio
  by_cases hθ : θ = 0
  · simp [hθ]
  · by_cases ha : a = 0
    · simp [ha]
    · rw [ite_eq_right hθ, ite_eq_right (mul_ne_zero hθ ha)]
      field_simp

/-! ## The four parts of Theorem 9.7 -/

/-- The mean response time of `DDM(δ, σ, b)`: `(b / δ) tanh (b δ / σ²)`, and `b² / σ²` if
`δ = 0`. -/
noncomputable def ddmMeanTime (δ σ b : ℝ) : ℝ :=
  if δ = 0 then b ^ 2 / σ ^ 2 else b / δ * Real.tanh (b * δ / σ ^ 2)

/-- The mean response time in terms of `tanh x / x`. -/
theorem ddmMeanTime_eq {σ : ℝ} (hσ : 0 < σ) (δ b : ℝ) :
    ddmMeanTime δ σ b = (b / σ) ^ 2 * tanhRatio (δ * b / σ ^ 2) := by
  have e : δ / σ * (b / σ) = δ * b / σ ^ 2 := by field_simp
  rw [← e, ← meanHit_eq]
  unfold ddmMeanTime meanHit
  by_cases hδ : δ = 0
  · simp [hδ, div_pow]
  · rw [ite_eq_right hδ, ite_eq_right (div_ne_zero hδ hσ.ne'), e, mul_comm b δ]
    congr 1
    field_simp

variable {ρ : Measure (Bool × ℝ≥0)} {δ σ b : ℝ}

/-- **Theorem 9.7, choice probabilities** (Strzalecki, p. 127). The conditional choice
probabilities are logit in `δ b / σ²`, whatever the response time. -/
theorem theorem_9_7_choice (h : IsDDM ρ δ σ b) :
    IsChoiceGiven ρ fun _ x => ddmChoice δ σ (fun _ => b) 0 x :=
  theorem_9_9 h.1 continuous_const h.2.1 (fun _ => h.2.1.le) h.2.2

/-- **Theorem 9.7, product measure** (Strzalecki, p. 127). Choice and response time are
independent, and the probability of `ℓ` is `e^(δ b / σ²) / (e^(δ b / σ²) + e^(-δ b / σ²))`. -/
theorem theorem_9_7_product (h : IsDDM ρ δ σ b) :
    ρ = (choiceLaw ρ).prod (timeLaw ρ) ∧
      (choiceLaw ρ).real {true} = logitShare (δ * b / σ ^ 2) ∧
      (choiceLaw ρ).real {false} = logitShare (-(δ * b / σ ^ 2)) := by
  have hρ := h.2.2.1
  obtain ⟨h1, h2⟩ := isChoiceGiven_const (theorem_9_7_choice h)
  exact ⟨h1, by simpa [ddmChoice] using h2 true, by simpa [ddmChoice] using h2 false⟩

/-- **Theorem 9.7, mean time** (Strzalecki, p. 127). The response time is integrable, with mean
`(b / δ) tanh (b δ / σ²)`, or `b² / σ²` if `δ = 0`. -/
theorem theorem_9_7_mean (h : IsDDM ρ δ σ b) :
    Integrable (fun t : ℝ≥0 => (t : ℝ)) (timeLaw ρ) ∧
      ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ = ddmMeanTime δ σ b := by
  obtain ⟨hσ, hb, h⟩ := h
  have hT := isDDMPlus_timeLaw hσ continuous_const hb (fun _ => hb.le) h
  have hm : Measurable fun w : PathSpace => hitTime (fun _ => b / σ) (driftPath (δ / σ) w).1 :=
    (measurable_hitTime continuous_const).comp (measurable_driftPath _)
  have hc : AEStronglyMeasurable (fun t : ℝ≥0 => (t : ℝ))
      (wienerMeasure.map fun w => hitTime (fun _ => b / σ) (driftPath (δ / σ) w).1) :=
    NNReal.continuous_coe.aestronglyMeasurable
  obtain ⟨h1, h2⟩ := integral_hitTime_const (div_pos hb hσ) (δ / σ)
  rw [hT]
  refine ⟨(integrable_map_measure hc hm.aemeasurable).2 h1, ?_⟩
  rw [integral_map hm.aemeasurable hc, h2, meanHit_eq, ddmMeanTime_eq hσ]
  congr 2
  field_simp

/-- **Theorem 9.7, uniqueness** (Strzalecki, p. 127). Two triples of parameters represent the same
distribution if and only if they are equal up to a common positive multiple. -/
theorem theorem_9_7_unique (h : IsDDM ρ δ σ b) (δ' σ' b' : ℝ) :
    IsDDM ρ δ' σ' b' ↔ ∃ c : ℝ, 0 < c ∧ δ' = c * δ ∧ σ' = c * σ ∧ b' = c * b := by
  constructor
  · intro h'
    have h1 := (theorem_9_7_product h).2.1.symm.trans (theorem_9_7_product h').2.1
    have hx := strictMono_logitShare.injective h1
    have h2 := (theorem_9_7_mean h).2.symm.trans (theorem_9_7_mean h').2
    obtain ⟨hσ, hb, -⟩ := h
    obtain ⟨hσ', hb', -⟩ := h'
    rw [ddmMeanTime_eq hσ, ddmMeanTime_eq hσ', hx] at h2
    have h3 := mul_right_cancel₀ (tanhRatio_pos _).ne' h2
    have h4 : b / σ = b' / σ' :=
      (pow_left_inj₀ (div_pos hb hσ).le (div_pos hb' hσ').le two_ne_zero).1 h3
    refine ⟨σ' / σ, div_pos hσ' hσ, ?_, by field_simp, ?_⟩
    · have h5 : δ / σ * (b / σ) = δ' / σ' * (b' / σ') := by
        field_simp
        field_simp at hx
        exact hx
      rw [← h4] at h5
      have h6 := mul_right_cancel₀ (div_pos hb hσ).ne' h5
      field_simp at h6 ⊢
      linarith
    · field_simp at h4 ⊢
      linarith
  · rintro ⟨c, hc, rfl, rfl, rfl⟩
    exact ⟨mul_pos hc h.1, mul_pos hc h.2.1, isDDMPlus_scale hc h.2.2⟩

/-- **Theorem 9.7** (Gambler's Ruin Problem; Strzalecki, p. 127). If `ρ ∼ DDM(δ, σ, b)`, then the
parameters are unique up to a common positive multiple, `ρ` is a product measure, at almost every
`t` the conditional probability of `ℓ` is `e^(δ b / σ²) / (e^(δ b / σ²) + e^(-δ b / σ²))`, and
`E τ = (b / δ) tanh (b δ / σ²)`, read as `b² / σ²` if `δ = 0`. -/
theorem theorem_9_7 [IsFiniteMeasure ρ] (h : IsDDM ρ δ σ b) :
    (∀ δ' σ' b', IsDDM ρ δ' σ' b' ↔ ∃ c : ℝ, 0 < c ∧ δ' = c * δ ∧ σ' = c * σ ∧ b' = c * b) ∧
    ρ = (choiceLaw ρ).prod (timeLaw ρ) ∧
    (∀ᵐ t ∂timeLaw ρ, (choiceAt ρ t).real {true} = Real.exp (δ * b / σ ^ 2)
      / (Real.exp (δ * b / σ ^ 2) + Real.exp (-(δ * b / σ ^ 2)))) ∧
    Integrable (fun t : ℝ≥0 => (t : ℝ)) (timeLaw ρ) ∧
    (δ ≠ 0 → ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ = b / δ * Real.tanh (b * δ / σ ^ 2)) ∧
    (δ = 0 → ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ = b ^ 2 / σ ^ 2) := by
  obtain ⟨h1, h2⟩ := theorem_9_7_mean h
  refine ⟨theorem_9_7_unique h, (theorem_9_7_product h).1,
    theorem_9_9_conditional h.1 continuous_const h.2.1 (fun _ => h.2.1.le) h.2.2, h1,
    fun hδ => ?_, fun hδ => ?_⟩
  · rw [h2, ddmMeanTime, ite_eq_right hδ]
  · rw [h2, ddmMeanTime, ite_eq_left hδ]

/-- **Existence and uniqueness of the distribution.** All parameters `δ`, `σ > 0`, `b > 0` have
exactly one distribution `ρ ∼ DDM(δ, σ, b)`. -/
theorem isDDM_exists (δ : ℝ) {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) : ∃! ρ, IsDDM ρ δ σ b := by
  obtain ⟨ρ, hρ⟩ := isDDMPlus_exists δ hσ (b := fun _ => b) continuous_const hb (fun _ => hb.le)
    (K := b) fun _ => le_rfl
  exact ⟨ρ, ⟨hσ, hb, hρ⟩, fun ρ' h' =>
    isDDMPlus_unique hσ continuous_const hb (fun _ => hb.le) h'.2.2 hρ⟩

/-! ## The claims of Section 9.4 -/

/-- The mean time at `δ = 0` is the limit of the printed formula. -/
theorem claim_9_4_mean_time_limit {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun δ => b / δ * Real.tanh (b * δ / σ ^ 2)) (𝓝[≠] 0) (𝓝 (b ^ 2 / σ ^ 2)) := by
  have h1 : Tendsto (fun δ => (b / σ) ^ 2 * tanhRatio (δ * b / σ ^ 2)) (𝓝 0)
      (𝓝 ((b / σ) ^ 2 * 1)) := by
    refine Tendsto.const_mul _ ?_
    have h2 : Tendsto (fun δ : ℝ => δ * b / σ ^ 2) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun δ : ℝ => δ * b / σ ^ 2 := by fun_prop
      simpa using h3.tendsto 0
    have h4 := continuousAt_tanhRatio_zero.tendsto.comp h2
    have e : tanhRatio 0 = 1 := by simp [tanhRatio]
    rwa [e] at h4
  rw [mul_one, div_pow] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : ¬δ = 0)
  rw [← div_pow, ← ddmMeanTime_eq hσ, ddmMeanTime, ite_eq_right hδ]

/-- **The Wald model** (Strzalecki, p. 127): in the two states the drifts are `η` and `-η`. The
distribution in the second state is that of the first with the options exchanged, so the
probability of a correct choice is the same in both. -/
theorem claim_9_4_wald_link {ρ' : Measure (Bool × ℝ≥0)} {η : ℝ} (h : IsDDM ρ η σ b)
    (h' : IsDDM ρ' (-η) σ b) : ρ' = ρ.map (Prod.map not id) ∧
      (choiceLaw ρ').real {false} = (choiceLaw ρ).real {true} ∧ timeLaw ρ' = timeLaw ρ := by
  have h1 : ρ' = ρ.map (Prod.map not id) := isDDMPlus_unique h.1 continuous_const h.2.1
    (fun _ => h.2.1.le) h'.2.2 (isDDMPlus_swap continuous_const h.2.2)
  refine ⟨h1, ?_, ?_⟩
  · rw [(theorem_9_7_product h').2.2, (theorem_9_7_product h).2.1]
    congr 1
    ring
  · have hm : Measurable (Prod.map not id : Bool × ℝ≥0 → Bool × ℝ≥0) :=
      (measurable_of_countable not).prodMap measurable_id
    rw [h1, timeLaw, timeLaw, Measure.map_map measurable_snd hm]
    rfl

/-- **Constant accuracy** (Strzalecki, p. 127): the accuracy of Definition 9.4 does not depend on
the response time. In the state with drift `η > 0`, in which `ℓ` is correct, it is the logit
probability, above one half. -/
theorem claim_9_4_constant_accuracy {ρ : Bool → Measure (Bool × ℝ≥0)}
    [∀ s, IsFiniteMeasure (ρ s)] {η σ b : ℝ} (h1 : IsDDM (ρ true) η σ b)
    (h2 : IsDDM (ρ false) (-η) σ b) (s : Bool) :
    (∀ᵐ t ∂timeLaw (ρ s), accuracy ρ id s t = logitShare (η * b / σ ^ 2)) ∧
      (0 < η → 1 / 2 < logitShare (η * b / σ ^ 2)) := by
  constructor
  · cases s
    · have h3 := ((isChoiceGiven_iff _ _).1 (theorem_9_7_choice h2)).2.2
      filter_upwards [h3] with t ht
      refine (ht false).trans ?_
      simp only [ddmChoice, Bool.false_eq_true, ↓reduceIte]
      congr 1
      ring
    · have h3 := ((isChoiceGiven_iff _ _).1 (theorem_9_7_choice h1)).2.2
      filter_upwards [h3] with t ht
      refine (ht true).trans ?_
      simp only [ddmChoice, ↓reduceIte]
  · intro hη
    rw [← logitShare_zero]
    have := h1.1
    have := h1.2.1
    exact strictMono_logitShare (by positivity)

/-- **The chronometric function is decreasing in `|δ|`** (Strzalecki, p. 127): the mean response
time is strictly larger for the more difficult trial, that is, for the smaller `|δ|`. -/
theorem claim_9_4_chronometric {ρ' : Measure (Bool × ℝ≥0)} {δ' : ℝ} (h : IsDDM ρ δ σ b)
    (h' : IsDDM ρ' δ' σ b) (hδ : |δ| < |δ'|) :
    ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ' < ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw ρ := by
  have hσ := h.1
  have hb := h.2.1
  rw [(theorem_9_7_mean h).2, (theorem_9_7_mean h').2, ddmMeanTime_eq hσ, ddmMeanTime_eq hσ]
  refine mul_lt_mul_of_pos_left (tanhRatio_lt ?_) (by positivity)
  rw [abs_div, abs_mul, abs_div, abs_mul]
  have h1 : 0 < |b| := abs_pos.2 hb.ne'
  have h2 : 0 < |σ ^ 2| := abs_pos.2 (by positivity)
  gcongr

/-- **The psychometric and the chronometric function far from zero** (Figure 9.2; Strzalecki,
pp. 127-128): as `δ → ∞` the probability of `ℓ` tends to one and the mean time to zero. Both are
flat there, so the remark that one is flat where the other is steep, "and vice versa", describes
the region around `δ = 0` only. -/
theorem claim_9_4_large_drift {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) :
    Tendsto (fun δ => logitShare (δ * b / σ ^ 2)) atTop (𝓝 1) ∧
      Tendsto (fun δ => ddmMeanTime δ σ b) atTop (𝓝 0) := by
  constructor
  · have h1 : Tendsto (fun δ : ℝ => 2 * (δ * b / σ ^ 2)) atTop atTop := by
      have h2 : (0 : ℝ) < 2 * (b / σ ^ 2) := by positivity
      exact (tendsto_id.const_mul_atTop h2).congr fun δ => by simp only [id]; ring
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h4 := (tendsto_const_nhds (x := (1 : ℝ))).div (h3.const_add 1) (by norm_num)
    simp only [add_zero, div_one] at h4
    exact h4.congr fun δ => (logitShare_eq _).symm
  · refine squeeze_zero' (g := fun δ => b / δ) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    · refine Eventually.of_forall fun δ => ?_
      rw [ddmMeanTime_eq hσ]
      exact mul_nonneg (sq_nonneg _) (tanhRatio_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with δ hδ
      rw [ddmMeanTime, ite_eq_right hδ.ne']
      exact mul_le_of_le_one_right (by positivity) (Real.tanh_lt_one _).le

/-- **For a general process the definition is vacuous** (Strzalecki, p. 127). Every probability
distribution `ρ` on `{ℓ, r} × [0, ∞)` and every `b > 0`: some process with continuous paths
induces `ρ` with the constant boundary `b`. -/
theorem claim_9_4_vacuous (ρ : Measure (Bool × ℝ≥0)) {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ≥0 → Bool × ℝ≥0 → ℝ, (∀ t, Measurable (M t)) ∧ (∀ ω, Continuous fun t => M t ω) ∧
      InducedBy ρ (fun _ => b) ρ M := by
  classical
  set s : Bool → ℝ := fun x => if x then b else -b with hs
  have hsa : ∀ x, |s x| = b := fun x => by
    cases x <;> simp [hs, abs_of_pos hb]
  set M : ℝ≥0 → Bool × ℝ≥0 → ℝ := fun t ω =>
    if ω.2 = 0 then s ω.1 else s ω.1 * (t / ω.2) with hM
  have habs : ∀ t ω, |M t ω| = if ω.2 = 0 then b else b * (t / ω.2) := fun t ω => by
    simp only [hM]
    split_ifs
    · exact hsa _
    · rw [abs_mul, hsa, abs_of_nonneg (by positivity)]
  have hself : ∀ ω, M ω.2 ω = s ω.1 := fun ω => by
    simp only [hM]
    split_ifs with h
    · rfl
    · rw [div_self (by exact_mod_cast h), mul_one]
  have hle : ∀ t ω, b ≤ |M t ω| ↔ ω.2 ≤ t := fun t ω => by
    rw [habs]
    split_ifs with h
    · simp [h]
    · have h1 : (0 : ℝ) < ω.2 := by exact_mod_cast pos_iff_ne_zero.2 h
      rw [le_mul_iff_one_le_right hb, one_le_div h1]
      exact NNReal.coe_le_coe
  have hτ : ∀ ω, hitTime (fun _ => b) (M · ω) = ω.2 := fun ω => by
    simp only [hitTime, hle]
    exact csInf_Ici
  have hsm : Measurable s := measurable_of_countable s
  refine ⟨M, fun t => ?_, fun ω => ?_, Prod.fst, measurable_fst.aemeasurable, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun ω : Bool × ℝ≥0 => s ω.1 := hsm.comp measurable_fst
    have h2 : Measurable fun ω : Bool × ℝ≥0 => (ω.2 : ℝ) := measurable_snd.coe_nnreal_real
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) h1
      (h1.mul (h2.const_div _))
  · by_cases h : ω.2 = 0
    · simp only [hM, h, ↓reduceIte]
      exact continuous_const
    · simp only [hM, h, ↓reduceIte]
      fun_prop
  · exact Eventually.of_forall fun ω => ⟨ω.2, (hle _ _).2 le_rfl⟩
  · refine Eventually.of_forall fun ω h => ?_
    rw [hτ, hself] at h
    rcases ω with ⟨x, t⟩
    cases x
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      linarith
    · rfl
  · refine Eventually.of_forall fun ω h => ?_
    rw [hτ, hself] at h
    rcases ω with ⟨x, t⟩
    cases x
    · rfl
    · simp only [hs, ↓reduceIte] at h
      linarith
  · simp only [hτ]
    exact Measure.map_id.symm

/-- **Choice tasks** (Strzalecki, p. 128). If the drift in the menu `{x, y}` is the utility
difference `v x - v y`, the choice probabilities are Luce with the utility `2 b v / σ²`, and the
mean time depends on the utility difference only, being larger for closer utilities. -/
theorem claim_9_4_choice_tasks {X : Type*} {v : X → ℝ} {σ b : ℝ}
    {ρ : X → X → Measure (Bool × ℝ≥0)} (h : ∀ x y, IsDDM (ρ x y) (v x - v y) σ b) :
    (∀ x y, (choiceLaw (ρ x y)).real {true} = Real.exp (2 * b / σ ^ 2 * v x)
      / (Real.exp (2 * b / σ ^ 2 * v x) + Real.exp (2 * b / σ ^ 2 * v y))) ∧
    ∀ x y x' y', |v x - v y| < |v x' - v y'| →
      ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw (ρ x' y') < ∫ t : ℝ≥0, (t : ℝ) ∂timeLaw (ρ x y) := by
  refine ⟨fun x y => ?_, fun x y x' y' hxy => claim_9_4_chronometric (h x y) (h x' y') hxy⟩
  rw [(theorem_9_7_product (h x y)).2.1, logitShare_eq]
  have e : Real.exp (2 * b / σ ^ 2 * v y)
      = Real.exp (2 * b / σ ^ 2 * v x) * Real.exp (-(2 * ((v x - v y) * b / σ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, div_eq_div_iff (by positivity) (by positivity)]
  ring

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The time-dependent model: the boundary must be continuous and must be reached

Strzalecki, *Stochastic Choice Theory*, Definition 9.8 and Theorem 9.9 (pp. 128-129), are stated
for an arbitrary boundary `b : T → ℝ₊`. Two examples show what goes wrong.

* `theorem_9_9_printed_false`: the boundary is a large constant `K` before time 1 and zero from
  time 1 on. Many paths are then stopped at time 1 at a value that is neither `b` nor `-b`. If the
  agent chooses by the sign of the signal, as in the book, the printed formula gives
  `ρ_1(ℓ) = 1/2`, but with a positive drift `ℓ` is chosen more often than `r`. So the formula
  needs a boundary without jumps down.
* `theorem_9_9_undefined_choice`: with a jump down the definition does not determine the choice.
* `definition_9_8_no_distribution`: for the boundary `b t = 1 + t` and drift zero the boundary is
  not reached with positive probability, and there is no `ρ ∼ DDM⁺(0, 1, b)`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The boundary that is `K` before time 1 and zero afterwards. -/
noncomputable def jumpBoundary (K : ℝ) (t : ℝ≥0) : ℝ := if t < 1 then K else 0

/-- The coordinate process of path space is a Brownian motion. -/
theorem isBrownianReal_coordinate :
    IsBrownianReal (fun t (w : PathSpace) => w.1 t) wienerMeasure :=
  ⟨isPreBrownianReal_coordinate, Eventually.of_forall fun w => w.2⟩

/-- A path that does not reach `K` up to time 1 is stopped by the jump boundary at time 1. -/
theorem hitTime_jumpBoundary {K : ℝ} {m : ℝ≥0 → ℝ} (h : ¬∃ s ≤ (1 : ℝ≥0), K ≤ |m s|) :
    hitTime (jumpBoundary K) m = 1 := by
  refine le_antisymm (hitTime_le (by simp [jumpBoundary])) ?_
  refine le_csInf ⟨1, by simp [jumpBoundary]⟩ fun s hs => ?_
  by_contra hn
  rw [not_le] at hn
  refine h ⟨s, hn.le, ?_⟩
  simpa [jumpBoundary, hn] using hs

/-- The largest value of a path with drift up to time 1 is almost surely finite: it exceeds `K`
with a probability that tends to zero. -/
theorem exists_level_small {ε : ℝ≥0∞} (hε : 0 < ε) (θ : ℝ) : ∃ K : ℝ, 0 < K ∧
    wienerMeasure {w | ∃ s ≤ (1 : ℝ≥0), K ≤ |(driftPath θ w).1 s|} < ε := by
  have hP := isProbabilityMeasure_wienerMeasure
  set E : ℕ → Set PathSpace := fun n =>
    {w | ∃ s ≤ (1 : ℝ≥0), (n : ℝ) ≤ |(driftPath θ w).1 s|} with hE
  have hm : ∀ n, MeasurableSet (E n) := fun n => pathFiltration.le 1 _
    (measurableSet_exists_hit (X := fun t w => (driftPath θ w).1 t) (c := fun _ => (n : ℝ))
      (measurable_driftPath_apply θ) (fun w => (driftPath θ w).2) continuous_const 1)
  have hanti : Antitone E := fun n k hnk w ⟨s, hs, h⟩ =>
    ⟨s, hs, (Nat.cast_le.2 hnk).trans h⟩
  have hempty : ⋂ n, E n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    rw [Set.mem_iInter] at hw
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
      (driftPath θ w).2.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨s, hs, h⟩ := hw n
    exact absurd (h.trans (hC s ⟨bot_le, hs⟩)) (not_le.2 hn)
  have h1 := tendsto_measure_iInter_atTop (μ := wienerMeasure)
    (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h1
  obtain ⟨n, hn, h2⟩ := ((h1.eventually_lt_const hε).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast h2, hn⟩

/-- **Theorem 9.9 is false for a boundary with a jump** (Strzalecki, p. 129). With drift 1, noise 1
and a boundary that falls from a large `K` to zero at time 1, the distribution `ρ` in which the
agent chooses `ℓ` if the signal is positive is a time-dependent drift-diffusion model, but the
logit formula does not give its conditional choice probabilities. -/
theorem theorem_9_9_printed_false : ∃ (K : ℝ) (ρ : Measure (Bool × ℝ≥0)), 0 < K ∧
    IsDDMPlus ρ 1 1 (jumpBoundary K) ∧
    ρ = wienerMeasure.map (fun w => (decide (0 < (driftPath 1 w).1
      (hitTime (jumpBoundary K) (driftPath 1 w).1)),
      hitTime (jumpBoundary K) (driftPath 1 w).1)) ∧
    ¬ IsChoiceGiven ρ (ddmChoice 1 1 (jumpBoundary K)) := by
  classical
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  set X : ℝ≥0 → PathSpace → ℝ := fun t w => (driftPath 1 w).1 t with hX
  have hXm : ∀ t, Measurable (X t) := fun t =>
    (measurable_coordinate t).add_const _
  have hlaw := hB.hasLaw_eval 1
  set γ := gaussianReal 0 1 with hγ
  have hup : wienerMeasure {w | 0 < X 1 w} = γ (Set.Ioi (-1)) := by
    rw [← hlaw.map_eq, Measure.map_apply (measurable_coordinate 1) measurableSet_Ioi]
    congr 1
    ext w
    simp only [hX, driftPath, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, NNReal.coe_one]
    constructor <;> intro h <;> linarith
  have hlow : wienerMeasure {w | X 1 w ≤ 0} = γ (Set.Iic (-1)) := by
    rw [← hlaw.map_eq, Measure.map_apply (measurable_coordinate 1) measurableSet_Iic]
    congr 1
    ext w
    simp only [hX, driftPath, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, NNReal.coe_one]
    constructor <;> intro h <;> linarith
  have hsymm : γ (Set.Iic (-1)) = γ (Set.Ici 1) := by
    have h1 : γ.map (fun x => -x) = γ := by rw [hγ, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h1]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have hmid : 0 < γ (Set.Ioo (-1) 1) := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioo] at h1
    norm_num at h1
  have hsum : γ (Set.Ioi (-1)) = γ (Set.Ioo (-1) 1) + γ (Set.Ici 1) := by
    rw [← measure_union ?_ measurableSet_Ici]
    · congr 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h
        rcases lt_or_ge x 1 with h1 | h1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr h1
      · rintro (h | h)
        · exact h.1
        · linarith
    · rw [Set.disjoint_left]
      intro x h1 h2
      exact absurd h1.2 (not_lt.2 h2)
  obtain ⟨K, hK, hsmall⟩ := exists_level_small hmid 1
  set b := jumpBoundary K with hb
  set τ : PathSpace → ℝ≥0 := fun w => hitTime b (driftPath 1 w).1 with hτ
  set χ : PathSpace → Bool := fun w => decide (0 < X (τ w) w) with hχ
  set H : Set PathSpace := {w | ∃ s ≤ (1 : ℝ≥0), K ≤ |(driftPath 1 w).1 s|} with hH
  have hcK : Continuous fun _ : ℝ≥0 => K := continuous_const
  have hHm : MeasurableSet H := pathFiltration.le 1 _
    (measurableSet_exists_hit (X := X) (c := fun _ => K)
      (measurable_driftPath_apply 1) (fun w => (driftPath 1 w).2) continuous_const 1)
  have hτH : ∀ w ∉ H, τ w = 1 := fun w hw => hitTime_jumpBoundary hw
  have hτH' : ∀ w ∈ H, τ w = hitTime (fun _ => K) (driftPath 1 w).1 ∨ τ w = 1 := fun w hw => by
    have hle : τ w ≤ 1 := hitTime_le (by simp [hb, jumpBoundary])
    obtain ⟨s, hs, h⟩ := hw
    have hk : hitTime (fun _ => K) (driftPath 1 w).1 ≤ 1 := (hitTime_le h).trans hs
    have hkk := boundary_le_hitTime (isClosed_hitSet hcK (driftPath 1 w).2) ⟨s, h⟩
    rcases eq_or_lt_of_le hle with h1 | h1
    · exact Or.inr h1
    · refine Or.inl (le_antisymm (hitTime_le ?_) ?_)
      · refine le_trans ?_ hkk
        unfold b jumpBoundary
        split_ifs
        · exact le_rfl
        · exact hK.le
      · by_contra hn
        rw [not_le] at hn
        obtain ⟨r, hr, hr2⟩ := (csInf_lt_iff (OrderBot.bddBelow _)
          ⟨1, by simp [hb, jumpBoundary]⟩).1 (lt_min hn h1)
        rw [lt_min_iff] at hr2
        have h2 : K ≤ |(driftPath 1 w).1 r| := by simpa [hb, jumpBoundary, hr2.2] using hr
        exact absurd (hitTime_le h2) (not_le.2 hr2.1)
  have hτeq : τ = fun w => if w ∈ H then
      min (hitTime (fun _ => K) (driftPath 1 w).1) 1 else 1 := by
    funext w
    split_ifs with hw
    · have hle : τ w ≤ 1 := hitTime_le (by simp [hb, jumpBoundary])
      obtain ⟨s, hs, h⟩ := hw
      have hk : hitTime (fun _ => K) (driftPath 1 w).1 ≤ 1 := (hitTime_le h).trans hs
      rw [min_eq_left hk]
      rcases hτH' w ⟨s, hs, h⟩ with h1 | h1
      · exact h1
      · refine le_antisymm (hitTime_le ?_) (hk.trans h1.ge)
        refine le_trans ?_ (boundary_le_hitTime (isClosed_hitSet hcK (driftPath 1 w).2) ⟨s, h⟩)
        unfold b jumpBoundary
        split_ifs
        · exact le_rfl
        · exact hK.le
    · exact hτH w hw
  have hτm : Measurable τ := by
    rw [hτeq]
    exact Measurable.ite hHm (((measurable_hitTime hcK).comp (measurable_driftPath 1)).min
      measurable_const) measurable_const
  have hχm : Measurable χ := by
    have h1 : Measurable fun w => X (τ w) w := by
      have h2 := measurable_uncurry_of_continuous_of_measurable
        (u := X) (fun w => (driftPath 1 w).2) hXm
      exact h2.comp (hτm.prodMk measurable_id)
    refine measurable_to_bool ?_
    have e : χ ⁻¹' {true} = {w | 0 < X (τ w) w} := by ext w; simp [hχ]
    rw [e]
    exact measurableSet_lt measurable_const h1
  have hpair := hχm.prodMk hτm
  have hsig : ∀ (w : PathSpace) t, ddmSignal (fun t (w : PathSpace) => w.1 t) 1 1 t w
      = (driftPath 1 w).1 t := fun w t => by
    simp only [ddmSignal, driftPath]; ring
  have hzero : ∀ᵐ w ∂wienerMeasure, X 1 w ≠ 0 := by
    have h2 : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    have h4 : γ {-1} = 0 := measure_singleton _
    rw [← hlaw.map_eq,
      Measure.map_apply (measurable_coordinate 1) (measurableSet_singleton _)] at h4
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with w hw h5
    refine hw ?_
    change w.1 1 = -1
    simp only [hX, driftPath, NNReal.coe_one] at h5
    linarith
  refine ⟨K, wienerMeasure.map fun w => (χ w, τ w), hK, ⟨⟨?_⟩, PathSpace, inferInstance,
    wienerMeasure, fun t w => w.1 t, isBrownianReal_coordinate, measurable_coordinate, χ,
    hχm.aemeasurable, ?_, ?_, ?_, ?_⟩, rfl, fun hc => ?_⟩
  · rw [Measure.map_apply hpair MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · exact Eventually.of_forall fun w => ⟨1, by simp [jumpBoundary]⟩
  · filter_upwards [hzero] with w hw h1
    simp only [hsig] at h1
    change X (τ w) w = b (τ w) at h1
    refine decide_eq_true ?_
    rw [h1]
    have hle : τ w ≤ 1 := hitTime_le (by simp [hb, jumpBoundary])
    rcases eq_or_lt_of_le hle with h2 | h2
    · rw [h2] at h1
      exact absurd (h1.trans (by simp [hb, jumpBoundary])) hw
    · simpa [hb, jumpBoundary, h2] using hK
  · refine Eventually.of_forall fun w h1 => ?_
    simp only [hsig] at h1
    change X (τ w) w = -b (τ w) at h1
    refine decide_eq_false ?_
    rw [h1, not_lt, neg_nonpos]
    unfold b jumpBoundary
    split_ifs
    · exact hK.le
    · exact le_rfl
  · simp only [hsig]
    rfl
  · obtain ⟨-, -, h3⟩ := hc
    have h1 := h3 true {1} (measurableSet_singleton _)
    have h2 := h3 false {1} (measurableSet_singleton _)
    rw [lintegral_singleton] at h1 h2
    have e : ∀ x, ddmChoice 1 1 (jumpBoundary K) 1 x = 1 / 2 := fun x => by
      cases x <;> simp [ddmChoice, jumpBoundary, logitShare_zero]
    rw [e] at h1 h2
    have h4 := h1.trans h2.symm
    have hS : ∀ x : Bool, MeasurableSet ({x} ×ˢ {(1 : ℝ≥0)} : Set (Bool × ℝ≥0)) := fun x =>
      (measurableSet_singleton _).prod (measurableSet_singleton _)
    rw [Measure.map_apply hpair (hS _), Measure.map_apply hpair (hS _)] at h4
    have h5 : wienerMeasure ((fun w => (χ w, τ w)) ⁻¹' ({false} ×ˢ {1})) ≤ γ (Set.Ici 1) := by
      rw [← hsymm, ← hlow]
      refine measure_mono ?_
      rintro w ⟨h6, h7⟩
      have h6' : decide (0 < X (τ w) w) = false := h6
      have h7' : τ w = 1 := h7
      rw [h7'] at h6'
      exact not_lt.1 (of_decide_eq_false h6')
    have h6 : γ (Set.Ioi (-1)) ≤ wienerMeasure ((fun w => (χ w, τ w)) ⁻¹' ({true} ×ˢ {1}))
        + wienerMeasure H := by
      rw [← hup]
      refine le_trans (measure_mono ?_) (measure_union_le _ _)
      intro w hw
      by_cases h7 : w ∈ H
      · exact Or.inr h7
      · refine Or.inl ⟨?_, hτH w h7⟩
        change decide (0 < X (τ w) w) = true
        rw [hτH w h7]
        exact decide_eq_true hw
    rw [h4, hsum] at h6
    have h7 : γ (Set.Ioo (-1) 1) ≤ wienerMeasure H := by
      have h8 : γ (Set.Ici 1) ≠ ∞ := measure_ne_top _ _
      refine (ENNReal.add_le_add_iff_right h8).1 (h6.trans ?_)
      rw [add_comm]
      gcongr
    exact absurd h7 (not_le.2 hsmall)

/-- **With a jump the definition does not determine the choice** (Definition 9.8; Strzalecki,
p. 128). For the boundary that is 1 at time zero and zero afterwards the agent stops at once, at the
value 0, which is neither `b 0` nor `-b 0`; both `ℓ` for sure and `r` for sure satisfy the
definition, and the formula of Theorem 9.9 fails for both. -/
theorem theorem_9_9_undefined_choice (δ : ℝ) (x : Bool) :
    IsDDMPlus (Measure.dirac (x, 0)) δ 1 (fun t => if t = 0 then 1 else 0) ∧
      ¬ IsChoiceGiven (Measure.dirac (x, (0 : ℝ≥0)))
        (ddmChoice δ 1 fun t => if t = 0 then 1 else 0) := by
  have hP := isProbabilityMeasure_wienerMeasure
  set b : ℝ≥0 → ℝ := fun t => if t = 0 then 1 else 0 with hb
  have hh : ∀ m : ℝ≥0 → ℝ, Hits b m := fun m => ⟨1, by simp [hb]⟩
  have hτ : ∀ m : ℝ≥0 → ℝ, hitTime b m = 0 := fun m => by
    refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    exact hitTime_le (by simp [hb, hε.ne'])
  have hz : ∀ᵐ w ∂wienerMeasure, ddmSignal (fun t (w : PathSpace) => w.1 t) δ 1 0 w = 0 := by
    filter_upwards [isPreBrownianReal_coordinate.eval_zero_ae_eq_zero] with w hw
    simp only [ddmSignal, NNReal.coe_zero, zero_mul, one_mul, zero_add]
    exact hw
  refine ⟨⟨inferInstance, PathSpace, inferInstance, wienerMeasure, fun t w => w.1 t,
    isBrownianReal_coordinate, measurable_coordinate, fun _ => x, aemeasurable_const,
    Eventually.of_forall fun w => hh _, ?_, ?_, ?_⟩, fun h => ?_⟩
  · filter_upwards [hz] with w hw h1
    rw [hτ, hw] at h1
    simp [hb] at h1
  · filter_upwards [hz] with w hw h1
    rw [hτ, hw] at h1
    simp [hb] at h1
  · simp only [hτ, Measure.map_const, measure_univ, one_smul]
  · obtain ⟨-, -, h3⟩ := h
    have h1 := h3 (!x) {0} (measurableSet_singleton _)
    have h4 : timeLaw (Measure.dirac (x, (0 : ℝ≥0))) {0} = 1 := by
      rw [timeLaw_apply _ (measurableSet_singleton _), Measure.dirac_apply' _
        (MeasurableSet.univ.prod (measurableSet_singleton _))]
      simp
    rw [lintegral_singleton, h4, mul_one, Measure.dirac_apply' _
      ((measurableSet_singleton _).prod (measurableSet_singleton _))] at h1
    have h5 : (x, (0 : ℝ≥0)) ∉ ({!x} ×ˢ {0} : Set (Bool × ℝ≥0)) := by
      cases x <;> simp
    rw [Set.indicator_of_notMem h5] at h1
    have h6 := ENNReal.ofReal_eq_zero.1 h1.symm
    refine absurd h6 (not_le.2 ?_)
    unfold ddmChoice
    split_ifs <;> exact logitShare_pos _

/-- **A boundary that need not be reached** (Definition 9.8; Strzalecki, p. 128). Without drift the
boundary `b t = 1 + t` is reached with probability at most `2 e⁻² < 1`, so no probability
distribution on `{ℓ, r} × [0, ∞)` satisfies the definition. -/
theorem definition_9_8_no_distribution :
    ¬ ∃ ρ : Measure (Bool × ℝ≥0), IsDDMPlus ρ 0 1 fun t => 1 + (t : ℝ) := by
  have hP := isProbabilityMeasure_wienerMeasure
  rintro ⟨ρ, h⟩
  have hb : Continuous fun t : ℝ≥0 => 1 + (t : ℝ) := by fun_prop
  obtain ⟨hh, -⟩ := isDDMPlus_path_law one_pos hb (by simp) (fun t => by positivity) h
  simp only [div_one] at hh
  set a : ℝ≥0 → ℝ := fun t => 1 + (t : ℝ) with ha
  have h1 := drift_upper_law hb 0 MeasurableSet.univ
  have h2 := drift_lower_law hb 0 MeasurableSet.univ
  have h3 := drift_upper_law hb 2 MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Measure.restrict_univ, neg_zero] at h1 h2 h3
  have e0 : ∀ t, hitDensity a 0 t = 1 := fun t => by simp [hitDensity]
  have e2 : ∀ t, hitDensity a 2 t = Real.exp 2 := fun t => by
    rw [hitDensity]; congr 1; simp only [ha]; ring
  simp only [e0, e2, ENNReal.ofReal_one, lintegral_const, one_mul] at h1 h2 h3
  set I := hitMeasure a Set.univ with hI
  have h4 : ENNReal.ofReal (Real.exp 2) * I ≤ 1 := h3 ▸ prob_le_one
  have h5 : (1 : ℝ≥0∞) ≤ I + I := by
    have h6 : wienerMeasure Set.univ ≤ wienerMeasure
        ({w | driftPath 0 w ∈ upperHit a} ∪ {w | driftPath 0 w ∈ lowerHit a}) := by
      refine measure_mono_ae ?_
      filter_upwards [hh, ae_driftPath_zero 0] with w hw h0 _
      have h7 := abs_eq_boundary hb (driftPath 0 w).2 (by rw [h0]; simp [ha]) hw
      rcases abs_choice ((driftPath 0 w).1 (hitTime a (driftPath 0 w).1)) with h8 | h8
      · exact Or.inl ⟨hw, h8.symm.trans h7⟩
      · exact Or.inr ⟨hw, by linarith⟩
    rw [measure_univ] at h6
    refine h6.trans ((measure_union_le _ _).trans ?_)
    rw [h1, h2]
  have hIfin : I ≠ ∞ := (isFiniteMeasure_hitMeasure a).measure_univ_lt_top.ne
  have h6 : Real.exp 2 * I.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at this
  have h7 : 1 ≤ I.toReal + I.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hIfin, hIfin⟩) h5
    rwa [ENNReal.toReal_one, ENNReal.toReal_add hIfin hIfin] at this
  have h8 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
  nlinarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The probability of staying inside a symmetric boundary falls with the size of the drift

Strzalecki, *Stochastic Choice Theory*, p. 129, claims that in the time-dependent drift-diffusion
model the mean response time is decreasing in `|δ|`. This file has the probabilistic part: for
arbitrary levels `b₁, b₂, …` on a grid with step `h`, the probability that a Brownian motion with
drift `θ` satisfies `|X (i h)| ≤ b i` for all `i` is decreasing in `|θ|` (`gridSurvival_le` with
`measure_gridEvent`).

The proof does not use Anderson's inequality. By symmetry the drift may be replaced by the
weight `cosh (θ X)`. The survival probabilities `gridSurvival`, computed backwards, are decreasing
in `|x|` and in `|θ|`, because a weight `cosh (θ y) cosh (x y / h)` with larger `|θ|` or `|x|`
gives more mass to large `|y|` (`lintegral_mul_comparison`, a form of Chebyshev's inequality).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Weights that favour large values -/

/-- For larger arguments the hyperbolic cosines satisfy the monotone likelihood ratio
property. -/
theorem cosh_ratio {α β y z : ℝ} (hαβ : |β| ≤ |α|) (hyz : |z| ≤ |y|) :
    Real.cosh (α * z) * Real.cosh (β * y) ≤ Real.cosh (α * y) * Real.cosh (β * z) := by
  have e : ∀ p q : ℝ, Real.cosh p * Real.cosh q
      = (Real.cosh (p + q) + Real.cosh (p - q)) / 2 := fun p q => by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  have h1 : ∀ p q : ℝ, Real.cosh (p * q) = Real.cosh (|p| * |q|) := fun p q => by
    rw [← abs_mul, Real.cosh_abs]
  rw [h1 α z, h1 β y, h1 α y, h1 β z]
  set A := |α|
  set B := |β|
  set Y := |y|
  set Z := |z|
  have hB : 0 ≤ B := abs_nonneg _
  have hZ : 0 ≤ Z := abs_nonneg _
  have p1 : 0 ≤ (A - B) * (Y - Z) := mul_nonneg (sub_nonneg.2 hαβ) (sub_nonneg.2 hyz)
  have p2 : 0 ≤ (A + B) * (Y - Z) := mul_nonneg (by linarith) (sub_nonneg.2 hyz)
  have p3 : 0 ≤ (A - B) * (Y + Z) := mul_nonneg (sub_nonneg.2 hαβ) (by linarith)
  have p4 : 0 ≤ A * Z + B * Y := by
    have := mul_nonneg (hB.trans hαβ) hZ
    have := mul_nonneg hB (hZ.trans hyz)
    linarith
  have h2 : Real.cosh (A * Z + B * Y) ≤ Real.cosh (A * Y + B * Z) := by
    refine Real.cosh_le_cosh.2 ?_
    rw [abs_of_nonneg p4, abs_of_nonneg (by nlinarith)]
    nlinarith
  have h3 : Real.cosh (A * Z - B * Y) ≤ Real.cosh (A * Y - B * Z) := by
    refine Real.cosh_le_cosh.2 ?_
    rw [abs_of_nonneg (by nlinarith : 0 ≤ A * Y - B * Z), abs_le]
    constructor <;> nlinarith
  rw [e, e]
  linarith

/-- **A comparison of weighted averages.** If `v / u` is increasing in `|y|` and `f` is decreasing
in `|y|`, the average of `f` with weights `v` is at most the average with weights `u`. -/
theorem lintegral_mul_comparison {γ : Measure ℝ} [SFinite γ] {f u v : ℝ → ℝ} (hf : Measurable f)
    (hu : Measurable u) (hv : Measurable v) (f0 : ∀ y, 0 ≤ f y) (u0 : ∀ y, 0 ≤ u y)
    (v0 : ∀ y, 0 ≤ v y) (hfa : ∀ y z, |z| ≤ |y| → f y ≤ f z)
    (huv : ∀ y z, |z| ≤ |y| → v z * u y ≤ v y * u z) :
    (∫⁻ y, ENNReal.ofReal (f y * v y) ∂γ) * ∫⁻ y, ENNReal.ofReal (u y) ∂γ
      ≤ (∫⁻ y, ENNReal.ofReal (f y * u y) ∂γ) * ∫⁻ y, ENNReal.ofReal (v y) ∂γ := by
  have key : ∀ y z, f y * v y * u z + f z * v z * u y ≤ f y * u y * v z + f z * u z * v y := by
    have h1 : ∀ y z, |z| ≤ |y| →
        f y * v y * u z + f z * v z * u y ≤ f y * u y * v z + f z * u z * v y := fun y z h => by
      nlinarith [mul_nonneg (sub_nonneg.2 (hfa y z h)) (sub_nonneg.2 (huv y z h))]
    intro y z
    rcases le_total |z| |y| with h | h
    · exact h1 y z h
    · have := h1 z y h
      linarith
  have hpr : ∀ a b : ℝ → ℝ, Measurable a → Measurable b → (∀ y, 0 ≤ a y) →
      (∫⁻ y, ENNReal.ofReal (a y) ∂γ) * ∫⁻ z, ENNReal.ofReal (b z) ∂γ
        = ∫⁻ p, ENNReal.ofReal (a p.1 * b p.2) ∂(γ.prod γ) := fun a b ha hb a0 => by
    rw [← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun p => (ENNReal.ofReal_mul (a0 _)).symm
  have hsw : ∀ a b : ℝ → ℝ, Measurable a → Measurable b →
      ∫⁻ p, ENNReal.ofReal (a p.1 * b p.2) ∂(γ.prod γ)
        = ∫⁻ p, ENNReal.ofReal (a p.2 * b p.1) ∂(γ.prod γ) := fun a b ha hb => by
    rw [← lintegral_prod_swap]
    rfl
  have hfv := hf.mul hv
  have hfu := hf.mul hu
  have h2 : ∀ a b c d : ℝ → ℝ, Measurable a → Measurable b → Measurable c → Measurable d →
      (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) → (∀ y, 0 ≤ c y) → (∀ y, 0 ≤ d y) →
      ∫⁻ p, ENNReal.ofReal (a p.1 * b p.2 + a p.2 * b p.1) ∂(γ.prod γ)
        = 2 * ((∫⁻ y, ENNReal.ofReal (a y) ∂γ) * ∫⁻ z, ENNReal.ofReal (b z) ∂γ) :=
    fun a b _ _ ha hb _ _ a0 b0 _ _ => by
      have h3 : ∀ p : ℝ × ℝ, ENNReal.ofReal (a p.1 * b p.2 + a p.2 * b p.1)
          = ENNReal.ofReal (a p.1 * b p.2) + ENNReal.ofReal (a p.2 * b p.1) := fun p =>
        ENNReal.ofReal_add (mul_nonneg (a0 _) (b0 _)) (mul_nonneg (a0 _) (b0 _))
      simp only [h3]
      rw [lintegral_add_left (by fun_prop), ← hsw a b ha hb, hpr a b ha hb a0, two_mul]
  have h4 := h2 (fun y => f y * v y) u u u hfv hu hu hu (fun y => mul_nonneg (f0 y) (v0 y)) u0 u0 u0
  have h5 := h2 (fun y => f y * u y) v u u hfu hv hu hu (fun y => mul_nonneg (f0 y) (u0 y)) v0 u0 u0
  have h6 : 2 * ((∫⁻ y, ENNReal.ofReal (f y * v y) ∂γ) * ∫⁻ y, ENNReal.ofReal (u y) ∂γ)
      ≤ 2 * ((∫⁻ y, ENNReal.ofReal (f y * u y) ∂γ) * ∫⁻ y, ENNReal.ofReal (v y) ∂γ) := by
    rw [← h4, ← h5]
    exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (key p.1 p.2)
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h6

/-! ## One step of the grid -/

/-- The weight `cosh (θ y) cosh (x y / h)`. -/
noncomputable def coshWeight (h θ x y : ℝ) : ℝ := Real.cosh (θ * y) * Real.cosh (x / h * y)

/-- The weight is positive. -/
theorem coshWeight_pos (h θ x y : ℝ) : 0 < coshWeight h θ x y :=
  mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- The weight is measurable. -/
theorem measurable_coshWeight (h θ : ℝ) :
    Measurable fun p : ℝ × ℝ => coshWeight h θ p.1 p.2 := by
  unfold coshWeight
  have := Real.measurable_cosh
  fun_prop

/-- **Completing the square**: for an even function `g`, the average of `g` over a Gaussian
centred at `x` is a weighted average over the centred Gaussian. -/
theorem lintegral_gaussian_shift {h : ℝ≥0} (hh : h ≠ 0) (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (g0 : ∀ y, 0 ≤ g y) (heven : ∀ y, g (-y) = g y) :
    ∫⁻ y, ENNReal.ofReal (g (x + y)) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * h))))
        * ∫⁻ y, ENNReal.ofReal (g y * Real.cosh (x / h * y)) ∂gaussianReal 0 h := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast pos_iff_ne_zero.2 hh
  have hcm := Real.measurable_cosh
  have h1 : ∫⁻ y, ENNReal.ofReal (g (x + y)) ∂gaussianReal 0 h
      = ∫⁻ y, ENNReal.ofReal (g y) ∂gaussianReal x h := by
    have h2 : (gaussianReal 0 h).map (fun y => x + y) = gaussianReal x h := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [← h2, lintegral_map (by fun_prop) (by fun_prop)]
  have hd : ∀ (m : ℝ) (φ : ℝ → ℝ), Measurable φ → ∫⁻ y, ENNReal.ofReal (φ y) ∂gaussianReal m h
      = ∫⁻ y, ENNReal.ofReal (gaussianPDFReal m h y * φ y) := fun m φ hφ => by
    rw [gaussianReal_of_var_ne_zero _ hh,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hpdf : ∀ y, gaussianPDFReal x h y
      = Real.exp (-(x ^ 2 / (2 * h))) * (gaussianPDFReal 0 h y * Real.exp (x / h * y)) :=
      fun y => by
    simp only [gaussianPDFReal]
    have e : Real.exp (-(y - x) ^ 2 / (2 * h)) = Real.exp (-(x ^ 2 / (2 * h)))
        * (Real.exp (-(y - 0) ^ 2 / (2 * h)) * Real.exp (x / h * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e]
    ring
  have hodd : ∀ c : ℝ, ∫⁻ y, ENNReal.ofReal (g y * Real.exp (c * y)) ∂gaussianReal 0 h
      = ∫⁻ y, ENNReal.ofReal (g y * Real.exp (-(c * y))) ∂gaussianReal 0 h := fun c => by
    have h2 : (gaussianReal 0 h).map (fun y => -y) = gaussianReal 0 h := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h2]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [heven, mul_neg]
  have hcosh : ∫⁻ y, ENNReal.ofReal (g y * Real.cosh (x / h * y)) ∂gaussianReal 0 h
      = ∫⁻ y, ENNReal.ofReal (g y * Real.exp (x / h * y)) ∂gaussianReal 0 h := by
    have h3 : ∀ y, ENNReal.ofReal (g y * Real.cosh (x / h * y))
        = 2⁻¹ * (ENNReal.ofReal (g y * Real.exp (x / h * y))
          + ENNReal.ofReal (g y * Real.exp (-(x / h * y)))) := fun y => by
      rw [← ENNReal.ofReal_add (mul_nonneg (g0 _) (Real.exp_pos _).le)
        (mul_nonneg (g0 _) (Real.exp_pos _).le), Real.cosh_eq]
      have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    simp only [h3]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), ← hodd, ← two_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [h1, hd x g hg, hcosh, hd 0 _ (by fun_prop), ← lintegral_const_mul _ (by
    have := measurable_gaussianPDFReal 0 h
    fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [hpdf, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

/-- The total weight in closed form. -/
theorem lintegral_coshWeight {h : ℝ≥0} (hh : h ≠ 0) (θ x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (x ^ 2 / (2 * h)) * (Real.exp (θ ^ 2 * h / 2)
        * Real.cosh (θ * x))) := by
  have hcm := Real.measurable_cosh
  have h1 := lintegral_gaussian_shift hh x (g := fun y => Real.cosh (θ * y)) (by fun_prop)
    (fun y => (Real.cosh_pos _).le) (fun y => by rw [mul_neg, Real.cosh_neg])
  have hE : ∀ c : ℝ, Integrable (fun y => Real.exp (c * y)) (gaussianReal 0 h) := fun c =>
    integrable_exp_mul_gaussianReal c
  have hI : ∀ c : ℝ, ∫ y, Real.exp (c * y) ∂gaussianReal 0 h = Real.exp (h * c ^ 2 / 2) :=
    fun c => by
      have := mgf_id_gaussianReal (μ := 0) (v := h)
      have h3 := congrFun this c
      simpa [mgf] using h3
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.cosh (θ * (x + y))) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (θ ^ 2 * h / 2) * Real.cosh (θ * x)) := by
    have e : ∀ y, Real.cosh (θ * (x + y)) = Real.exp (θ * x) / 2 * Real.exp (θ * y)
        + Real.exp (-(θ * x)) / 2 * Real.exp (-θ * y) := fun y => by
      rw [Real.cosh_eq, mul_add, neg_add, Real.exp_add, Real.exp_add, neg_mul]
      ring
    have hi := ((hE θ).const_mul (Real.exp (θ * x) / 2)).add
      ((hE (-θ)).const_mul (Real.exp (-(θ * x)) / 2))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.congr (Eventually.of_forall fun y => (e y).symm))
      (Eventually.of_forall fun y => (Real.cosh_pos _).le)]
    congr 1
    simp only [e]
    rw [integral_add ((hE θ).const_mul _) ((hE (-θ)).const_mul _), integral_const_mul,
      integral_const_mul, hI, hI, Real.cosh_eq, neg_sq, mul_comm (θ ^ 2)]
    ring
  rw [h2] at h1
  have h3 : ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (x ^ 2 / (2 * h)))
        * (ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * h))))
          * ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [h3, ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  exact h1.symm

/-- One step backwards on the grid: the average of `f` with weights `cosh (θ y) cosh (x y / h)`. -/
noncomputable def gridStep (h : ℝ≥0) (θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((∫⁻ y, ENNReal.ofReal (f y * coshWeight h θ x y) ∂gaussianReal 0 h)
    / ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h).toReal

/-- The total weight is positive and finite. -/
theorem lintegral_coshWeight_ne {h : ℝ≥0} (hh : h ≠ 0) (θ x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h ≠ 0 ∧
      ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h ≠ ∞ := by
  rw [lintegral_coshWeight hh]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  have := Real.cosh_pos (θ * x)
  positivity

/-- For `f ≤ 1` the weighted integral of `f` is at most the total weight. -/
theorem lintegral_mul_coshWeight_le (h : ℝ≥0) (θ x : ℝ) {f : ℝ → ℝ} (f1 : ∀ y, f y ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (f y * coshWeight h θ x y) ∂gaussianReal 0 h
      ≤ ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h :=
  lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (coshWeight_pos _ _ _ _).le (f1 y))

/-- The step gives values between zero and one. -/
theorem gridStep_mem {h : ℝ≥0} (θ : ℝ) {f : ℝ → ℝ} (f1 : ∀ y, f y ≤ 1) (x : ℝ) :
    0 ≤ gridStep h θ f x ∧ gridStep h θ f x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [gridStep, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact lintegral_mul_coshWeight_le h θ x f1))

/-- The step gives a measurable function. -/
theorem measurable_gridStep (h : ℝ≥0) (θ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (gridStep h θ f) := by
  have hw := measurable_coshWeight h θ
  have h1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f p.2 * coshWeight h θ p.1 p.2) :=
    ((hf.comp measurable_snd).mul hw).ennreal_ofReal
  exact (h1.lintegral_prod_right'.div hw.ennreal_ofReal.lintegral_prod_right').ennreal_toReal

/-- **Monotonicity of the step** in the function, in the drift and in the starting point. -/
theorem gridStep_le {h : ℝ≥0} (hh : h ≠ 0) {θ θ' x x' : ℝ} {f f' : ℝ → ℝ} (hf : Measurable f)
    (f0 : ∀ y, 0 ≤ f y) (f1 : ∀ y, f y ≤ 1) (hff : ∀ y, f' y ≤ f y)
    (hfa : ∀ y z, |z| ≤ |y| → f y ≤ f z) (hθ : |θ| ≤ |θ'|) (hx : |x| ≤ |x'|) :
    gridStep h θ' f' x' ≤ gridStep h θ f x := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast pos_iff_ne_zero.2 hh
  obtain ⟨z0, zt⟩ := lintegral_coshWeight_ne hh θ x
  obtain ⟨z0', zt'⟩ := lintegral_coshWeight_ne hh θ' x'
  have hm : ∀ θ x : ℝ, Measurable (coshWeight h θ x) := fun θ x =>
    (measurable_coshWeight h θ).comp (measurable_const.prodMk measurable_id)
  have h1 : ∫⁻ y, ENNReal.ofReal (f' y * coshWeight h θ' x' y) ∂gaussianReal 0 h
      ≤ ∫⁻ y, ENNReal.ofReal (f y * coshWeight h θ' x' y) ∂gaussianReal 0 h :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hff y) (coshWeight_pos _ _ _ _).le)
  have h2 := lintegral_mul_comparison (γ := gaussianReal 0 h) hf (hm θ x) (hm θ' x') f0
    (fun y => (coshWeight_pos _ _ _ _).le) (fun y => (coshWeight_pos _ _ _ _).le) hfa
    fun y z hyz => by
      have k1 := cosh_ratio hθ hyz
      have k2 := cosh_ratio (α := x' / h) (β := x / h)
        (by rw [abs_div, abs_div]; gcongr) hyz
      have c1 := Real.cosh_pos (θ' * z)
      have c2 := Real.cosh_pos (θ * y)
      have c3 := Real.cosh_pos (x' / h * z)
      have c4 := Real.cosh_pos (x / h * y)
      have k3 := mul_le_mul k1 k2 (by positivity) (le_trans (by positivity) k1)
      unfold coshWeight
      calc _ = Real.cosh (θ' * z) * Real.cosh (θ * y)
            * (Real.cosh (x' / h * z) * Real.cosh (x / h * y)) := by ring
        _ ≤ _ := k3
        _ = _ := by ring
  refine ENNReal.toReal_mono ?_ ?_
  · exact ENNReal.div_ne_top (ne_top_of_le_ne_top zt (lintegral_mul_coshWeight_le h θ x f1)) z0
  · rw [ENNReal.div_le_iff z0' zt']
    refine h1.trans ?_
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl z0) (Or.inl zt)]
    exact h2

/-- **The step is the transition of the weighted process**: for an even `f` with values in
`[0, 1]`, the average of `e^(-θ² (s + h) / 2) cosh (θ X) f(X)` over `X = x + N(0, h)` is
`e^(-θ² s / 2) cosh (θ x)` times the step. -/
theorem lintegral_gridStep {h : ℝ≥0} (hh : h ≠ 0) (θ x s : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (f0 : ∀ y, 0 ≤ f y) (f1 : ∀ y, f y ≤ 1) (heven : ∀ y, f (-y) = f y) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (s + h) / 2))
        * (Real.cosh (θ * (x + y)) * f (x + y))) ∂gaussianReal 0 h
      = ENNReal.ofReal (Real.exp (-(θ ^ 2 * s / 2)) * (Real.cosh (θ * x)
        * gridStep h θ f x)) := by
  have hcm := Real.measurable_cosh
  obtain ⟨z0, zt⟩ := lintegral_coshWeight_ne hh θ x
  have h1 := lintegral_gaussian_shift hh x (g := fun y => Real.cosh (θ * y) * f y) (by fun_prop)
    (fun y => mul_nonneg (Real.cosh_pos _).le (f0 y))
    (fun y => by rw [mul_neg, Real.cosh_neg, heven])
  have hN : ∫⁻ y, ENNReal.ofReal (Real.cosh (θ * y) * f y * Real.cosh (x / h * y))
        ∂gaussianReal 0 h
      = ENNReal.ofReal (gridStep h θ f x)
        * ∫⁻ y, ENNReal.ofReal (coshWeight h θ x y) ∂gaussianReal 0 h := by
    rw [gridStep, ENNReal.ofReal_toReal (ENNReal.div_ne_top
      (ne_top_of_le_ne_top zt (lintegral_mul_coshWeight_le h θ x f1)) z0),
      ENNReal.div_mul_cancel z0 zt]
    refine lintegral_congr fun y => ?_
    unfold coshWeight
    congr 1
    ring
  have hg0 := (gridStep_mem (h := h) θ f1 x).1
  have hm : Measurable fun y => ENNReal.ofReal (Real.cosh (θ * (x + y)) * f (x + y)) := by
    fun_prop
  simp only [ENNReal.ofReal_mul (Real.exp_pos (-(θ ^ 2 * (s + h) / 2))).le]
  rw [lintegral_const_mul _ hm, h1, hN, lintegral_coshWeight hh,
    ← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have e1 : Real.exp (-(θ ^ 2 * (s + h) / 2)) * Real.exp (θ ^ 2 * h / 2)
      = Real.exp (-(θ ^ 2 * s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(x ^ 2 / (2 * h))) * Real.exp (x ^ 2 / (2 * h)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ = Real.exp (-(θ ^ 2 * (s + h) / 2)) * Real.exp (θ ^ 2 * h / 2)
        * (Real.exp (-(x ^ 2 / (2 * h))) * Real.exp (x ^ 2 / (2 * h)))
        * (Real.cosh (θ * x) * gridStep h θ f x) := by ring
    _ = _ := by rw [e1, e2, mul_one]

/-! ## Survival on a grid -/

/-- The probability that the process stays below the levels in the list at the next grid times,
as a function of the current value. -/
noncomputable def gridSurvival (h : ℝ≥0) (θ : ℝ) : List ℝ → ℝ → ℝ
  | [] => fun _ => 1
  | b :: bs => gridStep h θ fun y => if |y| ≤ b then gridSurvival h θ bs y else 0

/-- The survival probabilities are measurable and lie between zero and one. -/
theorem gridSurvival_mem (h : ℝ≥0) (θ : ℝ) (bs : List ℝ) : Measurable (gridSurvival h θ bs) ∧
    ∀ x, 0 ≤ gridSurvival h θ bs x ∧ gridSurvival h θ bs x ≤ 1 := by
  induction bs with
  | nil => exact ⟨measurable_const, fun x => ⟨zero_le_one, le_rfl⟩⟩
  | cons b bs ih =>
    refine ⟨measurable_gridStep h θ (Measurable.ite (measurableSet_le (by fun_prop)
      measurable_const) ih.1 measurable_const), gridStep_mem θ fun y => ?_⟩
    split_ifs
    · exact (ih.2 y).2
    · exact zero_le_one

/-- **The survival probability on the grid is decreasing in the size of the drift** and in the
distance of the current value from zero. -/
theorem gridSurvival_le {h : ℝ≥0} (hh : h ≠ 0) (bs : List ℝ) : ∀ θ θ' x x' : ℝ, |θ| ≤ |θ'| →
    |x| ≤ |x'| → gridSurvival h θ' bs x' ≤ gridSurvival h θ bs x := by
  induction bs with
  | nil => exact fun _ _ _ _ _ _ => le_rfl
  | cons b bs ih =>
    intro θ θ' x x' hθ hx
    have hm := gridSurvival_mem h θ bs
    refine gridStep_le hh (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hm.1
      measurable_const) (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y z hyz => ?_) hθ hx
    · split_ifs
      · exact (hm.2 y).1
      · exact le_rfl
    · split_ifs
      · exact (hm.2 y).2
      · exact zero_le_one
    · split_ifs
      · exact ih θ θ' y y hθ le_rfl
      · exact le_rfl
    · split_ifs with h1 h2 h2
      · exact ih θ θ z y le_rfl hyz
      · exact absurd (hyz.trans h1) h2
      · exact (hm.2 z).1
      · exact le_rfl

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The chronometric function of the time-dependent model is decreasing in `|δ|`

Strzalecki, *Stochastic Choice Theory*, p. 129: "Similarly to DDM, here the chronometric function
is decreasing in `|δ|`". The book gives no proof. The result here is stronger: for `|δ| ≤ |δ'|` the
response time with drift `δ` is larger in the sense of first-order stochastic dominance
(`claim_9_5_time_dominance`), so its mean is larger (`claim_9_5_chronometric`). The mean may be
infinite, so it is an integral with values in `[0, ∞]`; the monotonicity is weak.

The probability of no hit up to time `t` is the limit of the probabilities on dyadic grids, and
these are decreasing in `|δ|` by `GridComparison`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The paths that satisfy `|w ((k + i) h)| ≤ b i` for the levels `b 1, b 2, …` of the list. -/
def gridEvent (h : ℝ≥0) : List ℝ → ℕ → Set PathSpace
  | [], _ => Set.univ
  | b :: bs, k => {w | |w.1 (((k + 1 : ℕ) : ℝ≥0) * h)| ≤ b} ∩ gridEvent h bs (k + 1)

/-- Membership in a grid event, level by level. -/
theorem mem_gridEvent {h : ℝ≥0} {bs : List ℝ} {k : ℕ} {w : PathSpace} : w ∈ gridEvent h bs k ↔
    ∀ (i : ℕ) (hi : i < bs.length), |w.1 (((k + i + 1 : ℕ) : ℝ≥0) * h)| ≤ bs[i] := by
  induction bs generalizing k with
  | nil => simp [gridEvent]
  | cons b bs ih =>
    simp only [gridEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, ih, List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with _ | i
      · exact h1
      · have := h2 i (by omega)
        rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega] at this
        exact this
    · intro h1
      refine ⟨h1 0 (by omega), fun i hi => ?_⟩
      have := h1 (i + 1) (by omega)
      rw [show k + (i + 1) + 1 = k + 1 + i + 1 by omega] at this
      exact this

/-- A grid event is known at the last grid time. -/
theorem measurableSet_gridEvent (h : ℝ≥0) (bs : List ℝ) (k : ℕ) :
    MeasurableSet[pathFiltration (((k + bs.length : ℕ) : ℝ≥0) * h)] (gridEvent h bs k) := by
  induction bs generalizing k with
  | nil => exact MeasurableSet.univ
  | cons b bs ih =>
    have e : k + (b :: bs).length = k + 1 + bs.length := by simp only [List.length_cons]; omega
    rw [e]
    refine MeasurableSet.inter ?_ (ih (k + 1))
    have hle : ((k + 1 : ℕ) : ℝ≥0) * h ≤ ((k + 1 + bs.length : ℕ) : ℝ≥0) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) zero_le
    refine pathFiltration.mono hle _ ?_
    have h1 := (stronglyAdapted_bmFiltration measurable_coordinate
      (((k + 1 : ℕ) : ℝ≥0) * h)).measurable
    exact measurableSet_le (continuous_abs.measurable.comp h1) measurable_const

/-- **The backward computation of the weighted survival probability.** -/
theorem lintegral_gridEvent {h : ℝ≥0} (hh : h ≠ 0) (θ : ℝ) (bs : List ℝ) :
    ∀ (k : ℕ) (A : Set PathSpace), MeasurableSet[pathFiltration ((k : ℝ≥0) * h)] A →
      ∫⁻ w in A ∩ gridEvent h bs k, ENNReal.ofReal
          (Real.exp (-(θ ^ 2 * (((k + bs.length : ℕ) : ℝ≥0) * h : ℝ≥0) / 2))
            * Real.cosh (θ * w.1 (((k + bs.length : ℕ) : ℝ≥0) * h))) ∂wienerMeasure
        = ∫⁻ w in A, ENNReal.ofReal (Real.exp (-(θ ^ 2 * ((k : ℝ≥0) * h : ℝ≥0) / 2))
            * (Real.cosh (θ * w.1 ((k : ℝ≥0) * h)) * gridSurvival h θ bs (w.1 ((k : ℝ≥0) * h))))
            ∂wienerMeasure := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have hcm := Real.measurable_cosh
  induction bs with
  | nil =>
    intro k A hA
    simp [gridEvent, gridSurvival]
  | cons b bs ih =>
    intro k A hA
    set s : ℝ≥0 := (k : ℝ≥0) * h with hs
    set t : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * h with ht
    have hts : t = s + h := by rw [ht, hs]; push_cast; ring
    have hst : s ≤ t := by rw [hts]; exact le_self_add
    have hAm : MeasurableSet A := pathFiltration.le s _ hA
    have hSm := gridSurvival_mem h θ bs
    set C : Set PathSpace := {w | |w.1 t| ≤ b} with hC
    have hCt : MeasurableSet[pathFiltration t] C :=
      measurableSet_le (continuous_abs.measurable.comp
        (stronglyAdapted_bmFiltration measurable_coordinate t).measurable) measurable_const
    have hCm : MeasurableSet C := pathFiltration.le t _ hCt
    have e : k + (b :: bs).length = k + 1 + bs.length := by simp only [List.length_cons]; omega
    have h1 := ih (k + 1) (A ∩ C) ((pathFiltration.mono hst _ hA).inter hCt)
    rw [e]
    change ∫⁻ w in A ∩ (C ∩ gridEvent h bs (k + 1)), _ ∂wienerMeasure = _
    rw [← Set.inter_assoc, h1]
    set f : ℝ → ℝ := fun y => if |y| ≤ b then gridSurvival h θ bs y else 0 with hf
    have hfm : Measurable f :=
      Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hSm.1 measurable_const
    have f0 : ∀ y, 0 ≤ f y := fun y => by
      simp only [hf]; split_ifs
      · exact (hSm.2 y).1
      · exact le_rfl
    have f1 : ∀ y, f y ≤ 1 := fun y => by
      simp only [hf]; split_ifs
      · exact (hSm.2 y).2
      · exact zero_le_one
    have heven : ∀ y, f (-y) = f y := fun y => by
      simp only [hf, abs_neg]
      congr 1
      exact le_antisymm (gridSurvival_le hh bs θ θ y (-y) le_rfl (abs_neg y).ge)
        (gridSurvival_le hh bs θ θ (-y) y le_rfl (abs_neg y).le)
    set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(θ ^ 2 * (s + h : ℝ) / 2))
      * (Real.cosh (θ * y) * f y)) with hG
    have hGm : Measurable G := by fun_prop
    have h2 : ∫⁻ w in A ∩ C, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (t : ℝ) / 2))
          * (Real.cosh (θ * w.1 t) * gridSurvival h θ bs (w.1 t))) ∂wienerMeasure
        = ∫⁻ w, A.indicator 1 w * G (w.1 s + (w.1 t - w.1 s)) ∂wienerMeasure := by
      rw [← lintegral_indicator (hAm.inter hCm)]
      refine lintegral_congr fun w => ?_
      rw [add_sub_cancel, hG]
      by_cases hwA : w ∈ A
      · by_cases hwC : w ∈ C
        · have h3 : f (w.1 t) = gridSurvival h θ bs (w.1 t) := ite_eq_left hwC
          rw [Set.indicator_of_mem (Set.mem_inter hwA hwC), Set.indicator_of_mem hwA]
          simp only [Pi.one_apply, one_mul, ← h3]
          rw [← NNReal.coe_add, ← hts]
        · have h3 : f (w.1 t) = 0 := ite_eq_right hwC
          rw [Set.indicator_of_notMem fun h => hwC h.2]
          simp [h3]
      · rw [Set.indicator_of_notMem fun h => hwA h.1, Set.indicator_of_notMem hwA, zero_mul]
    have hAi : Measurable (A.indicator (1 : PathSpace → ℝ≥0∞)) := measurable_one.indicator hAm
    have hZ : Measurable fun w : PathSpace => (A.indicator (1 : PathSpace → ℝ≥0∞) w, w.1 s) :=
      hAi.prodMk (measurable_coordinate s)
    have hξ : Measurable fun w : PathSpace => w.1 t - w.1 s :=
      (measurable_coordinate t).sub (measurable_coordinate s)
    have hind : IndepFun (fun w : PathSpace => w.1 t - w.1 s)
        (fun w : PathSpace => (A.indicator (1 : PathSpace → ℝ≥0∞) w, w.1 s)) wienerMeasure := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_right (indep_increment_bmFiltration hB measurable_coordinate hst)
        (measurable_iff_comap_le.1 ?_)
      have h5 : Measurable[pathFiltration s] (A.indicator (1 : PathSpace → ℝ≥0∞)) :=
        Measurable.indicator (m := pathFiltration s) measurable_const hA
      exact h5.prodMk
        (stronglyAdapted_bmFiltration measurable_coordinate s).measurable
    have h3 := lintegral_indep_step (P := wienerMeasure) hξ hZ hind
      (Φ := fun p => p.2.1 * G (p.2.2 + p.1)) (by fun_prop)
    have hlaw : wienerMeasure.map (fun w : PathSpace => w.1 t - w.1 s) = gaussianReal 0 h := by
      have h4 := (hB.hasLaw_sub t s).map_eq
      have h5 : nndist t.1 s.1 = h := by
        rw [← NNReal.coe_inj, coe_nndist_val, hts, NNReal.coe_add, add_sub_cancel_left,
          abs_of_nonneg h.coe_nonneg]
      rw [h5] at h4
      exact h4
    beta_reduce at h3
    rw [h2, h3, hlaw, ← lintegral_indicator hAm]
    refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    have h6 := lintegral_gridStep hh θ (w.1 s) s hfm f0 f1 heven
    by_cases hwA : w ∈ A
    · rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwA, Pi.one_apply, one_mul]
      exact h6
    · rw [Set.indicator_of_notMem hwA, Set.indicator_of_notMem hwA, zero_mul]

/-- A grid event does not depend on the sign of the path. -/
theorem negPath_mem_gridEvent {h : ℝ≥0} {bs : List ℝ} {k : ℕ} {w : PathSpace} :
    negPath w ∈ gridEvent h bs k ↔ w ∈ gridEvent h bs k := by
  simp only [mem_gridEvent, negPath, abs_neg]

/-- **The probability of a grid event under a drift** is the survival probability computed
backwards. -/
theorem measure_gridEvent {h : ℝ≥0} (hh : h ≠ 0) (θ : ℝ) (bs : List ℝ) :
    wienerMeasure {w | driftPath θ w ∈ gridEvent h bs 0}
      = ENNReal.ofReal (gridSurvival h θ bs 0) := by
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  have hcm := Real.measurable_cosh
  set T : ℝ≥0 := ((0 + bs.length : ℕ) : ℝ≥0) * h with hT
  set E := gridEvent h bs 0 with hE
  have hEm : MeasurableSet E := pathFiltration.le T _ (measurableSet_gridEvent h bs 0)
  have h1 := drift_law_eq_tilt hB measurable_coordinate (fun w => w.2) θ
    (fun w => (driftPath θ w).2) T (measurableSet_gridEvent h bs 0)
  have h1' : wienerMeasure {w | driftPath θ w ∈ E}
      = ∫⁻ w in E, ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) ∂wienerMeasure := h1
  have hmT := measurable_coordinate T
  have hm1 : Measurable fun w : PathSpace =>
      ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) :=
    ((hmT.const_mul θ).sub_const _).exp.ennreal_ofReal
  have hm2 : Measurable fun w : PathSpace =>
      ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2)) :=
    ((hmT.const_mul θ).neg.sub_const _).exp.ennreal_ofReal
  have h2 : ∫⁻ w in E, ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) ∂wienerMeasure
      = ∫⁻ w in E, ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2)) ∂wienerMeasure := by
    conv_lhs => rw [← map_negPath_wienerMeasure]
    rw [setLIntegral_map hEm hm1 measurable_negPath]
    have e : negPath ⁻¹' E = E := Set.ext fun w => negPath_mem_gridEvent
    rw [e]
    refine lintegral_congr fun w => ?_
    simp only [negPath, mul_neg]
  have h3 : ∫⁻ w in E, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (T : ℝ) / 2))
        * Real.cosh (θ * w.1 T)) ∂wienerMeasure
      = ∫⁻ w in E, ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2)) ∂wienerMeasure := by
    have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h4 : ∀ w : PathSpace, ENNReal.ofReal (Real.exp (-(θ ^ 2 * (T : ℝ) / 2))
          * Real.cosh (θ * w.1 T))
        = 2⁻¹ * (ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2))
          + ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2))) := fun w => by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, e2,
        ← ENNReal.ofReal_mul (by norm_num), Real.cosh_eq, sub_eq_add_neg, sub_eq_add_neg,
        Real.exp_add, Real.exp_add]
      congr 1
      ring
    simp only [h4]
    have hm3 : Measurable fun w : PathSpace =>
        ENNReal.ofReal (Real.exp (θ * w.1 T - θ ^ 2 * T / 2))
          + ENNReal.ofReal (Real.exp (-(θ * w.1 T) - θ ^ 2 * T / 2)) := hm1.add hm2
    rw [lintegral_const_mul _ hm3, lintegral_add_left hm1, ← h2, ← two_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h5 := lintegral_gridEvent hh θ bs 0 Set.univ MeasurableSet.univ
  rw [Set.univ_inter, Measure.restrict_univ] at h5
  rw [h1', ← h3, h5]
  have h6 : ∀ᵐ w ∂wienerMeasure, w.1 0 = 0 := hB.eval_zero_ae_eq_zero
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (gridSurvival h θ bs 0)) ?_, lintegral_const,
    measure_univ, mul_one]
  filter_upwards [h6] with w hw
  simp [hw]

/-! ## From the grid to continuous time -/

/-- The paths that stay weakly below the boundary up to time `t`. -/
def stayBelow (a : ℝ≥0 → ℝ) (t : ℝ≥0) : Set PathSpace := {w | ∀ s ≤ t, |w.1 s| ≤ a s}

/-- The levels of the boundary at the dyadic times `i t / 2ⁿ`, `1 ≤ i ≤ 2ⁿ`. -/
noncomputable def dyadicLevels (a : ℝ≥0 → ℝ) (t : ℝ≥0) (n : ℕ) : List ℝ :=
  (List.range (2 ^ n)).map fun i => a (((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n))

/-- Membership in the dyadic grid event. -/
theorem mem_gridEvent_dyadic {a : ℝ≥0 → ℝ} {t : ℝ≥0} {n : ℕ} {w : PathSpace} :
    w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0 ↔
      ∀ i < 2 ^ n, |w.1 (((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n))|
        ≤ a (((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n)) := by
  rw [mem_gridEvent]
  simp [dyadicLevels]

/-- The dyadic grid events shrink to the event of staying below the boundary. -/
theorem stayBelow_eq_iInter {a : ℝ≥0 → ℝ} (ha : Continuous a) {t : ℝ≥0} (ht : t ≠ 0) :
    stayBelow a t = ⋂ n : ℕ, gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0 := by
  ext w
  simp only [Set.mem_iInter, mem_gridEvent_dyadic]
  constructor
  · intro h n i hi
    refine h _ ?_
    have h1 : ((i + 1 : ℕ) : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast hi
    calc ((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n) ≤ 2 ^ n * (t / 2 ^ n) := by gcongr
      _ = t := by field_simp
  · intro h
    have hcl : IsClosed {s : ℝ≥0 | |w.1 s| ≤ a s} := isClosed_le w.2.abs ha
    have hpos : ∀ s ≤ t, s ≠ 0 → |w.1 s| ≤ a s := fun s hs hs0 => by
      have h1 : Tendsto (fun n => dyadicUp n (s / t) * t) atTop (𝓝 s) := by
        have h2 := (tendsto_dyadicUp (s / t)).mul_const t
        rwa [div_mul_cancel₀ _ ht] at h2
      refine hcl.mem_of_tendsto h1 (Eventually.of_forall fun n => ?_)
      have h3 : 0 < ⌈s / t * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
      have h4 : ⌈s / t * 2 ^ n⌉₊ ≤ 2 ^ n := by
        refine Nat.ceil_le.2 ?_
        push_cast
        exact mul_le_of_le_one_left' (div_le_one_of_le₀ hs zero_le)
      have h5 := h n (⌈s / t * 2 ^ n⌉₊ - 1) (by omega)
      rw [Nat.sub_add_cancel h3] at h5
      have e : dyadicUp n (s / t) * t = (⌈s / t * 2 ^ n⌉₊ : ℝ≥0) * (t / 2 ^ n) := by
        rw [dyadicUp]; ring
      rw [Set.mem_ofPred_eq, e]
      exact h5
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have h1 : Tendsto (fun n : ℕ => t * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
        have h2 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by
          rw [← NNReal.coe_lt_coe]; norm_num)).const_mul t
        rwa [mul_zero] at h2
      refine hcl.mem_of_tendsto h1 (Eventually.of_forall fun n => hpos _ ?_ (by positivity))
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (by
        rw [← NNReal.coe_le_coe]; norm_num))
    · exact hpos s hs hs0

/-- **Staying below the boundary up to time `t` is less likely for a larger drift.** -/
theorem measure_stayBelow_le {a : ℝ≥0 → ℝ} (ha : Continuous a) {θ θ' : ℝ} (hθ : |θ| ≤ |θ'|)
    (t : ℝ≥0) : wienerMeasure {w | driftPath θ' w ∈ stayBelow a t}
      ≤ wienerMeasure {w | driftPath θ w ∈ stayBelow a t} := by
  have hP := isProbabilityMeasure_wienerMeasure
  by_cases ht : t = 0
  · subst ht
    refine measure_mono fun w hw s hs => ?_
    have h1 := hw s hs
    rw [nonpos_iff_eq_zero.1 hs] at h1 ⊢
    simpa [driftPath] using h1
  · have hstep : ∀ n : ℕ, t / 2 ^ n ≠ 0 := fun n => by positivity
    have hlim : ∀ θ, Tendsto (fun n => wienerMeasure
        {w | driftPath θ w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0}) atTop
        (𝓝 (wienerMeasure {w | driftPath θ w ∈ stayBelow a t})) := fun θ => by
      have h1 := tendsto_measure_iInter_atTop (μ := wienerMeasure)
        (s := fun n => {w | driftPath θ w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0})
        (fun n => (measurable_driftPath θ (pathFiltration.le _ _
          (measurableSet_gridEvent _ _ _))).nullMeasurableSet)
        (antitone_nat_of_succ_le fun n w hw => ?_) ⟨0, measure_ne_top _ _⟩
      · have e : {w | driftPath θ w ∈ stayBelow a t}
            = ⋂ n : ℕ, {w | driftPath θ w ∈ gridEvent (t / 2 ^ n) (dyadicLevels a t n) 0} := by
          rw [stayBelow_eq_iInter ha ht]
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [e]
        exact h1
      · have hw' := mem_gridEvent_dyadic.1 hw
        refine mem_gridEvent_dyadic.2 fun i hi => ?_
        have h2 := hw' (2 * i + 1) (by rw [pow_succ]; omega)
        have e : ((2 * i + 1 + 1 : ℕ) : ℝ≥0) * (t / 2 ^ (n + 1))
            = ((i + 1 : ℕ) : ℝ≥0) * (t / 2 ^ n) := by
          push_cast
          field_simp
          ring
        rwa [e] at h2
    refine le_of_tendsto_of_tendsto' (hlim θ') (hlim θ) fun n => ?_
    rw [measure_gridEvent (hstep n), measure_gridEvent (hstep n)]
    exact ENNReal.ofReal_le_ofReal (gridSurvival_le (hstep n) _ θ θ' 0 0 hθ le_rfl)

/-- **Not reaching the boundary by time `t` is less likely for a larger drift.** -/
theorem measure_no_hit_le {a : ℝ≥0 → ℝ} (ha : Continuous a) {θ θ' : ℝ} (hθ : |θ| ≤ |θ'|)
    (t : ℝ≥0) : wienerMeasure {w | ¬∃ s ≤ t, a s ≤ |(driftPath θ' w).1 s|}
      ≤ wienerMeasure {w | ¬∃ s ≤ t, a s ≤ |(driftPath θ w).1 s|} := by
  have e : ∀ θ, {w : PathSpace | ¬∃ s ≤ t, a s ≤ |(driftPath θ w).1 s|}
      = ⋃ n : ℕ, {w | driftPath θ w ∈ stayBelow (fun s => a s - 1 / ((n : ℝ) + 1)) t} := fun θ => by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, stayBelow, not_exists, not_and, not_le]
    constructor
    · intro h
      obtain ⟨s, hs, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
        ⟨0, le_rfl, zero_le⟩ (f := fun s => a s - |(driftPath θ w).1 s|)
        (ha.sub (driftPath θ w).2.abs).continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (h s hs.2))
      refine ⟨n, fun r hr => ?_⟩
      have h1 : a s - |(driftPath θ w).1 s| ≤ a r - |(driftPath θ w).1 r| := hmin ⟨zero_le, hr⟩
      linarith
    · rintro ⟨n, h⟩ s hs
      have h1 := h s hs
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : ∀ θ, Monotone fun n : ℕ =>
      {w | driftPath θ w ∈ stayBelow (fun s => a s - 1 / ((n : ℝ) + 1)) t} := by
    intro θ n m hnm w hw s hs
    have h1 := hw s hs
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    beta_reduce at h1 ⊢
    linarith
  rw [e, e, (hmono θ').measure_iUnion, (hmono θ).measure_iUnion]
  exact iSup_mono fun n => measure_stayBelow_le (ha.sub continuous_const) hθ t

/-! ## The response time -/

variable {ρ ρ' : Measure (Bool × ℝ≥0)} {δ δ' σ : ℝ} {b : ℝ≥0 → ℝ}

/-- **Easier trials are faster, in distribution** (Strzalecki, p. 129): in the time-dependent
model, if `|δ| ≤ |δ'|`, the probability of a response time above `t` is at least as large with
drift `δ` as with drift `δ'`. -/
theorem claim_9_5_time_dominance (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0)
    (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) (h' : IsDDMPlus ρ' δ' σ b) (hδ : |δ| ≤ |δ'|)
    (t : ℝ≥0) : timeLaw ρ' (Set.Ioi t) ≤ timeLaw ρ (Set.Ioi t) := by
  have hac : Continuous fun t => b t / σ := hb.div_const σ
  have key : ∀ {ρ δ}, IsDDMPlus ρ δ σ b → timeLaw ρ (Set.Ioi t)
      = wienerMeasure {w | ¬∃ s ≤ t, b s / σ ≤ |(driftPath (δ / σ) w).1 s|} := fun {ρ δ} h => by
    have hm : Measurable fun w => hitTime (fun t => b t / σ) (driftPath (δ / σ) w).1 :=
      (measurable_hitTime hac).comp (measurable_driftPath _)
    rw [isDDMPlus_timeLaw hσ hb h0 hn h, Measure.map_apply hm measurableSet_Ioi]
    refine measure_congr ?_
    filter_upwards [(isDDMPlus_path_law hσ hb h0 hn h).1] with w hw
    refine propext ?_
    change t < _ ↔ ¬ _
    rw [← hits_and_hitTime_le_iff (isClosed_hitSet hac (driftPath (δ / σ) w).2) t, not_and, not_le]
    exact ⟨fun h _ => h, fun h => h hw⟩
  rw [key h, key h']
  refine measure_no_hit_le hac ?_ t
  rw [abs_div, abs_div]
  gcongr

/-- **The chronometric function is decreasing in `|δ|`** (Strzalecki, p. 129): in the
time-dependent model the mean response time is at least as large for the smaller `|δ|`. The means
are taken in `[0, ∞]`. -/
theorem claim_9_5_chronometric (hσ : 0 < σ) (hb : Continuous b) (h0 : 0 < b 0)
    (hn : ∀ t, 0 ≤ b t) (h : IsDDMPlus ρ δ σ b) (h' : IsDDMPlus ρ' δ' σ b) (hδ : |δ| ≤ |δ'|) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂timeLaw ρ' ≤ ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂timeLaw ρ := by
  have key : ∀ μ : Measure ℝ≥0, ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂μ
      = ∫⁻ s in Set.Ioi (0 : ℝ), μ {t : ℝ≥0 | s < (t : ℝ)} := fun μ => by
    rw [← lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun t => t.coe_nonneg)
      NNReal.continuous_coe.aemeasurable]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [key, key]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have e : {t : ℝ≥0 | s < (t : ℝ)} = Set.Ioi (⟨s, le_of_lt hs⟩ : ℝ≥0) := rfl
  rw [e]
  exact claim_9_5_time_dominance hσ hb h0 hn h h' hδ _

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal stopping on a grid: the value function

The backward induction behind Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130).
A process moves in steps `j = 0, 1, 2, …`; step `j` adds an independent `N(0, u j)` variable and
costs `κ`. The agent who stops at `x` gets `|x| / 2`. `gridValue u κ N j x` is the value at step
`j` with at most `N` further steps.

The value function is even, convex and has slope at most one half (`niceFn_gridValue`), is
increasing in `N` (`gridValue_le_succ`), decreasing in `j` if the steps get smaller
(`gridValue_antitone`), does not fall when the grid is refined (`gridValue_refine`), and equals
`|x| / 2` when `|x|` is large (`gridValue_le_parabola`, `gridValue_eq_of_large`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Even convex functions with slope at most one half. -/
def NiceFn (f : ℝ → ℝ) : Prop :=
  (∀ x y, |f x - f y| ≤ |x - y| / 2) ∧ (∀ x, f (-x) = f x) ∧ ConvexOn ℝ Set.univ f

/-- The reward `|x| / 2` is even, convex and has slope one half. -/
theorem niceFn_abs : NiceFn fun x => |x| / 2 := by
  refine ⟨fun x y => ?_, fun x => by simp only [abs_neg], ?_⟩
  · beta_reduce
    rw [← sub_div, abs_div, abs_two]
    have := abs_abs_sub_abs_le_abs_sub x y
    linarith
  · have h := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).smul (c := (1 / 2 : ℝ)) (by norm_num)
    refine h.congr fun x _ => ?_
    simp only [smul_eq_mul, Real.norm_eq_abs]
    ring

/-- Functions with bounded slope are continuous. -/
theorem NiceFn.continuous {f : ℝ → ℝ} (hf : NiceFn f) : Continuous f := by
  have h : LipschitzWith (1 / 2) f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    have := hf.1 x y
    push_cast
    linarith
  exact h.continuous

/-- Away from zero the excess over `|x| / 2` falls. -/
theorem NiceFn.excess_antitone {f : ℝ → ℝ} (hf : NiceFn f) {x y : ℝ} (hxy : |x| ≤ |y|) :
    f y - |y| / 2 ≤ f x - |x| / 2 := by
  have e : ∀ z, f z = f |z| := fun z => by
    rcases abs_choice z with h | h
    · rw [h]
    · rw [h, hf.2.1]
  have h1 := (abs_le.1 (hf.1 |y| |x|)).2
  rw [abs_of_nonneg (sub_nonneg.2 hxy), ← e, ← e] at h1
  linarith

/-! ## Gaussian averages -/

/-- The average of `f` over `x + N(0, s)`. -/
noncomputable def gaussAvg (s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x + y) ∂gaussianReal 0 s

/-- Functions with bounded slope are integrable. -/
theorem NiceFn.integrable {f : ℝ → ℝ} (hf : NiceFn f) (s : ℝ≥0) (x : ℝ) :
    Integrable (fun y => f (x + y)) (gaussianReal 0 s) := by
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine ((integrable_const |f x|).add (hid.abs.div_const 2)).mono'
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h1 := hf.1 (x + y) x
  rw [add_sub_cancel_left] at h1
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h2 := abs_sub_abs_le_abs_sub (f (x + y)) (f x)
  linarith

/-- The Gaussian law is symmetric. -/
theorem integral_gaussian_neg (s : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y, g (-y) ∂gaussianReal 0 s = ∫ y, g y ∂gaussianReal 0 s := by
  have h : (gaussianReal 0 s).map (fun y => -y) = gaussianReal 0 s := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [← h]
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- Gaussian averages are monotone in the function. -/
theorem gaussAvg_mono {f g : ℝ → ℝ} (hf : NiceFn f) (hg : NiceFn g) (h : ∀ x, f x ≤ g x) (s : ℝ≥0)
    (x : ℝ) : gaussAvg s f x ≤ gaussAvg s g x :=
  integral_mono (hf.integrable s x) (hg.integrable s x) fun _ => h _

/-- Gaussian averages are even, convex and have slope at most one half. -/
theorem niceFn_gaussAvg {f : ℝ → ℝ} (hf : NiceFn f) (s : ℝ≥0) : NiceFn (gaussAvg s f) := by
  refine ⟨fun x y => ?_, fun x => ?_, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  · unfold gaussAvg
    rw [← integral_sub (hf.integrable s x) (hf.integrable s y)]
    have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 s) (C := |x - y| / 2)
      (f := fun z => f (x + z) - f (y + z)) (Eventually.of_forall fun z => by
        have := hf.1 (x + z) (y + z)
        rwa [add_sub_add_right_eq_sub] at this)
    simpa using h
  · unfold gaussAvg
    rw [← integral_gaussian_neg s (g := fun y => f (x + y)) (hf.continuous.comp (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← hf.2.1]
    congr 1
    ring
  · unfold gaussAvg
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hf.integrable s x).const_mul a) ((hf.integrable s y).const_mul b)]
    refine integral_mono (hf.integrable s _) (((hf.integrable s x).const_mul a).add
      ((hf.integrable s y).const_mul b)) fun z => ?_
    have h := hf.2.2.2 (Set.mem_univ (x + z)) (Set.mem_univ (y + z)) ha hb hab
    simp only [smul_eq_mul] at h
    beta_reduce
    have e : a * x + b * y + z = a * (x + z) + b * (y + z) := by
      have : z = (a + b) * z := by rw [hab, one_mul]
      linear_combination this
    rw [e]
    exact h

/-- **Jensen**: a convex function is at most its Gaussian average. -/
theorem le_gaussAvg {f : ℝ → ℝ} (hf : NiceFn f) (s : ℝ≥0) (x : ℝ) : f x ≤ gaussAvg s f x := by
  have h1 : ∫ y, f (x + -y) ∂gaussianReal 0 s = gaussAvg s f x :=
    integral_gaussian_neg s (g := fun y => f (x + y)) (hf.continuous.comp (by fun_prop))
  have hi : Integrable (fun y => f (x + -y)) (gaussianReal 0 s) := by
    have h := hf.integrable s (-x)
    refine h.congr (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← hf.2.1]
    congr 1
    ring
  have h2 : ∫ _y, f x + f x ∂gaussianReal 0 s
      ≤ ∫ y, (f (x + y) + f (x + -y)) ∂gaussianReal 0 s := by
    refine integral_mono (integrable_const _) ((hf.integrable s x).add hi) fun y => ?_
    have h := hf.2.2.2 (Set.mem_univ (x + y)) (Set.mem_univ (x + -y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : 1 / 2 * (x + y) + 1 / 2 * (x + -y) = x := by ring
    rw [e] at h
    beta_reduce
    linarith
  rw [integral_add (hf.integrable s x) hi, h1, integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  unfold gaussAvg at h2 ⊢
  linarith

/-- Two Gaussian averages in a row are one with the sum of the variances. -/
theorem gaussAvg_gaussAvg {f : ℝ → ℝ} (hf : NiceFn f) (s r : ℝ≥0) (x : ℝ) :
    gaussAvg s (gaussAvg r f) x = gaussAvg (s + r) f x := by
  have hc : Continuous fun y => f (x + y) := hf.continuous.comp (by fun_prop)
  have h1 : gaussianReal 0 (s + r) = (gaussianReal 0 s) ∗ (gaussianReal 0 r) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
  unfold gaussAvg
  rw [h1, integral_conv (by rw [← h1]; exact hf.integrable _ x)]
  simp only [add_assoc]

/-- Averages of convex functions increase with the variance. -/
theorem gaussAvg_le_of_le {f : ℝ → ℝ} (hf : NiceFn f) {s r : ℝ≥0} (h : s ≤ r) (x : ℝ) :
    gaussAvg s f x ≤ gaussAvg r f x := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [← gaussAvg_gaussAvg hf]
  exact gaussAvg_mono hf (niceFn_gaussAvg hf d) (le_gaussAvg hf d) s x

/-! ## The value function -/

/-- The value at step `j` in state `x` with at most `N` further steps. -/
noncomputable def gridValue (u : ℕ → ℝ≥0) (κ : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => |x| / 2
  | N + 1, j, x => max (|x| / 2) (gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ)

/-- The value function is even, convex and has slope at most one half. -/
theorem niceFn_gridValue (u : ℕ → ℝ≥0) (κ : ℝ) (N : ℕ) : ∀ j, NiceFn (gridValue u κ N j) := by
  induction N with
  | zero => exact fun _ => niceFn_abs
  | succ N ih =>
    intro j
    have h1 := niceFn_abs
    have h2 := niceFn_gaussAvg (ih (j + 1)) (u j)
    refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
    · simp only [gridValue]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h1.1 x y) ?_)
      rw [sub_sub_sub_cancel_right]
      exact h2.1 x y
    · simp only [gridValue]
      rw [abs_neg, h2.2.1]
    · have h3 : ConvexOn ℝ Set.univ fun x => gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ :=
        h2.2.2.sub (concaveOn_const κ convex_univ)
      exact h1.2.2.sup h3

/-- Stopping at once is always possible. -/
theorem abs_le_gridValue (u : ℕ → ℝ≥0) (κ : ℝ) (N j : ℕ) (x : ℝ) :
    |x| / 2 ≤ gridValue u κ N j x := by
  cases N with
  | zero => exact le_rfl
  | succ N => exact le_max_left _ _

/-- Continuing for one step is always possible. -/
theorem continue_le_gridValue (u : ℕ → ℝ≥0) (κ : ℝ) (N j : ℕ) (x : ℝ) :
    gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ ≤ gridValue u κ (N + 1) j x := le_max_right _ _

/-- Where stopping is not optimal the value is the value of continuing. -/
theorem gridValue_eq_continue {u : ℕ → ℝ≥0} {κ : ℝ} {N j : ℕ} {x : ℝ}
    (h : |x| / 2 < gridValue u κ (N + 1) j x) :
    gridValue u κ (N + 1) j x = gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ := by
  simp only [gridValue] at h ⊢
  rcases max_choice (|x| / 2) (gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ) with h1 | h1
  · rw [h1] at h
    exact absurd h (lt_irrefl _)
  · exact h1

/-- The value increases with the number of steps that are left. -/
theorem gridValue_le_succ (u : ℕ → ℝ≥0) (κ : ℝ) (N : ℕ) :
    ∀ j x, gridValue u κ N j x ≤ gridValue u κ (N + 1) j x := by
  induction N with
  | zero => exact fun j x => abs_le_gridValue u κ 1 j x
  | succ N ih =>
    intro j x
    refine max_le_max le_rfl (sub_le_sub_right ?_ κ)
    exact gaussAvg_mono (niceFn_gridValue u κ N _) (niceFn_gridValue u κ (N + 1) _) (ih (j + 1)) _ x

/-- The value increases with the number of steps that are left. -/
theorem gridValue_mono (u : ℕ → ℝ≥0) (κ : ℝ) (j : ℕ) (x : ℝ) :
    Monotone fun N => gridValue u κ N j x :=
  monotone_nat_of_le_succ fun N => gridValue_le_succ u κ N j x

/-- **The option value of waiting is decreasing**: if later steps carry less information, the
value falls over time. -/
theorem gridValue_antitone {u : ℕ → ℝ≥0} (hu : Antitone u) (κ : ℝ) (N : ℕ) (x : ℝ) :
    Antitone fun j => gridValue u κ N j x := by
  suffices h : ∀ N j x, gridValue u κ N (j + 1) x ≤ gridValue u κ N j x from
    antitone_nat_of_succ_le fun j => h N j x
  intro N
  induction N with
  | zero => exact fun _ _ => le_rfl
  | succ N ih =>
    intro j x
    refine max_le_max le_rfl (sub_le_sub_right ?_ κ)
    exact (gaussAvg_le_of_le (niceFn_gridValue u κ N _) (hu (Nat.le_succ j)) x).trans
      (gaussAvg_mono (niceFn_gridValue u κ N _) (niceFn_gridValue u κ N _) (ih (j + 1)) _ x)

/-- **Refining the grid does not lower the value.** -/
theorem gridValue_refine {u u' : ℕ → ℝ≥0} (hu : ∀ j, u j = u' (2 * j) + u' (2 * j + 1)) (κ : ℝ)
    (N : ℕ) : ∀ j x, gridValue u κ N j x ≤ gridValue u' (κ / 2) (2 * N) (2 * j) x := by
  induction N with
  | zero => exact fun _ _ => le_rfl
  | succ N ih =>
    intro j x
    have n1 := niceFn_gridValue u κ N (j + 1)
    have n2 := niceFn_gridValue u' (κ / 2) (2 * N) (2 * j + 2)
    have n3 := niceFn_gridValue u' (κ / 2) (2 * N + 1) (2 * j + 1)
    refine max_le (abs_le_gridValue _ _ _ _ _) ?_
    have h1 : gaussAvg (u j) (gridValue u κ N (j + 1)) x
        ≤ gaussAvg (u' (2 * j)) (gaussAvg (u' (2 * j + 1))
          (gridValue u' (κ / 2) (2 * N) (2 * j + 2))) x := by
      rw [gaussAvg_gaussAvg n2, ← hu]
      exact gaussAvg_mono n1 n2 (ih (j + 1)) _ x
    have h2 : gaussAvg (u' (2 * j)) (gaussAvg (u' (2 * j + 1))
          (gridValue u' (κ / 2) (2 * N) (2 * j + 2))) x - κ / 2
        ≤ gaussAvg (u' (2 * j)) (gridValue u' (κ / 2) (2 * N + 1) (2 * j + 1)) x := by
      have n4 := niceFn_gaussAvg n2 (u' (2 * j + 1))
      have h3 : gaussAvg (u' (2 * j)) (gaussAvg (u' (2 * j + 1))
          (gridValue u' (κ / 2) (2 * N) (2 * j + 2))) x - κ / 2
          = ∫ y, (gaussAvg (u' (2 * j + 1)) (gridValue u' (κ / 2) (2 * N) (2 * j + 2)) (x + y)
            - κ / 2) ∂gaussianReal 0 (u' (2 * j)) := by
        rw [integral_sub (n4.integrable _ x) (integrable_const _), integral_const]
        simp [gaussAvg]
      rw [h3]
      exact integral_mono ((n4.integrable _ x).sub (integrable_const _)) (n3.integrable _ x)
        fun y => continue_le_gridValue u' (κ / 2) (2 * N) (2 * j + 1) (x + y)
    have h4 := continue_le_gridValue u' (κ / 2) (2 * N + 1) (2 * j) x
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    linarith

/-! ## An upper bound -/

/-- The parabola that touches `x / 2` at `a`. -/
noncomputable def parabola (a x : ℝ) : ℝ := x / 2 + (x - a) ^ 2 / (4 * a)

/-- The parabola lies above `|x| / 2`. -/
theorem abs_le_parabola {a : ℝ} (ha : 0 < a) (x : ℝ) : |x| / 2 ≤ parabola a x := by
  unfold parabola
  rcases abs_choice x with h | h
  · rw [h]
    have : 0 ≤ (x - a) ^ 2 / (4 * a) := by positivity
    linarith
  · rw [h]
    have h1 : 0 ≤ (x + a) ^ 2 / (4 * a) := by positivity
    have h2 : (x - a) ^ 2 / (4 * a) = (x + a) ^ 2 / (4 * a) - x := by field_simp; ring
    linarith

/-- The Gaussian average of the parabola. -/
theorem integral_parabola {a : ℝ} (ha : 0 < a) (s : ℝ≥0) (x : ℝ) :
    Integrable (fun y => parabola a (x + y)) (gaussianReal 0 s) ∧
      ∫ y, parabola a (x + y) ∂gaussianReal 0 s = parabola a x + s / (4 * a) := by
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hv : ∫ y, y ^ 2 ∂gaussianReal 0 s = s := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := s)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  have hm : ∫ y, y ∂gaussianReal 0 s = 0 := integral_id_gaussianReal
  have e : ∀ y, parabola a (x + y)
      = parabola a x + ((1 / 2 + (x - a) / (2 * a)) * y + 1 / (4 * a) * y ^ 2) := fun y => by
    unfold parabola
    field_simp
    ring
  have hi : Integrable (fun y : ℝ => (1 / 2 + (x - a) / (2 * a)) * y + 1 / (4 * a) * y ^ 2)
      (gaussianReal 0 s) := (hid.const_mul _).add (hsq.const_mul _)
  simp only [e]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_add (hid.const_mul _) (hsq.const_mul _),
    integral_const_mul, integral_const_mul, hm, hv, integral_const]
  simp
  ring

/-- **Large values**: if a step is worth less than its cost at `a`, that is `u j ≤ 4 a κ`, the
value lies below the parabola. -/
theorem gridValue_le_parabola {u : ℕ → ℝ≥0} {κ a : ℝ} (ha : 0 < a) (hu : ∀ j, (u j : ℝ) ≤ 4 * a * κ)
    (N : ℕ) : ∀ j x, gridValue u κ N j x ≤ parabola a x := by
  induction N with
  | zero => exact fun _ x => abs_le_parabola ha x
  | succ N ih =>
    intro j x
    refine max_le (abs_le_parabola ha x) ?_
    obtain ⟨h1, h2⟩ := integral_parabola ha (u j) x
    have h3 : gaussAvg (u j) (gridValue u κ N (j + 1)) x ≤ parabola a x + u j / (4 * a) := by
      rw [← h2]
      exact integral_mono ((niceFn_gridValue u κ N _).integrable _ x) h1 fun y => ih (j + 1) _
    have h4 : (u j : ℝ) / (4 * a) ≤ κ := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hu j]
    linarith

/-- For `|x| ≥ a` stopping is optimal. -/
theorem gridValue_eq_of_large {u : ℕ → ℝ≥0} {κ a : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ)
    (hu : ∀ j, (u j : ℝ) ≤ 4 * a * κ) (N j : ℕ) {x : ℝ} (hx : a ≤ |x|) :
    gridValue u κ N j x = |x| / 2 := by
  refine le_antisymm ?_ (abs_le_gridValue _ _ _ _ _)
  have e : gridValue u κ N j x = gridValue u κ N j |x| := by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, (niceFn_gridValue u κ N j).2.1]
  have h1 := gridValue_le_parabola (ha.trans_le hx) (fun j => (hu j).trans (by gcongr)) N j |x|
  rw [e]
  simpa [parabola] using h1

/-- The gain from waiting is at most `a / 4`. -/
theorem gridValue_excess_le {u : ℕ → ℝ≥0} {κ a : ℝ} (ha : 0 < a) (hu : ∀ j, (u j : ℝ) ≤ 4 * a * κ)
    (N j : ℕ) (x : ℝ) : gridValue u κ N j x - |x| / 2 ≤ a / 4 := by
  have h1 := (niceFn_gridValue u κ N j).excess_antitone (x := 0) (y := x) (by simp)
  have h2 := gridValue_le_parabola ha hu N j 0
  have h3 : parabola a 0 = a / 4 := by unfold parabola; field_simp; ring
  rw [h3] at h2
  simp only [abs_zero, zero_div, sub_zero] at h1
  linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal stopping on a grid: verification

The value function of `StoppingValue` is the value of the stopping problem. For a process `ξ` with
independent Gaussian steps (`IsGaussWalk`), the value along the process, less the cost paid so far,
falls on average (`integral_stopped_le`), and stays constant on average as long as waiting is
strictly better than stopping (`integral_stopped_eq`). Used in the proof of Strzalecki, *Stochastic
Choice Theory*, Proposition 9.10 (p. 130).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The process `ξ` is adapted to the information `G`, starts from an integrable variable, and step
`j` adds an `N(0, u j)` variable that is independent of the information at `j`. -/
def IsGaussWalk (G : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (u : ℕ → ℝ≥0) (P : Measure Ω) : Prop :=
  (∀ j, Measurable[G j] (ξ j)) ∧ Integrable (ξ 0) P ∧
    ∀ j, HasLaw (fun ω => ξ (j + 1) ω - ξ j ω) (gaussianReal 0 (u j)) P ∧
      Indep (MeasurableSpace.comap (fun ω => ξ (j + 1) ω - ξ j ω) inferInstance) (G j) P

variable {G : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {u : ℕ → ℝ≥0}

/-- The walk is a random variable at every step. -/
theorem IsGaussWalk.measurable (h : IsGaussWalk G ξ u P) (j : ℕ) : Measurable (ξ j) :=
  (h.1 j).mono (G.le j) le_rfl

/-- The walk is integrable at every step. -/
theorem IsGaussWalk.integrable (h : IsGaussWalk G ξ u P) (j : ℕ) : Integrable (ξ j) P := by
  induction j with
  | zero => exact h.2.1
  | succ j ih =>
    have h1 : Integrable (fun ω => ξ (j + 1) ω - ξ j ω) P := by
      have h2 : Integrable (fun y : ℝ => y) (gaussianReal 0 (u j)) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      rw [← (h.2.2 j).1.map_eq] at h2
      exact (integrable_map_measure (by fun_prop) (h.2.2 j).1.aemeasurable).1 h2
    refine (ih.add h1).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, add_sub_cancel]

/-- Functions with bounded slope are integrable along an integrable variable. -/
theorem NiceFn.integrable_comp [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : NiceFn f) {Z : Ω → ℝ}
    (hZ : Integrable Z P) : Integrable (fun ω => f (Z ω)) P := by
  refine ((integrable_const |f 0|).add (hZ.abs.div_const 2)).mono'
    (hf.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have h1 := hf.1 (Z ω) 0
  rw [sub_zero] at h1
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h2 := abs_sub_abs_le_abs_sub (f (Z ω)) (f 0)
  linarith

/-- **One step**: on an event known at step `j`, the average of `f` at step `j + 1` is the average
of the Gaussian average of `f` at step `j`. -/
theorem IsGaussWalk.setIntegral_succ [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P)
    {f : ℝ → ℝ} (hf : NiceFn f) {j : ℕ} {A : Set Ω} (hA : MeasurableSet[G j] A) :
    ∫ ω in A, f (ξ (j + 1) ω) ∂P = ∫ ω in A, gaussAvg (u j) f (ξ j ω) ∂P := by
  have hAm : MeasurableSet A := G.le j _ hA
  set D : Ω → ℝ := fun ω => ξ (j + 1) ω - ξ j ω with hD
  set Z : Ω → ℝ × ℝ := fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, ξ j ω) with hZ
  have hDm : Measurable D := (h.measurable (j + 1)).sub (h.measurable j)
  have hAi : Measurable[G j] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hZG : Measurable[G j] Z := hAi.prodMk (h.1 j)
  have hZm : Measurable Z := hZG.mono (G.le j) le_rfl
  have hind : IndepFun D Z P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (h.2.2 j).2 (measurable_iff_comap_le.1 hZG)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hDm.aemeasurable hZm.aemeasurable).1 hind
  rw [(h.2.2 j).1.map_eq] at hprod
  have hPZ : IsProbabilityMeasure (P.map Z) := ⟨by
    rw [Measure.map_apply hZm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set Φ : ℝ × (ℝ × ℝ) → ℝ := fun p => p.2.1 * f (p.2.2 + p.1) with hΦ
  have hΦc : Continuous Φ := by
    have := hf.continuous
    fun_prop
  have hΦe : ∀ ω, Φ (D ω, Z ω) = A.indicator (fun ω => f (ξ (j + 1) ω)) ω := fun ω => by
    simp only [hΦ, hD, hZ, add_sub_cancel]
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  have hint : Integrable Φ ((gaussianReal 0 (u j)).prod (P.map Z)) := by
    rw [← hprod, integrable_map_measure hΦc.aestronglyMeasurable (hDm.prodMk hZm).aemeasurable]
    refine ((hf.integrable_comp (h.integrable (j + 1))).indicator hAm).congr
      (Eventually.of_forall fun ω => ?_)
    exact (hΦe ω).symm
  have h1 : ∫ ω, Φ (D ω, Z ω) ∂P = ∫ p, Φ p ∂((gaussianReal 0 (u j)).prod (P.map Z)) := by
    rw [← hprod, integral_map (hDm.prodMk hZm).aemeasurable hΦc.aestronglyMeasurable]
  rw [integral_prod_symm _ hint, integral_map hZm.aemeasurable
    hint.integral_prod_right.aestronglyMeasurable] at h1
  simp only [hΦe] at h1
  rw [integral_indicator hAm] at h1
  rw [h1, ← integral_indicator hAm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [hΦ, hZ, integral_const_mul]
  by_cases hω : ω ∈ A
  · simp [hω, gaussAvg]
  · simp [hω]

/-- The value along the process less the cost paid so far. -/
noncomputable def netValue (u : ℕ → ℝ≥0) (κ : ℝ) (N : ℕ) (ξ : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  gridValue u κ (N - j) j (ξ j ω) - κ * j

/-- The change of the net value in one step, on an event known before the step. -/
theorem setIntegral_netValue_succ [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    (N : ℕ) {j : ℕ} {A : Set Ω} (hA : MeasurableSet[G j] A) :
    Integrable (netValue u κ N ξ (j + 1)) P ∧ Integrable (netValue u κ N ξ j) P ∧
    ∫ ω in A, (netValue u κ N ξ (j + 1) ω - netValue u κ N ξ j ω) ∂P
      = ∫ ω in A, (gaussAvg (u j) (gridValue u κ (N - (j + 1)) (j + 1)) (ξ j ω) - κ
        - gridValue u κ (N - j) j (ξ j ω)) ∂P := by
  have n1 := niceFn_gridValue u κ (N - (j + 1)) (j + 1)
  have n2 := niceFn_gridValue u κ (N - j) j
  have i1 := n1.integrable_comp (h.integrable (j + 1))
  have i2 := n2.integrable_comp (h.integrable j)
  have i3 := (niceFn_gaussAvg n1 (u j)).integrable_comp (h.integrable j)
  have j1 : Integrable (netValue u κ N ξ (j + 1)) P := i1.sub (integrable_const _)
  have j2 : Integrable (netValue u κ N ξ j) P := i2.sub (integrable_const _)
  refine ⟨j1, j2, ?_⟩
  have h1 := h.setIntegral_succ n1 hA
  have hc : IntegrableOn (fun _ : Ω => κ) A P := (integrable_const κ).integrableOn
  have e1 : ∫ ω in A, (netValue u κ N ξ (j + 1) ω - netValue u κ N ξ j ω) ∂P
      = ∫ ω in A, (gridValue u κ (N - (j + 1)) (j + 1) (ξ (j + 1) ω)
        - (gridValue u κ (N - j) j (ξ j ω) + κ)) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [netValue]
    push_cast
    ring
  have e2 : ∫ ω in A, (gaussAvg (u j) (gridValue u κ (N - (j + 1)) (j + 1)) (ξ j ω) - κ
        - gridValue u κ (N - j) j (ξ j ω)) ∂P
      = ∫ ω in A, (gaussAvg (u j) (gridValue u κ (N - (j + 1)) (j + 1)) (ξ j ω)
        - (gridValue u κ (N - j) j (ξ j ω) + κ)) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    ring
  have hs : IntegrableOn (fun ω => gridValue u κ (N - j) j (ξ j ω) + κ) A P :=
    i2.integrableOn.add hc
  rw [e1, e2, integral_sub i1.integrableOn hs, integral_sub i3.integrableOn hs, h1]

/-- The net value stopped at `min ν k`: it is integrable, and the change from `k` to `k + 1` is
the change on the event `k < ν`. -/
theorem integral_netValue_min [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    {N : ℕ} {ν : Ω → ℕ} (hν : ∀ j, MeasurableSet[G j] {ω | ν ω ≤ j}) (k : ℕ) (hk : k ≤ N) :
    Integrable (fun ω => netValue u κ N ξ (min (ν ω) k) ω) P ∧ (k < N →
      ∫ ω, netValue u κ N ξ (min (ν ω) (k + 1)) ω ∂P = ∫ ω, netValue u κ N ξ (min (ν ω) k) ω ∂P
        + ∫ ω in {ω | ν ω ≤ k}ᶜ, (netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) ∂P) := by
  have hA : ∀ k, MeasurableSet[G k] {ω | ν ω ≤ k}ᶜ := fun k => (hν k).compl
  have e : ∀ k ω, netValue u κ N ξ (min (ν ω) (k + 1)) ω = netValue u κ N ξ (min (ν ω) k) ω
      + ({ω | ν ω ≤ k}ᶜ).indicator
        (fun ω => netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) ω := fun k ω => by
    by_cases hω : ν ω ≤ k
    · rw [Set.indicator_of_notMem (by simpa using hω), min_eq_left hω, min_eq_left (by omega),
        add_zero]
    · rw [Set.indicator_of_mem (by simpa using hω), min_eq_right (by omega),
        min_eq_right (by omega)]
      ring
  have hD : ∀ k, Integrable (({ω | ν ω ≤ k}ᶜ).indicator
      fun ω => netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) P := fun k => by
    obtain ⟨h1, h2, -⟩ := setIntegral_netValue_succ h κ N (hA k)
    exact (h1.sub h2).indicator (G.le k _ (hA k))
  have hI : ∀ k ≤ N, Integrable (fun ω => netValue u κ N ξ (min (ν ω) k) ω) P := fun k => by
    induction k with
    | zero =>
      intro _
      simp only [Nat.min_zero]
      exact ((niceFn_gridValue u κ _ _).integrable_comp (h.integrable 0)).sub (integrable_const _)
    | succ k ih =>
      intro hk
      simp only [e]
      exact (ih (by omega)).add (hD k)
  refine ⟨hI k hk, fun _ => ?_⟩
  simp only [e]
  rw [integral_add (hI k hk) (hD k), integral_indicator (G.le k _ (hA k))]

/-- **No stopping rule does better than the value function.** -/
theorem integral_stopped_le [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    {N : ℕ} {ν : Ω → ℕ} (hν : ∀ j, MeasurableSet[G j] {ω | ν ω ≤ j}) (hN : ∀ ω, ν ω ≤ N) :
    Integrable (fun ω => netValue u κ N ξ (ν ω) ω) P ∧
      ∫ ω, netValue u κ N ξ (ν ω) ω ∂P ≤ ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := by
  have key : ∀ k ≤ N, ∫ ω, netValue u κ N ξ (min (ν ω) k) ω ∂P
      ≤ ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := fun k => by
    induction k with
    | zero => intro _; simp [netValue]
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      rw [(integral_netValue_min h κ hν k (by omega)).2 hkN]
      have h1 := (setIntegral_netValue_succ h κ N (hν k).compl).2.2
      have h2 : ∫ ω in {ω | ν ω ≤ k}ᶜ, (netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) ∂P
          ≤ 0 := by
        rw [h1]
        refine integral_nonpos fun ω => ?_
        have h3 := continue_le_gridValue u κ (N - (k + 1)) k (ξ k ω)
        rw [show N - (k + 1) + 1 = N - k by omega] at h3
        change _ ≤ (0 : ℝ)
        linarith
      linarith [ih (by omega)]
  have h1 := (integral_netValue_min h κ hν N le_rfl).1
  have h2 := key N le_rfl
  simp only [min_eq_left (hN _)] at h1 h2
  exact ⟨h1, h2⟩

/-- **Waiting while it is strictly better loses nothing.** -/
theorem integral_stopped_eq [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    {N : ℕ} {ν : Ω → ℕ} (hν : ∀ j, MeasurableSet[G j] {ω | ν ω ≤ j}) (hN : ∀ ω, ν ω ≤ N)
    (hw : ∀ ω, ∀ j < ν ω, |ξ j ω| / 2 < gridValue u κ (N - j) j (ξ j ω)) :
    ∫ ω, netValue u κ N ξ (ν ω) ω ∂P = ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := by
  have key : ∀ k ≤ N, ∫ ω, netValue u κ N ξ (min (ν ω) k) ω ∂P
      = ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := fun k => by
    induction k with
    | zero => intro _; simp [netValue]
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      rw [(integral_netValue_min h κ hν k (by omega)).2 hkN, ih (by omega),
        (setIntegral_netValue_succ h κ N (hν k).compl).2.2]
      have h2 : ∫ ω in {ω | ν ω ≤ k}ᶜ, (gaussAvg (u k) (gridValue u κ (N - (k + 1)) (k + 1)) (ξ k ω)
          - κ - gridValue u κ (N - k) k (ξ k ω)) ∂P = 0 := by
        refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) (G.le k _ (hν k).compl)
          fun ω hω => ?_).trans (by simp)
        have h3 := hw ω k (not_le.1 hω)
        have h4 : N - k = N - (k + 1) + 1 := by omega
        beta_reduce
        rw [h4] at h3 ⊢
        rw [gridValue_eq_continue h3, sub_self]
      rw [h2, add_zero]
  have h2 := key N le_rfl
  simp only [min_eq_left (hN _)] at h2
  exact h2

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The stopping boundary of the Chernoff model

The function `k` of Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130). The process
is the posterior mean difference; by time `t` it has accumulated the variance `v t`, where later
periods add less variance (`IsLearningCurve`). At time `t` in state `x` waiting is worthwhile
(`Waiting v c t x`) if on some dyadic grid, from some grid time after `t`, the value with finitely
many steps is above `|x| / 2`. The boundary `stopLevel v c t` is the supremum of the states
`x ≥ 0` where waiting is worthwhile.

Main facts: `waiting_iff` (waiting is worthwhile if and only if `|x| < stopLevel v c t`),
`antitone_stopLevel` (the boundary is decreasing), `isClosed_stopLevel_hit` and
`measurableSet_exists_stopLevel_hit` (the first hitting time of the boundary is attained and is a
stopping time, although the boundary need not be known to be continuous).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The accumulated variance `v` is increasing, grows less in later periods, and grows at most at
the rate `L`. -/
def IsLearningCurve (v : ℝ≥0 → ℝ≥0) (L : ℝ≥0) : Prop :=
  Monotone v ∧ (∀ h, Antitone fun q => v (q + h) - v q) ∧ ∀ q h, v (q + h) - v q ≤ L * h

/-- The variance added in step `j` of the grid with mesh `2⁻ⁿ`. -/
noncomputable def gridVar (v : ℝ≥0 → ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  v (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) - v ((j : ℝ≥0) / 2 ^ n)

/-- The value function on the grid with mesh `2⁻ⁿ`, when waiting costs `c` per unit of time. -/
noncomputable def levelValue (v : ℝ≥0 → ℝ≥0) (c : ℝ) (n N j : ℕ) (x : ℝ) : ℝ :=
  gridValue (gridVar v n) (c / 2 ^ n) N j x

variable {v : ℝ≥0 → ℝ≥0} {L : ℝ≥0} {c : ℝ}

/-- Later steps of a grid add less variance. -/
theorem antitone_gridVar (hv : IsLearningCurve v L) (n : ℕ) : Antitone (gridVar v n) := by
  intro i j hij
  have h := hv.2.1 (1 / 2 ^ n) (show (i : ℝ≥0) / 2 ^ n ≤ (j : ℝ≥0) / 2 ^ n by gcongr)
  simpa only [gridVar, Nat.cast_add, Nat.cast_one, add_div] using h

/-- A step of the grid adds at most the variance `L 2⁻ⁿ`. -/
theorem gridVar_le (hv : IsLearningCurve v L) (n j : ℕ) :
    (gridVar v n j : ℝ) ≤ L * (1 / 2 ^ n) := by
  have h := hv.2.2 ((j : ℝ≥0) / 2 ^ n) (1 / 2 ^ n)
  have h' : gridVar v n j ≤ L * (1 / 2 ^ n) := by
    simpa only [gridVar, Nat.cast_add, Nat.cast_one, add_div] using h
  exact_mod_cast h'

/-- A step is two steps of the next finer grid. -/
theorem gridVar_split (hv : IsLearningCurve v L) (n j : ℕ) :
    gridVar v n j = gridVar v (n + 1) (2 * j) + gridVar v (n + 1) (2 * j + 1) := by
  have e1 : ((2 * j : ℕ) : ℝ≥0) / 2 ^ (n + 1) = (j : ℝ≥0) / 2 ^ n := by
    push_cast; field_simp; ring
  have e2 : ((2 * j + 1 + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1) = ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    push_cast; field_simp; ring
  have h1 : v (((2 * j : ℕ) : ℝ≥0) / 2 ^ (n + 1)) ≤ v (((2 * j + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1)) :=
    hv.1 (by gcongr; omega)
  have h2 : v (((2 * j + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1))
      ≤ v (((2 * j + 1 + 1 : ℕ) : ℝ≥0) / 2 ^ (n + 1)) := hv.1 (by gcongr; omega)
  unfold gridVar
  rw [← e1, ← e2]
  exact ((add_comm _ _).trans (tsub_add_tsub_cancel h2 h1)).symm

/-- The value on a finer grid is at least as large. -/
theorem levelValue_refine (hv : IsLearningCurve v L) (c : ℝ) (n N j m : ℕ) (x : ℝ) :
    levelValue v c n N j x ≤ levelValue v c (n + m) (2 ^ m * N) (2 ^ m * j) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    have h := gridValue_refine (u := gridVar v (n + m)) (u' := gridVar v (n + m + 1))
      (gridVar_split hv (n + m)) (c / 2 ^ (n + m)) (2 ^ m * N) (2 ^ m * j) x
    have e : c / 2 ^ (n + m) / 2 = c / 2 ^ (n + m + 1) := by rw [pow_succ]; field_simp
    rw [e] at h
    rw [show 2 ^ (m + 1) * N = 2 * (2 ^ m * N) by ring,
      show 2 ^ (m + 1) * j = 2 * (2 ^ m * j) by ring]
    exact h

/-- At time `t` in state `x` waiting is worthwhile. -/
def Waiting (v : ℝ≥0 → ℝ≥0) (c : ℝ) (t : ℝ≥0) (x : ℝ) : Prop :=
  ∃ n N j : ℕ, t < (j : ℝ≥0) / 2 ^ n ∧ |x| / 2 < levelValue v c n N j x

/-- The stopping boundary: the supremum of the states where waiting is worthwhile. -/
noncomputable def stopLevel (v : ℝ≥0 → ℝ≥0) (c : ℝ) (t : ℝ≥0) : ℝ :=
  sSup {x | 0 ≤ x ∧ Waiting v c t x}

/-- If waiting is worthwhile, it is so closer to zero and earlier. -/
theorem Waiting.mono {t s : ℝ≥0} {x y : ℝ} (h : Waiting v c t x) (hst : s ≤ t) (hyx : |y| ≤ |x|) :
    Waiting v c s y := by
  obtain ⟨n, N, j, h1, h2⟩ := h
  refine ⟨n, N, j, hst.trans_lt h1, ?_⟩
  have h3 := (niceFn_gridValue (gridVar v n) (c / 2 ^ n) N j).excess_antitone hyx
  unfold levelValue at h2 ⊢
  linarith

/-- The pairs of a time and a state where waiting is worthwhile form an open set. -/
theorem isOpen_waiting (v : ℝ≥0 → ℝ≥0) (c : ℝ) : IsOpen {p : ℝ≥0 × ℝ | Waiting v c p.1 p.2} := by
  have e : {p : ℝ≥0 × ℝ | Waiting v c p.1 p.2} = ⋃ (n : ℕ) (N : ℕ) (j : ℕ),
      {p : ℝ≥0 × ℝ | p.1 < (j : ℝ≥0) / 2 ^ n} ∩ {p | |p.2| / 2 < levelValue v c n N j p.2} := by
    ext p
    simp only [Waiting, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [e]
  refine isOpen_iUnion fun n => isOpen_iUnion fun N => isOpen_iUnion fun j => ?_
  have h1 := (niceFn_gridValue (gridVar v n) (c / 2 ^ n) N j).continuous
  exact (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (by fun_prop) (h1.comp continuous_snd))

/-- Waiting is not worthwhile for `|x| ≥ L / (4 c)`. -/
theorem Waiting.lt (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {t : ℝ≥0} {x : ℝ}
    (h : Waiting v c t x) : |x| < L / (4 * c) := by
  obtain ⟨n, N, j, -, h2⟩ := h
  by_contra hn
  rw [not_lt] at hn
  have hL' : (0 : ℝ) < L := hL
  refine h2.ne' (gridValue_eq_of_large (a := L / (4 * c)) (by positivity) (by positivity)
    (fun j => ?_) N j hn)
  refine (gridVar_le hv n j).trans (le_of_eq ?_)
  field_simp

/-- The gain from waiting is at most `L / (16 c)`. -/
theorem levelValue_excess_le (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (n N j : ℕ)
    (x : ℝ) : levelValue v c n N j x - |x| / 2 ≤ L / (4 * c) / 4 := by
  have hL' : (0 : ℝ) < L := hL
  refine gridValue_excess_le (by positivity) (fun j => ?_) N j x
  refine (gridVar_le hv n j).trans (le_of_eq ?_)
  field_simp

/-- **Waiting is worthwhile exactly below the boundary.** -/
theorem waiting_iff (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (t : ℝ≥0) (x : ℝ) :
    Waiting v c t x ↔ |x| < stopLevel v c t := by
  have hbdd : BddAbove {x | 0 ≤ x ∧ Waiting v c t x} :=
    ⟨L / (4 * c), fun y hy => (le_abs_self y).trans (hy.2.lt hv hL hc).le⟩
  constructor
  · intro h
    have h1 : Waiting v c t |x| := h.mono le_rfl (abs_abs x).le
    have h2 : IsOpen {y : ℝ | Waiting v c t y} :=
      (isOpen_waiting v c).preimage (Continuous.prodMk_right t)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h2 |x| h1
    have h3 : Waiting v c t (|x| + ε / 2) := hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith)
    have h4 := le_csSup hbdd ⟨by positivity, h3⟩
    unfold stopLevel
    linarith
  · intro h
    have hne : {x | 0 ≤ x ∧ Waiting v c t x}.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      rw [stopLevel, hn, Real.sSup_empty] at h
      exact absurd h (not_lt.2 (abs_nonneg x))
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne h
    exact hy.2.mono le_rfl (hxy.le.trans (le_abs_self y))

/-- The boundary is nonnegative. -/
theorem stopLevel_nonneg (v : ℝ≥0 → ℝ≥0) (c : ℝ) (t : ℝ≥0) : 0 ≤ stopLevel v c t :=
  Real.sSup_nonneg fun _ hx => hx.1

/-- The boundary is bounded by `L / (4 c)`. -/
theorem stopLevel_le (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (t : ℝ≥0) :
    stopLevel v c t ≤ L / (4 * c) :=
  Real.sSup_le (fun y hy => (le_abs_self y).trans (hy.2.lt hv hL hc).le) (by positivity)

/-- **The boundary is decreasing in time.** -/
theorem antitone_stopLevel (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) :
    Antitone (stopLevel v c) := by
  intro s t hst
  refine le_of_forall_lt fun x hx => ?_
  rcases lt_or_ge x 0 with h | h
  · exact h.trans_le (stopLevel_nonneg v c s)
  · rw [← abs_of_nonneg h] at hx ⊢
    exact (waiting_iff hv hL hc s x).1 (((waiting_iff hv hL hc t x).2 hx).mono hst le_rfl)

/-- The times at which a continuous path is outside the boundary form a closed set. -/
theorem isClosed_stopLevel_hit (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c)
    {m : ℝ≥0 → ℝ} (hm : Continuous m) : IsClosed {t | stopLevel v c t ≤ |m t|} := by
  have e : {t | stopLevel v c t ≤ |m t|} = {t | Waiting v c t (m t)}ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, waiting_iff hv hL hc, not_lt]
  rw [e]
  exact ((isOpen_waiting v c).preimage (continuous_id.prodMk hm)).isClosed_compl

/-- **Whether the boundary has been reached by time `t` is known at time `t`.** -/
theorem measurableSet_exists_stopLevel_hit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (had : ∀ t, Measurable[F t] (X t)) (hX : ∀ ω, Continuous fun t => X t ω)
    (t : ℝ≥0) : MeasurableSet[F t] {ω | ∃ s ≤ t, stopLevel v c s ≤ |X s ω|} := by
  set d : ℕ → ℝ≥0 := fun i => min (TopologicalSpace.denseSeq ℝ≥0 i) t with hd
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with he
  set e' : ℕ → ℝ≥0 := fun m => 1 / ((m : ℝ≥0) + 1) with he'
  have hee : ∀ m, ((e' m : ℝ≥0) : ℝ) = e m := fun m => by simp [he, he']
  have hepos : ∀ m, 0 < e m := fun m => by positivity
  have hS : {ω | ∃ s ≤ t, stopLevel v c s ≤ |X s ω|}
      = ⋂ m : ℕ, ⋃ i : ℕ, {ω | stopLevel v c (d i + e' m) ≤ |X (d i) ω| + e m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, h⟩ m
      obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.1 (hX ω) s (e m) (hepos m)
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_dist_lt s
        (lt_min hδ (hepos m))
      have h1 : dist (d i) s ≤ dist (TopologicalSpace.denseSeq ℝ≥0 i) s := by
        rw [NNReal.dist_eq, NNReal.dist_eq, hd]
        have h2 : s = min s t := (min_eq_left hs).symm
        conv_lhs => rw [h2]
        push_cast
        exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      rw [dist_comm] at hi
      have h3 := h1.trans_lt hi
      have h4 := hb (d i) (h3.trans_le (min_le_left _ _))
      have h5 := h3.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at h4
      rw [NNReal.dist_eq] at h5
      refine ⟨i, ?_⟩
      have h6 : s ≤ d i + e' m := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, hee]
        linarith [(abs_lt.1 h5).1]
      refine (antitone_stopLevel hv hL hc h6).trans (h.trans ?_)
      have h7 := abs_sub_abs_le_abs_sub (X s ω) (X (d i) ω)
      rw [abs_sub_comm] at h7
      linarith
    · intro h
      choose i hi using h
      obtain ⟨s, hs, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).tendsto_subseq
        (x := fun m => d (i m)) fun m => ⟨zero_le, min_le_right _ _⟩
      refine ⟨s, hs.2, ?_⟩
      by_contra hn
      rw [not_le, ← waiting_iff hv hL hc] at hn
      have hn' : Waiting v c s |X s ω| := hn.mono le_rfl (abs_abs _).le
      have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have he0' : Tendsto e' atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simp only [hee, NNReal.coe_zero]
        exact he0
      have h1 : Tendsto (fun m => d (i (φ m)) + e' (φ m)) atTop (𝓝 (s + 0)) :=
        hlim.add (he0'.comp hφ.tendsto_atTop)
      have h2 : Tendsto (fun m => |X (d (i (φ m))) ω| + e (φ m)) atTop (𝓝 (|X s ω| + 0)) :=
        (((hX ω).abs.tendsto s).comp hlim).add (he0.comp hφ.tendsto_atTop)
      rw [add_zero] at h1 h2
      have h3 := (h1.prodMk_nhds h2).eventually ((isOpen_waiting v c).mem_nhds hn')
      obtain ⟨m, hm⟩ := h3.exists
      have h4 := (waiting_iff hv hL hc _ _).1 hm
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hepos _).le)] at h4
      exact absurd (hi (φ m)) (not_le.2 h4)
  rw [hS]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun i => ?_
  have h1 : Measurable[F t] (X (d i)) := (had _).mono (F.mono (min_le_right _ _)) le_rfl
  exact measurableSet_le measurable_const ((continuous_abs.measurable.comp h1).add_const _)

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal stopping in continuous time: the upper bound

A step in the proof of Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130). A process
`X` with continuous paths and independent Gaussian increments (`IsLearningProcess`) is observed at
the cost `c` per unit of time; the agent who stops at time `t` gets `|X t| / 2 - c t`. The proof
that the first time at which `|X|` reaches the boundary `stopLevel` is optimal compares with the
problem on the dyadic grids.

This file has the upper bound: a stopping time, rounded up to the grid (`roundUp`), does not do
better than the value on the grid (`gridProblem`), and the payoffs converge
(`IsLearningProcess.payoff_le`). `StoppingOptimal` has the converse.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The process `X` has continuous paths and is adapted to `F`; its increments are independent of
the past, normal, with variance `v t - v s`; and it is the conditional expectation of a square
integrable variable `ζ`. -/
def IsLearningProcess (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ≥0) (ζ : Ω → ℝ)
    (P : Measure Ω) : Prop :=
  (∀ t, Measurable[F t] (X t)) ∧ (∀ ω, Continuous fun t => X t ω) ∧
    (∀ s t, s ≤ t → HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (v t - v s)) P ∧
      Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P) ∧
    MemLp ζ 2 P ∧ ∀ t, X t =ᵐ[P] P[ζ | F t]

/-- The grid time `j / 2ⁿ`. -/
noncomputable def gridTime (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ n

/-- Grid times increase with the index. -/
theorem gridTime_mono (n : ℕ) : Monotone (gridTime n) := fun i j hij => by
  unfold gridTime
  gcongr

/-- The information at the grid times. -/
noncomputable def gridFiltration (F : Filtration ℝ≥0 mΩ) (n : ℕ) : Filtration ℕ mΩ where
  seq j := F (gridTime n j)
  mono' := fun _ _ hij => F.mono (gridTime_mono n hij)
  le' := fun _ => F.le _

variable {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → ℝ≥0} {ζ : Ω → ℝ}

/-- On a grid the process is a Gaussian walk. -/
theorem IsLearningProcess.isGaussWalk (h : IsLearningProcess F X v ζ P) (n : ℕ) :
    IsGaussWalk (gridFiltration F n) (fun j => X (gridTime n j)) (gridVar v n) P :=
  ⟨fun _ => h.1 _, integrable_condExp.congr (h.2.2.2.2 _).symm,
    fun j => h.2.2.1 _ _ (gridTime_mono n (Nat.le_succ j))⟩

/-- The process at a time with finitely many grid values has second moment at most that of `ζ`. -/
theorem IsLearningProcess.lintegral_sq_le [IsProbabilityMeasure P]
    (h : IsLearningProcess F X v ζ P) (n : ℕ) {ρ : Ω → ℕ}
    (hρ : ∀ j, MeasurableSet[F (gridTime n j)] {ω | ρ ω ≤ j}) :
    ∫⁻ ω, ‖X (gridTime n (ρ ω)) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P := by
  set A : ℕ → Set Ω := fun j => {ω | ρ ω = j} with hA
  have hAF : ∀ j, MeasurableSet[F (gridTime n j)] (A j) := fun j => by
    rcases j with _ | j
    · convert! hρ 0 using 1
      ext ω
      simp [hA]
    · have e : A (j + 1) = {ω | ρ ω ≤ j + 1} \ {ω | ρ ω ≤ j} := by
        ext ω
        simp only [hA, Set.mem_ofPred_eq, Set.mem_sdiff]
        omega
      rw [e]
      exact (hρ (j + 1)).diff (F.mono (gridTime_mono n (Nat.le_succ j)) _ (hρ j))
  have hAm : ∀ j, MeasurableSet (A j) := fun j => F.le _ _ (hAF j)
  have hdis : Pairwise (Function.onFun Disjoint A) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω (h1 : ρ ω = i) (h2 : ρ ω = j)
    exact hij (h1.symm.trans h2)
  have huniv : ⋃ j, A j = Set.univ := Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨ρ ω, rfl⟩
  have e : ∀ g : Ω → ℝ≥0∞, ∫⁻ ω, g ω ∂P = ∑' j, ∫⁻ ω in A j, g ω ∂P := fun g => by
    rw [← lintegral_iUnion hAm hdis, huniv, Measure.restrict_univ]
  rw [e, e]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc ∫⁻ ω in A j, ‖X (gridTime n (ρ ω)) ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω in A j, ‖(P[ζ | F (gridTime n j)]) ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (hAm j), ae_restrict_of_ae (h.2.2.2.2 (gridTime n j))]
          with ω h1 h2
        have h1' : ρ ω = j := h1
        rw [h1', h2]
    _ ≤ _ := lintegral_sq_condExp_le (F.le _) (h.2.2.2.1.integrable one_le_two) (hAF j)

/-- The process at a random time is a random variable. -/
theorem IsLearningProcess.measurable_comp (h : IsLearningProcess F X v ζ P) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) : Measurable fun ω => X (τ ω) ω :=
  (measurable_uncurry_of_continuous_of_measurable (u := X) h.2.1
    fun t => (h.1 t).mono (F.le t) le_rfl).comp (hτ.prodMk measurable_id)

/-- A random grid index is measurable. -/
theorem measurable_gridIndex {n : ℕ} {ρ : Ω → ℕ}
    (hρ : ∀ j, MeasurableSet[F (gridTime n j)] {ω | ρ ω ≤ j}) : Measurable ρ :=
  measurable_of_Iic fun j => F.le _ _ (hρ j)

/-- **Convergence of the rewards.** If grid times converge almost surely to `τ`, the mean of
`|X|` converges, and `X τ` is square integrable. -/
theorem IsLearningProcess.tendsto_reward [IsProbabilityMeasure P]
    (h : IsLearningProcess F X v ζ P) {ρ : ℕ → Ω → ℕ}
    (hρ : ∀ n j, MeasurableSet[F (gridTime n j)] {ω | ρ n ω ≤ j}) {τ : Ω → ℝ≥0}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => gridTime n (ρ n ω)) atTop (𝓝 (τ ω))) :
    Integrable (fun ω => |X (τ ω) ω| / 2) P ∧
      (∀ n, Integrable (fun ω => |X (gridTime n (ρ n ω)) ω| / 2) P) ∧
      Tendsto (fun n => ∫ ω, |X (gridTime n (ρ n ω)) ω| / 2 ∂P) atTop
        (𝓝 (∫ ω, |X (τ ω) ω| / 2 ∂P)) := by
  have hC := lintegral_sq_ne_top h.2.2.2.1
  have hm : ∀ n, Measurable fun ω => X (gridTime n (ρ n ω)) ω := fun n =>
    h.measurable_comp ((measurable_of_countable (gridTime n)).comp (measurable_gridIndex (hρ n)))
  have hb := fun n => h.lintegral_sq_le n (hρ n)
  have habs : ∀ x : ℝ, ‖|x|‖ₑ = ‖x‖ₑ := fun x => by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  obtain ⟨h1, h2⟩ := tendsto_integral_of_sq_le (f := fun n ω => |X (gridTime n (ρ n ω)) ω|)
    (g := fun ω => |X (τ ω) ω|) hC
    (fun n => (continuous_abs.measurable.comp (hm n)).aestronglyMeasurable)
    (fun n => by simp only [habs]; exact hb n) (by
      filter_upwards [hlim] with ω hω
      exact ((h.2.1 ω).abs.tendsto _).comp hω)
  refine ⟨(h1.integrable one_le_two).div_const 2, fun n => ?_, ?_⟩
  · have h3 : MemLp (fun ω => X (gridTime n (ρ n ω)) ω) 2 P :=
      memLp_two_of_lintegral (hm n).aestronglyMeasurable (ne_top_of_le_ne_top hC (hb n))
    exact ((h3.integrable one_le_two).abs).div_const 2
  · simp only [integral_div]
    exact h2.div_const 2

/-- The value of the problem on the grid with mesh `2⁻ⁿ` and horizon `2ⁿ`. -/
noncomputable def gridProblem (v : ℝ≥0 → ℝ≥0) (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    ℝ := ∫ ω, gridValue (gridVar v n) (c / 2 ^ n) (4 ^ n) 0 (X (gridTime n 0) ω) ∂P

/-- A stopping time, rounded up to the grid and cut off at the horizon. -/
noncomputable def roundUp (E : Set Ω) (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℕ :=
  open Classical in if ω ∈ E then min ⌈τ ω * 2 ^ n⌉₊ (4 ^ n) else 4 ^ n

/-- The rounded time is known on the grid. -/
theorem measurableSet_roundUp {E : Set Ω} {τ : Ω → ℝ≥0}
    (hτ : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) (n j : ℕ) :
    MeasurableSet[F (gridTime n j)] {ω | roundUp E τ n ω ≤ j} := by
  by_cases hj : 4 ^ n ≤ j
  · have e : {ω | roundUp E τ n ω ≤ j} = Set.univ := Set.eq_univ_of_forall fun ω => by
      simp only [roundUp, Set.mem_ofPred_eq]
      split_ifs
      · exact (min_le_right _ _).trans hj
      · exact hj
    rw [e]
    exact MeasurableSet.univ
  · have e : {ω | roundUp E τ n ω ≤ j} = E ∩ {ω | τ ω ≤ gridTime n j} := by
      ext ω
      simp only [roundUp, Set.mem_ofPred_eq, Set.mem_inter_iff, gridTime]
      rw [le_div_iff₀ (by positivity)]
      split_ifs with hω
      · rw [min_le_iff, Nat.ceil_le]
        simp [hω, hj]
      · simp [hω, hj]
    rw [e]
    exact hτ _

/-- **The upper bound**: a stopping time with finite mean, rounded up to the grid, does not do
better than the grid value, and its payoff converges to the payoff of the stopping time. -/
theorem IsLearningProcess.payoff_le [IsProbabilityMeasure P] (h : IsLearningProcess F X v ζ P)
    (c : ℝ) {E : Set Ω} {τ : Ω → ℝ≥0} (hτ : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t}))
    (hE : ∀ᵐ ω ∂P, ω ∈ E) (hi : Integrable (fun ω => (τ ω : ℝ)) P) :
    Integrable (fun ω => |X (τ ω) ω| / 2) P ∧ ∃ J : ℕ → ℝ, (∀ n, J n ≤ gridProblem v c X P n) ∧
      Tendsto J atTop (𝓝 (∫ ω, |X (τ ω) ω| / 2 ∂P - c * ∫ ω, (τ ω : ℝ) ∂P)) := by
  set ρ := roundUp E τ with hρ
  have hρm := measurableSet_roundUp (F := F) hτ
  have hρN : ∀ n ω, ρ n ω ≤ 4 ^ n := fun n ω => by
    simp only [hρ, roundUp]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hle : ∀ n, ∀ ω ∈ E, (gridTime n (ρ n ω) : ℝ) ≤ τ ω + 1 := fun n ω hω => by
    have h1 : gridTime n (ρ n ω) ≤ dyadicUp n (τ ω) := by
      simp only [hρ, roundUp, hω, ↓reduceIte, gridTime, dyadicUp]
      gcongr
      exact min_le_left _ _
    have h2 := h1.trans (dyadicUp_le n (τ ω))
    have h3 : (1 / 2 : ℝ≥0) ^ n ≤ 1 := pow_le_one₀ zero_le (by
      rw [← NNReal.coe_le_coe]; norm_num)
    exact_mod_cast h2.trans (add_le_add_right h3 _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => gridTime n (ρ n ω)) atTop (𝓝 (τ ω)) := by
    filter_upwards [hE] with ω hω
    refine (tendsto_dyadicUp (τ ω)).congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (τ ω)
    filter_upwards [eventually_ge_atTop M] with n hn
    simp only [hρ, roundUp, hω, ↓reduceIte, gridTime, dyadicUp]
    rw [min_eq_left]
    refine Nat.ceil_le.2 ?_
    have h1 : τ ω ≤ 2 ^ n := hM.trans (by
      calc (M : ℝ≥0) ≤ n := by exact_mod_cast hn
        _ ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
    push_cast
    calc τ ω * 2 ^ n ≤ 2 ^ n * 2 ^ n := by gcongr
      _ = 4 ^ n := by rw [← mul_pow]; norm_num
  have hgm : ∀ n, Measurable fun ω => (gridTime n (ρ n ω) : ℝ) := fun n =>
    ((measurable_of_countable (gridTime n)).comp (measurable_gridIndex (hρm n))).coe_nnreal_real
  have hti : ∀ n, Integrable (fun ω => (gridTime n (ρ n ω) : ℝ)) P := fun n => by
    refine (hi.add (integrable_const 1)).mono' (hgm n).aestronglyMeasurable ?_
    filter_upwards [hE] with ω hω
    rw [NNReal.norm_eq]
    exact hle n ω hω
  obtain ⟨r1, r2, r3⟩ := h.tendsto_reward hρm hlim
  refine ⟨r1, fun n => ∫ ω, |X (gridTime n (ρ n ω)) ω| / 2 ∂P
    - c * ∫ ω, (gridTime n (ρ n ω) : ℝ) ∂P, fun n => ?_, r3.sub (Tendsto.const_mul c ?_)⟩
  · obtain ⟨h1, h2⟩ := integral_stopped_le (h.isGaussWalk n) (c / 2 ^ n) (N := 4 ^ n)
      (ν := ρ n) (hρm n) (hρN n)
    refine le_trans ?_ h2
    beta_reduce
    rw [← integral_const_mul, ← integral_sub (r2 n) ((hti n).const_mul c)]
    refine integral_mono ((r2 n).sub ((hti n).const_mul c)) h1 fun ω => ?_
    have h3 := abs_le_gridValue (gridVar v n) (c / 2 ^ n) (4 ^ n - ρ n ω) (ρ n ω)
      (X (gridTime n (ρ n ω)) ω)
    have h4 : c * (gridTime n (ρ n ω) : ℝ) = c / 2 ^ n * (ρ n ω : ℝ) := by
      simp only [gridTime]; push_cast; ring
    simp only [netValue, h4]
    linarith
  · refine tendsto_integral_of_dominated_convergence (fun ω => (τ ω : ℝ) + 1)
      (fun n => (hgm n).aestronglyMeasurable) (hi.add (integrable_const 1)) (fun n => ?_) ?_
    · filter_upwards [hE] with ω hω
      rw [NNReal.norm_eq]
      exact hle n ω hω
    · filter_upwards [hlim] with ω hω
      exact (NNReal.continuous_coe.tendsto _).comp hω

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal stopping in continuous time: the first hitting time is optimal

The main step of Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130), for a process
`X` with independent Gaussian increments (`IsLearningProcess`) and the payoff `|X t| / 2 - c t`. The
first time at which `|X|` reaches the decreasing boundary `stopLevel` is finite almost surely, has
a finite mean, and is optimal among all stopping times with finite mean (`stopLevel_optimal`).

On each grid, follow the grid rule (`gridStop`), but stop at the first grid time after the boundary
has been reached (`gridRule`). The loss is small, because after that time waiting is worth little
(`excess_le_overshoot`). These rules converge to the first hitting time, because before the
boundary is reached waiting is strictly better on all fine grids (`eventually_lt_gridStop`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → ℝ≥0} {ζ : Ω → ℝ} {L : ℝ≥0} {c : ℝ}

/-- At the horizon stopping is optimal, so there is a grid index where it is. -/
theorem exists_gridStop (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ∃ j, j ≤ 4 ^ n ∧
    levelValue v c n (4 ^ n - j) j (m (gridTime n j)) ≤ |m (gridTime n j)| / 2 :=
  ⟨4 ^ n, le_rfl, by simp [levelValue, gridValue]⟩

open Classical in
/-- The rule that is optimal on the grid: stop at the first index where stopping is optimal. -/
noncomputable def gridStop (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ℕ :=
  Nat.find (exists_gridStop v c m n)

open Classical in
/-- The grid rule, stopped at the first grid time after the boundary has been reached. -/
noncomputable def gridRule (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ℕ :=
  if Hits (stopLevel v c) m then
    min (gridStop v c m n) (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1) else gridStop v c m n

/-- The grid rule stops by the horizon, at a point where stopping is optimal. -/
theorem gridStop_spec (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : gridStop v c m n ≤ 4 ^ n ∧
    levelValue v c n (4 ^ n - gridStop v c m n) (gridStop v c m n)
      (m (gridTime n (gridStop v c m n))) ≤ |m (gridTime n (gridStop v c m n))| / 2 := by
  classical
  exact Nat.find_spec (exists_gridStop v c m n)

/-- The modified rule stops no later than the grid rule. -/
theorem gridRule_le (v : ℝ≥0 → ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) :
    gridRule v c m n ≤ gridStop v c m n := by
  unfold gridRule
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Before the grid rule stops, waiting is strictly better. -/
theorem lt_of_lt_gridStop {m : ℝ≥0 → ℝ} {n j : ℕ} (hj : j < gridStop v c m n) :
    |m (gridTime n j)| / 2 < levelValue v c n (4 ^ n - j) j (m (gridTime n j)) := by
  classical
  have h1 := Nat.find_min (exists_gridStop v c m n) hj
  rw [not_and, not_le] at h1
  exact h1 (hj.le.trans (gridStop_spec v c m n).1)

/-- **Before the boundary is reached the grid rules do not stop**, on fine grids. -/
theorem eventually_lt_gridStop (hv : IsLearningCurve v L) {m : ℝ≥0 → ℝ} (hm : Continuous m)
    {T : ℝ≥0} (hT : ∀ s ≤ T, Waiting v c s (m s)) :
    ∀ᶠ n in atTop, T < gridTime n (gridStop v c m n) := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨φ, hφ, hφT⟩ := extraction_of_frequently_atTop hn
  simp only [not_lt] at hφT
  obtain ⟨s, hs, ψ, hψ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).tendsto_subseq
    (x := fun i => gridTime (φ i) (gridStop v c m (φ i))) fun i => ⟨zero_le, hφT i⟩
  obtain ⟨n₀, N₀, j₀, h1, h2⟩ := hT s hs.2
  have hcV : Continuous (levelValue v c n₀ N₀ j₀) := (niceFn_gridValue _ _ _ _).continuous
  have e1 := hlim.eventually (gt_mem_nhds h1)
  have e2 : ∀ᶠ i in atTop, |m (gridTime (φ (ψ i)) (gridStop v c m (φ (ψ i))))| / 2
      < levelValue v c n₀ N₀ j₀ (m (gridTime (φ (ψ i)) (gridStop v c m (φ (ψ i))))) := by
    have h3 : IsOpen {r : ℝ≥0 | |m r| / 2 < levelValue v c n₀ N₀ j₀ (m r)} :=
      isOpen_lt (by fun_prop) (hcV.comp hm)
    exact hlim.eventually (h3.mem_nhds h2)
  have hmono := hφ.comp hψ
  obtain ⟨M, hM⟩ := exists_nat_ge (T + N₀)
  obtain ⟨i, h3, h4, h5⟩ := (e1.and (e2.and (hmono.tendsto_atTop.eventually_ge_atTop
    (max n₀ M)))).exists
  have h6 := hφT (ψ i)
  simp only [Function.comp_apply] at h3 h4 h5 h6
  set n := φ (ψ i) with hn'
  set j := gridStop v c m n with hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((le_max_left _ _).trans h5)
  have hMn : M ≤ n := (le_max_right _ _).trans h5
  have hspec := gridStop_spec v c m n
  rw [← hj] at hspec
  have h7 : j ≤ 2 ^ k * j₀ := by
    have h8 : (j : ℝ≥0) < ((2 ^ k * j₀ : ℕ) : ℝ≥0) := by
      have h9 : (j : ℝ≥0) / 2 ^ n < (j₀ : ℝ≥0) / 2 ^ n₀ := h3
      rw [div_lt_iff₀ (by positivity)] at h9
      refine h9.trans_eq ?_
      rw [hk, pow_add]
      push_cast
      field_simp
    exact (Nat.cast_lt.1 h8).le
  have h8 : 2 ^ k * N₀ ≤ 4 ^ n - j := by
    refine Nat.le_sub_of_add_le ?_
    have h9 : (j : ℝ≥0) ≤ T * 2 ^ n := by
      have : (j : ℝ≥0) / 2 ^ n ≤ T := h6
      rwa [div_le_iff₀ (by positivity)] at this
    have h10 : ((2 ^ k * N₀ + j : ℕ) : ℝ≥0) ≤ ((4 ^ n : ℕ) : ℝ≥0) := by
      push_cast
      have h11 : (2 : ℝ≥0) ^ k ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
      have h12 : (M : ℝ≥0) ≤ 2 ^ n := by
        exact_mod_cast hMn.trans (Nat.lt_two_pow_self (n := n)).le
      calc (2 : ℝ≥0) ^ k * N₀ + j ≤ 2 ^ n * N₀ + T * 2 ^ n := by gcongr
        _ = (T + N₀) * 2 ^ n := by ring
        _ ≤ 2 ^ n * 2 ^ n := by gcongr; exact hM.trans h12
        _ = 4 ^ n := by rw [← mul_pow]; norm_num
    exact Nat.cast_le.1 h10
  have h9 := levelValue_refine hv c n₀ N₀ j₀ k (m (gridTime n j))
  rw [← hk] at h9
  have h10 := gridValue_mono (gridVar v n) (c / 2 ^ n) (2 ^ k * j₀) (m (gridTime n j)) h8
  have h11 := gridValue_antitone (antitone_gridVar hv n) (c / 2 ^ n) (4 ^ n - j)
    (m (gridTime n j)) h7
  have h12 := hspec.2
  unfold levelValue at h9 h12 h4
  beta_reduce at h10 h11
  linarith

/-- **After the boundary has been reached, waiting is worth little**: the gain at a later grid time
is at most the change of the process since the hitting time. -/
theorem excess_le_overshoot (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ}
    (hm : Continuous m) (hh : Hits (stopLevel v c) m) {n N j : ℕ}
    (hj : hitTime (stopLevel v c) m < gridTime n j) :
    levelValue v c n N j (m (gridTime n j)) - |m (gridTime n j)| / 2
      ≤ |m (gridTime n j) - m (hitTime (stopLevel v c) m)| := by
  set U := hitTime (stopLevel v c) m with hU
  have h1 : stopLevel v c U ≤ |m U| :=
    boundary_le_hitTime (isClosed_stopLevel_hit hv hL hc hm) hh
  have h2 : ¬ Waiting v c U (m U) := by rw [waiting_iff hv hL hc, not_lt]; exact h1
  have h3 : levelValue v c n N j (m U) ≤ |m U| / 2 := by
    by_contra hn
    exact h2 ⟨n, N, j, hj, not_le.1 hn⟩
  have h4 := (abs_le.1 ((niceFn_gridValue (gridVar v n) (c / 2 ^ n) N j).1
    (m (gridTime n j)) (m U))).2
  have h5 := abs_sub_abs_le_abs_sub (m U) (m (gridTime n j))
  rw [abs_sub_comm] at h5
  unfold levelValue at h3 ⊢
  linarith

/-- The loss from the modified rule: at most `L / (16 c)`, and at most the change of the process
between the hitting time and the next grid time. -/
noncomputable def ruleLoss (v : ℝ≥0 → ℝ≥0) (L : ℝ≥0) (c : ℝ) (m : ℝ≥0 → ℝ) (n : ℕ) : ℝ :=
  open Classical in if Hits (stopLevel v c) m then min (L / (4 * c) / 4)
    |m (gridTime n (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)) - m (hitTime (stopLevel v c) m)|
  else 0

/-- The next grid time is after the hitting time. -/
theorem lt_next_gridTime (U : ℝ≥0) (n : ℕ) : U < gridTime n (⌊U * 2 ^ n⌋₊ + 1) := by
  unfold gridTime
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  exact Nat.lt_floor_add_one _

/-- The next grid times converge to the hitting time. -/
theorem tendsto_next_gridTime (U : ℝ≥0) :
    Tendsto (fun n => gridTime n (⌊U * 2 ^ n⌋₊ + 1)) atTop (𝓝 U) := by
  have h : Tendsto (fun n : ℕ => U + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (U + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; norm_num))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (lt_next_gridTime U n).le) fun n => ?_
  simp only [gridTime]
  push_cast
  rw [add_div, one_div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

/-- The net value under the modified rule is the payoff plus at most `ruleLoss`. -/
theorem netValue_gridRule_le (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ}
    (hm : Continuous m) (n : ℕ) :
    levelValue v c n (4 ^ n - gridRule v c m n) (gridRule v c m n)
        (m (gridTime n (gridRule v c m n)))
      ≤ |m (gridTime n (gridRule v c m n))| / 2 + ruleLoss v L c m n := by
  have hK := levelValue_excess_le hv hL hc
  have hL' : (0 : ℝ) < L := hL
  have hspec := (gridStop_spec v c m n).2
  unfold gridRule ruleLoss
  split_ifs with hh
  · rcases le_total (gridStop v c m n) (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1) with h | h
    · rw [min_eq_left h]
      have : 0 ≤ min ((L : ℝ) / (4 * c) / 4)
        |m (gridTime n (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1))
          - m (hitTime (stopLevel v c) m)| := le_min (by positivity) (abs_nonneg _)
      linarith
    · rw [min_eq_right h]
      have h1 := excess_le_overshoot hv hL hc hm hh (N := 4 ^ n
        - (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)) (lt_next_gridTime _ n)
      have h2 := le_min (hK n (4 ^ n - (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1))
        (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)
        (m (gridTime n (⌊hitTime (stopLevel v c) m * 2 ^ n⌋₊ + 1)))) h1
      linarith
  · linarith

/-- The loss tends to zero along each path. -/
theorem tendsto_ruleLoss (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ} (hm : Continuous m) :
    Tendsto (ruleLoss v L c m) atTop (𝓝 0) := by
  have hL' : (0 : ℝ) < L := hL
  unfold ruleLoss
  split_ifs with hh
  · set U := hitTime (stopLevel v c) m
    have h1 : Tendsto (fun n => |m (gridTime n (⌊U * 2 ^ n⌋₊ + 1)) - m U|) atTop (𝓝 |m U - m U|) :=
      (((hm.tendsto U).comp (tendsto_next_gridTime U)).sub_const _).abs
    rw [sub_self, abs_zero] at h1
    have h2 := (tendsto_const_nhds (x := (L : ℝ) / (4 * c) / 4)).min h1
    rwa [min_eq_right (by positivity)] at h2
  · exact tendsto_const_nhds

/-- **The rules converge**: to the hitting time, if the boundary is reached; otherwise they
exceed every bound. -/
theorem tendsto_gridRule (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) {m : ℝ≥0 → ℝ}
    (hm : Continuous m) :
    (Hits (stopLevel v c) m → Tendsto (fun n => gridTime n (gridRule v c m n)) atTop
      (𝓝 (hitTime (stopLevel v c) m))) ∧
    (¬ Hits (stopLevel v c) m → ∀ T : ℝ≥0, ∀ᶠ n in atTop, T < gridTime n (gridRule v c m n)) := by
  have hwait : ∀ s, ¬ stopLevel v c s ≤ |m s| → Waiting v c s (m s) := fun s hs =>
    (waiting_iff hv hL hc _ _).2 (not_le.1 hs)
  constructor
  · intro hh
    set U := hitTime (stopLevel v c) m with hU
    have e : ∀ n, gridTime n (gridRule v c m n)
        = min (gridTime n (gridStop v c m n)) (gridTime n (⌊U * 2 ^ n⌋₊ + 1)) := fun n => by
      simp only [gridRule, hh, ↓reduceIte]
      exact (gridTime_mono n).map_min
    simp only [e]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have h1 := eventually_lt_gridStop hv hm (T := a) fun s hs => hwait s fun h =>
        absurd (hitTime_le h) (not_le.2 (hs.trans_lt ha))
      filter_upwards [h1] with n hn
      exact lt_min hn (ha.trans (lt_next_gridTime U n))
    · filter_upwards [(tendsto_next_gridTime U).eventually (gt_mem_nhds hb)] with n hn
      exact (min_le_right _ _).trans_lt hn
  · intro hh T
    have h1 := eventually_lt_gridStop hv hm (T := T) fun s _ => hwait s fun h => hh ⟨s, h⟩
    simp only [gridRule, hh, ↓reduceIte]
    exact h1

/-- The first hitting time of the boundary is a stopping time. -/
theorem IsLearningProcess.measurableSet_stop (h : IsLearningProcess F X v ζ P)
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (t : ℝ≥0) :
    MeasurableSet[F t] ({ω | Hits (stopLevel v c) (X · ω)}
      ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ t}) := by
  have e : {ω | Hits (stopLevel v c) (X · ω)} ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ t}
      = {ω | ∃ s ≤ t, stopLevel v c s ≤ |X s ω|} := by
    ext ω
    exact hits_and_hitTime_le_iff (isClosed_stopLevel_hit hv hL hc (h.2.1 ω)) t
  rw [e]
  exact measurableSet_exists_stopLevel_hit hv hL hc h.1 h.2.1 t

/-- The modified grid rule is a stopping time of the grid. -/
theorem IsLearningProcess.measurableSet_gridRule (h : IsLearningProcess F X v ζ P)
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) (n j : ℕ) :
    MeasurableSet[F (gridTime n j)] {ω | gridRule v c (X · ω) n ≤ j} := by
  classical
  have h1 : MeasurableSet[F (gridTime n j)] {ω | gridStop v c (X · ω) n ≤ j} := by
    have e : {ω | gridStop v c (X · ω) n ≤ j} = ⋃ i ∈ Set.Iic j, {ω | i ≤ 4 ^ n ∧
        levelValue v c n (4 ^ n - i) i (X (gridTime n i) ω) ≤ |X (gridTime n i) ω| / 2} := by
      ext ω
      simp only [gridStop, Nat.find_le_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic,
        exists_prop]
    rw [e]
    refine MeasurableSet.biUnion (Set.to_countable _) fun i hi => ?_
    have h2 : Measurable[F (gridTime n j)] (X (gridTime n i)) :=
      (h.1 _).mono (F.mono (gridTime_mono n hi)) le_rfl
    have h3 : Measurable (levelValue v c n (4 ^ n - i) i) :=
      (niceFn_gridValue _ _ _ _).continuous.measurable
    exact (MeasurableSet.const _).inter (measurableSet_le (h3.comp h2)
      ((continuous_abs.measurable.comp h2).div_const 2))
  have h2 : MeasurableSet[F (gridTime n j)] ({ω | Hits (stopLevel v c) (X · ω)}
      ∩ {ω | hitTime (stopLevel v c) (X · ω) < gridTime n j}) := by
    have e : {ω | Hits (stopLevel v c) (X · ω)}
        ∩ {ω | hitTime (stopLevel v c) (X · ω) < gridTime n j}
        = ⋃ r ∈ {r | r ∈ Set.range (TopologicalSpace.denseSeq ℝ≥0) ∧ r < gridTime n j},
          ({ω | Hits (stopLevel v c) (X · ω)} ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ r}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨r, hr, h5, h6⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h4
        exact ⟨r, ⟨hr, h6⟩, h3, h5.le⟩
      · rintro ⟨r, ⟨-, h5⟩, h3, h6⟩
        exact ⟨h3, h6.trans_lt h5⟩
    rw [e]
    refine MeasurableSet.biUnion ((Set.countable_range _).mono fun r hr => hr.1) fun r hr => ?_
    exact F.mono hr.2.le _ (h.measurableSet_stop hv hL hc r)
  have e : {ω | gridRule v c (X · ω) n ≤ j} = {ω | gridStop v c (X · ω) n ≤ j} ∪
      ({ω | Hits (stopLevel v c) (X · ω)}
        ∩ {ω | hitTime (stopLevel v c) (X · ω) < gridTime n j}) := by
    ext ω
    simp only [gridRule, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, gridTime]
    rw [lt_div_iff₀ (by positivity)]
    split_ifs with hh
    · rw [min_le_iff, Nat.succ_le_iff, Nat.floor_lt zero_le]
      simp [hh]
    · simp [hh]
  rw [e]
  exact h1.union h2

/-- **The first hitting time of the boundary is optimal.** It is finite almost surely, has a finite
mean, and its payoff `E |X τ| / 2 - c E τ` is the largest among all stopping times `τ` with finite
mean. A stopping time is given by a function `τ` and the event `E` where it is finite, with
`E ∩ {τ ≤ t}` known at time `t`. -/
theorem stopLevel_optimal [IsProbabilityMeasure P] (h : IsLearningProcess F X v ζ P)
    (hv : IsLearningCurve v L) (hL : 0 < L) (hc : 0 < c) :
    (∀ᵐ ω ∂P, Hits (stopLevel v c) (X · ω)) ∧
    Integrable (fun ω => (hitTime (stopLevel v c) (X · ω) : ℝ)) P ∧
    ∀ (E : Set Ω) (τ : Ω → ℝ≥0), (∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) →
      (∀ᵐ ω ∂P, ω ∈ E) → Integrable (fun ω => (τ ω : ℝ)) P →
      ∫ ω, |X (τ ω) ω| / 2 ∂P - c * ∫ ω, (τ ω : ℝ) ∂P
        ≤ ∫ ω, |X (hitTime (stopLevel v c) (X · ω)) ω| / 2 ∂P
          - c * ∫ ω, (hitTime (stopLevel v c) (X · ω) : ℝ) ∂P := by
  have hL' : (0 : ℝ) < L := hL
  set U : Ω → ℝ≥0 := fun ω => hitTime (stopLevel v c) (X · ω) with hU
  set ρ : ℕ → Ω → ℕ := fun n ω => gridRule v c (X · ω) n with hρ
  have hρm : ∀ n j, MeasurableSet[F (gridTime n j)] {ω | ρ n ω ≤ j} :=
    h.measurableSet_gridRule hv hL hc
  have hρN : ∀ n ω, ρ n ω ≤ 4 ^ n := fun n ω =>
    (gridRule_le v c _ n).trans (gridStop_spec v c _ n).1
  set T : ℕ → Ω → ℝ≥0 := fun n ω => gridTime n (ρ n ω) with hT
  have hTm : ∀ n, Measurable (T n) := fun n =>
    (measurable_of_countable (gridTime n)).comp (measurable_gridIndex (hρm n))
  have hTi : ∀ n, Integrable (fun ω => (T n ω : ℝ)) P := fun n => by
    refine Integrable.of_bound (hTm n).coe_nnreal_real.aestronglyMeasurable
      (gridTime n (4 ^ n) : ℝ) (Eventually.of_forall fun ω => ?_)
    rw [NNReal.norm_eq]
    exact NNReal.coe_le_coe.2 (gridTime_mono n (hρN n ω))
  have hC := lintegral_sq_ne_top h.2.2.2.1
  have hXm : ∀ n, Measurable fun ω => X (T n ω) ω := fun n => h.measurable_comp (hTm n)
  have hX2 : ∀ n, MemLp (fun ω => X (T n ω) ω) 2 P := fun n =>
    memLp_two_of_lintegral (hXm n).aestronglyMeasurable
      (ne_top_of_le_ne_top hC (h.lintegral_sq_le n (hρm n)))
  have hXi : ∀ n, Integrable (fun ω => |X (T n ω) ω| / 2) P := fun n =>
    ((hX2 n).integrable one_le_two).abs.div_const 2
  -- the losses
  set ℓ : ℕ → Ω → ℝ := fun n ω => ruleLoss v L c (X · ω) n with hℓ
  have hℓ0 : ∀ n ω, 0 ≤ ℓ n ω ∧ ℓ n ω ≤ L / (4 * c) / 4 := fun n ω => by
    simp only [hℓ, ruleLoss]
    split_ifs
    · exact ⟨le_min (by positivity) (abs_nonneg _), min_le_left _ _⟩
    · exact ⟨le_rfl, by positivity⟩
  have hEv : MeasurableSet {ω | Hits (stopLevel v c) (X · ω)} :=
    measurableSet_of_forall_inter_le (h.measurableSet_stop hv hL hc)
  have hUm : Measurable U := by
    refine measurable_of_Iic fun r => ?_
    have e : U ⁻¹' Set.Iic r = ({ω | Hits (stopLevel v c) (X · ω)}
        ∩ {ω | hitTime (stopLevel v c) (X · ω) ≤ r})
        ∪ ({ω | Hits (stopLevel v c) (X · ω)}ᶜ ∩ {_ω | (0 : ℝ≥0) ≤ r}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      by_cases hω : Hits (stopLevel v c) (X · ω)
      · simp [hω, hU]
      · have h0 : U ω = 0 := by
          have h1 : {t | stopLevel v c t ≤ |X t ω|} = ∅ :=
            Set.eq_empty_of_forall_notMem fun t ht => hω ⟨t, ht⟩
          rw [hU]
          simp only [hitTime]
          rw [h1, NNReal.sInf_empty]
        simp [hω, h0]
    rw [e]
    exact (F.le r _ (h.measurableSet_stop hv hL hc r)).union
      (hEv.compl.inter (MeasurableSet.const _))
  have hℓm : ∀ n, Measurable (ℓ n) := fun n => by
    classical
    have h1 : Measurable fun ω => gridTime n (⌊U ω * 2 ^ n⌋₊ + 1) :=
      (measurable_of_countable fun i : ℕ => gridTime n (i + 1)).comp
        (Nat.measurable_floor.comp (hUm.mul_const _))
    have h2 := (h.measurable_comp h1).sub (h.measurable_comp hUm)
    have e : ℓ n = fun ω => if ω ∈ {ω | Hits (stopLevel v c) (X · ω)} then
        min ((L : ℝ) / (4 * c) / 4) |X (gridTime n (⌊U ω * 2 ^ n⌋₊ + 1)) ω - X (U ω) ω| else 0 := by
      funext ω
      simp only [hℓ, ruleLoss, Set.mem_ofPred_eq]
      congr 1
    rw [e]
    exact Measurable.ite hEv (measurable_const.min (continuous_abs.measurable.comp h2))
      measurable_const
  have hℓi : ∀ n, Integrable (ℓ n) P := fun n =>
    Integrable.of_bound (hℓm n).aestronglyMeasurable (L / (4 * c) / 4)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hℓ0 n ω).1]
        exact (hℓ0 n ω).2)
  have hℓlim : Tendsto (fun n => ∫ ω, ℓ n ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P) (F := ℓ) (f := fun _ => 0)
      (fun _ => (L : ℝ) / (4 * c) / 4) (fun n => (hℓm n).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hℓ0 n ω).1]
        exact (hℓ0 n ω).2)
      (Eventually.of_forall fun ω => tendsto_ruleLoss hL hc (h.2.1 ω))
    simpa using h1
  -- the grid value is attained by the modified rule up to the loss
  have key : ∀ n, gridProblem v c X P n + c * ∫ ω, (T n ω : ℝ) ∂P
      ≤ ∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P := fun n => by
    have h1 := integral_stopped_eq (h.isGaussWalk n) (c / 2 ^ n) (N := 4 ^ n) (ν := ρ n)
      (hρm n) (hρN n) fun ω j hj => lt_of_lt_gridStop (hj.trans_le (gridRule_le v c _ n))
    have h2 := (integral_stopped_le (h.isGaussWalk n) (c / 2 ^ n) (N := 4 ^ n) (ν := ρ n)
      (hρm n) (hρN n)).1
    have h3 : gridProblem v c X P n = ∫ ω, netValue (gridVar v n) (c / 2 ^ n) (4 ^ n)
        (fun j => X (gridTime n j)) (ρ n ω) ω ∂P := h1.symm
    have h4 : ∫ ω, netValue (gridVar v n) (c / 2 ^ n) (4 ^ n)
          (fun j => X (gridTime n j)) (ρ n ω) ω ∂P
        ≤ ∫ ω, (|X (T n ω) ω| / 2 + ℓ n ω - c * (T n ω : ℝ)) ∂P := by
      refine integral_mono h2 (((hXi n).add (hℓi n)).sub ((hTi n).const_mul c)) fun ω => ?_
      have h5 := netValue_gridRule_le hv hL hc (h.2.1 ω) n
      have h6 : c * (T n ω : ℝ) = c / 2 ^ n * (ρ n ω : ℝ) := by
        simp only [hT, gridTime]; push_cast; ring
      have h7 : levelValue v c n (4 ^ n - ρ n ω) (ρ n ω) (X (T n ω) ω)
          ≤ |X (T n ω) ω| / 2 + ℓ n ω := h5
      simp only [netValue, h6]
      unfold levelValue at h7
      linarith
    have h5 : ∫ ω, (|X (T n ω) ω| / 2 + ℓ n ω - c * (T n ω : ℝ)) ∂P
        = ∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P - c * ∫ ω, (T n ω : ℝ) ∂P := by
      have h6 : Integrable (fun ω => |X (T n ω) ω| / 2 + ℓ n ω) P := (hXi n).add (hℓi n)
      rw [integral_sub h6 ((hTi n).const_mul c), integral_add (hXi n) (hℓi n),
        integral_const_mul]
    linarith
  have hlint : ∀ n, ∫⁻ ω, (T n ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (T n ω : ℝ) ∂P) := fun n => by
    rw [ofReal_integral_eq_lintegral_ofReal (hTi n)
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
  -- a bound on the mean times
  set B : ℝ := (1 + (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P).toReal + L / (4 * c) / 4) / c with hB
  have hbound : ∀ n, ∫ ω, (T n ω : ℝ) ∂P ≤ B := fun n => by
    have h1 : 0 ≤ gridProblem v c X P n := integral_nonneg fun ω =>
      (by positivity : (0 : ℝ) ≤ _).trans (abs_le_gridValue _ _ _ _ _)
    have h2 : ∫ ω, ℓ n ω ∂P ≤ L / (4 * c) / 4 := by
      have := integral_mono (hℓi n) (integrable_const (μ := P) ((L : ℝ) / (4 * c) / 4))
        fun ω => (hℓ0 n ω).2
      simpa using this
    have h3 : ∫ ω, |X (T n ω) ω| / 2 ∂P ≤ 1 + (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P).toReal := by
      have h4 := (hX2 n).integrable_sq
      have h5 : ∫ ω, X (T n ω) ω ^ 2 ∂P ≤ (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
          h4.aestronglyMeasurable]
        refine ENNReal.toReal_mono hC (le_trans (le_of_eq ?_) (h.lintegral_sq_le n (hρm n)))
        refine lintegral_congr fun ω => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      have h6 : ∫ ω, |X (T n ω) ω| / 2 ∂P ≤ ∫ ω, (1 + X (T n ω) ω ^ 2) ∂P := by
        refine integral_mono (hXi n) ((integrable_const 1).add h4) fun ω => ?_
        have h7 := sq_abs (X (T n ω) ω)
        beta_reduce
        nlinarith [sq_nonneg (|X (T n ω) ω| - 1), abs_nonneg (X (T n ω) ω)]
      rw [integral_add (integrable_const 1) h4] at h6
      simp only [integral_const, probReal_univ, one_smul] at h6
      linarith
    rw [hB, le_div_iff₀ hc]
    linarith [key n]
  have hfatou : ∫⁻ ω, liminf (fun n => (T n ω : ℝ≥0∞)) atTop ∂P
      ≤ liminf (fun n => ENNReal.ofReal (∫ ω, (T n ω : ℝ) ∂P)) atTop := by
    simp only [← hlint]
    exact lintegral_liminf_le fun n => (hTm n).coe_nnreal_ennreal
  have hfin : ∫⁻ ω, liminf (fun n => (T n ω : ℝ≥0∞)) atTop ∂P ≤ ENNReal.ofReal B := by
    refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (ENNReal.ofReal_le_ofReal (hbound n))
  have hae : ∀ᵐ ω ∂P, Hits (stopLevel v c) (X · ω) := by
    have h1 := ae_lt_top (Measurable.liminf fun n => (hTm n).coe_nnreal_ennreal)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)
    filter_upwards [h1] with ω hω
    by_contra hn
    refine hω.ne (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_gridRule hv hL hc (h.2.1 ω)).2 hn r] with n h2
    exact ENNReal.coe_le_coe.2 h2.le
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => gridTime n (ρ n ω)) atTop (𝓝 (U ω)) := by
    filter_upwards [hae] with ω hω
    exact (tendsto_gridRule hv hL hc (h.2.1 ω)).1 hω
  have hliminf : ∫⁻ ω, (U ω : ℝ≥0∞) ∂P
      ≤ liminf (fun n => ENNReal.ofReal (∫ ω, (T n ω : ℝ) ∂P)) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hfatou
    filter_upwards [hlim] with ω hω
    exact ((ENNReal.continuous_coe.tendsto _).comp hω).liminf_eq.symm
  have hUi : Integrable (fun ω => (U ω : ℝ)) P := by
    refine ⟨hUm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ ω, ‖(U ω : ℝ)‖ₑ ∂P = ∫⁻ ω, (U ω : ℝ≥0∞) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [← ofReal_norm, NNReal.norm_eq, ENNReal.ofReal_coe_nnreal]
    change ∫⁻ ω, ‖(U ω : ℝ)‖ₑ ∂P < ∞
    rw [h1]
    refine lt_of_le_of_lt (hliminf.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_))
      (ENNReal.ofReal_lt_top (r := B))
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (ENNReal.ofReal_le_ofReal (hbound n))
  refine ⟨hae, hUi, fun E τ hτ hE hi => ?_⟩
  obtain ⟨-, J, hJ, hJlim⟩ := h.payoff_le c hτ hE hi
  obtain ⟨-, -, hR⟩ := h.tendsto_reward hρm hlim
  set q₀ := ∫ ω, |X (τ ω) ω| / 2 ∂P - c * ∫ ω, (τ ω : ℝ) ∂P
  set A := ∫ ω, |X (U ω) ω| / 2 ∂P
  have hA : Tendsto (fun n => (∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P - J n) / c) atTop
      (𝓝 ((A + 0 - q₀) / c)) := ((hR.add hℓlim).sub hJlim).div_const c
  rw [add_zero] at hA
  have hle : ∀ n, ∫ ω, (T n ω : ℝ) ∂P
      ≤ (∫ ω, |X (T n ω) ω| / 2 ∂P + ∫ ω, ℓ n ω ∂P - J n) / c := fun n => by
    rw [le_div_iff₀ hc]
    linarith [key n, hJ n]
  have hnn : 0 ≤ (A - q₀) / c := ge_of_tendsto' hA fun n =>
    (integral_nonneg fun ω => NNReal.coe_nonneg _).trans (hle n)
  have h1 : ENNReal.ofReal (∫ ω, (U ω : ℝ) ∂P) ≤ ENNReal.ofReal ((A - q₀) / c) := by
    rw [ofReal_integral_eq_lintegral_ofReal hUi
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
    refine hliminf.trans ((liminf_le_liminf (Eventually.of_forall fun n =>
      ENNReal.ofReal_le_ofReal (hle n))).trans (le_of_eq ?_))
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hA).liminf_eq
  have h2 := (ENNReal.ofReal_le_ofReal_iff hnn).1 h1
  rw [le_div_iff₀ hc] at h2
  change q₀ ≤ A - c * ∫ ω, (U ω : ℝ) ∂P
  linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Chernoff model

Strzalecki, *Stochastic Choice Theory*, Section 9.6 (p. 129). The true utilities `S ℓ`, `S r` are
independent, `S x ∼ N(μ₀ x, σ₀²)`; the agent observes the signals `M x t = t S x + σ B x t`, with
independent Brownian motions `B ℓ`, `B r` that are independent of the utilities
(`IsChernoffModel`).

This file has the posterior mean `postMean` and variance `postVar` of formula (9.6), the fact that
the posterior precision is `σ₀⁻² + t σ⁻²`, linear in time (`postVar_inv`), the joint normality of
all variables in the model, their covariances, and the information of the agent (`info`). The
posterior distribution is in `ChernoffPosterior`.

The option `ℓ` is `true` and `r` is `false`. The proofs rest on one fact: jointly normal variables
are independent if they are uncorrelated (`indep_info`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {μ₀ : Bool → ℝ} {σ₀ σ : ℝ≥0} {S : Bool → Ω → ℝ} {B : Bool → ℝ≥0 → Ω → ℝ}

/-- **The Chernoff model** (Strzalecki, p. 129): `σ₀, σ > 0`; the utilities `S x ∼ N(μ₀ x, σ₀²)` and
the Brownian motions `B x`, with continuous paths, are measurable; `S x` is independent of `B x`,
and the pairs `(S x, B x)` are independent across the two options `x`. -/
def IsChernoffModel (μ₀ : Bool → ℝ) (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  0 < σ₀ ∧ 0 < σ ∧ (∀ x, Measurable (S x)) ∧ (∀ x t, Measurable (B x t)) ∧
    (∀ x ω, Continuous fun t => B x t ω) ∧
    (∀ x, HasLaw (S x) (gaussianReal (μ₀ x) (σ₀ ^ 2)) P) ∧ (∀ x, IsPreBrownianReal (B x) P) ∧
    (∀ x, IndepFun (S x) (fun ω t => B x t ω) P) ∧
    IndepFun (fun ω => (S true ω, fun t => B true t ω))
      (fun ω => (S false ω, fun t => B false t ω)) P

/-- The cumulative signal `M x t = t S x + σ B x t` (Strzalecki, p. 129). -/
def signal (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0) (x : Bool) (t : ℝ≥0) (ω : Ω) :
    ℝ := t * S x ω + σ * B x t ω

/-- The posterior variance `σ t²` of formula (9.6). -/
noncomputable def postVar (σ₀ σ : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2)

/-- The posterior mean `μ x t = μ₀ x σ t² / σ₀² + M x t σ t² / σ²` of formula (9.6). -/
noncomputable def postMean (μ₀ : Bool → ℝ) (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ)
    (B : Bool → ℝ≥0 → Ω → ℝ) (x : Bool) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2) + signal S B σ x t ω * (postVar σ₀ σ t / σ ^ 2)

/-- **Formula (9.6), the posterior precision** (Strzalecki, p. 129):
`σ t⁻² = σ₀⁻² + t σ⁻²`, which is deterministic and linear in time. -/
theorem postVar_inv (h0 : 0 < σ₀) (h : 0 < σ) (t : ℝ≥0) :
    (postVar σ₀ σ t)⁻¹ = (σ₀ ^ 2)⁻¹ + t * (σ ^ 2)⁻¹ := by
  unfold postVar
  field_simp

/-- The defining equation of the posterior variance, without fractions. -/
theorem postVar_mul (h : 0 < σ) (t : ℝ≥0) :
    (postVar σ₀ σ t : ℝ) * (σ ^ 2 + t * σ₀ ^ 2) = σ₀ ^ 2 * σ ^ 2 := by
  have hσ : (0 : ℝ) < σ := h
  unfold postVar
  push_cast
  field_simp

/-! ## The jointly normal family -/

/-- The utilities and the Brownian motions as one family of random variables. -/
def primitives (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) : Bool × Option ℝ≥0 → Ω → ℝ
  | (x, none) => S x
  | (x, some t) => B x t

/-- The model lives on a probability space. -/
theorem IsChernoffModel.isProbabilityMeasure (h : IsChernoffModel μ₀ σ₀ σ S B P) :
    IsProbabilityMeasure P :=
  (h.2.2.2.2.2.2.1 true).isGaussianProcess.isProbabilityMeasure

/-- **Joint normality** of the utilities and the Brownian motions. -/
theorem IsChernoffModel.isGaussianProcess (h : IsChernoffModel μ₀ σ₀ σ S B P) :
    IsGaussianProcess (primitives S B) P := by
  classical
  obtain ⟨-, -, hSm, hBm, -, hS, hB, hSB, hind⟩ := h
  refine ⟨fun I => ?_⟩
  set J : Finset ℝ≥0 := I.biUnion fun i => i.2.toFinset with hJ
  have hmem : ∀ i ∈ I, ∀ t, i.2 = some t → t ∈ J := fun i hi t ht =>
    Finset.mem_biUnion.2 ⟨i, hi, by rw [Option.mem_toFinset]; exact ht⟩
  have hres : Measurable fun f : ℝ≥0 → ℝ => J.restrict f := Finset.measurable_restrict J
  have h1 : ∀ x, HasGaussianLaw (fun ω => (S x ω, J.restrict (B x · ω))) P := fun x => by
    have hSx : HasGaussianLaw (S x) P := 
      { aemeasurable := (hSm x).aemeasurable
        isGaussian_map := by rw [(hS x).map_eq]; infer_instance }
    exact IndepFun.hasGaussianLaw hSx ((hB x).isGaussianProcess.hasGaussianLaw J)
      ((hSB x).comp measurable_id hres)
  have hres2 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) => (p.1, J.restrict p.2) :=
    measurable_fst.prodMk (hres.comp measurable_snd)
  have h2 := IndepFun.hasGaussianLaw (h1 true) (h1 false) (hind.comp hres2 hres2)
  let pr : Bool → ((ℝ × (J → ℝ)) × (ℝ × (J → ℝ))) →L[ℝ] (ℝ × (J → ℝ)) := fun x =>
    if x then ContinuousLinearMap.fst ℝ _ _ else ContinuousLinearMap.snd ℝ _ _
  let co : Option ℝ≥0 → (ℝ × (J → ℝ)) →L[ℝ] ℝ := fun o =>
    match o with
    | none => ContinuousLinearMap.fst ℝ _ _
    | some t => if ht : t ∈ J then
        (ContinuousLinearMap.proj ⟨t, ht⟩).comp (ContinuousLinearMap.snd ℝ _ _) else 0
  let K : ((ℝ × (J → ℝ)) × (ℝ × (J → ℝ))) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => (co i.1.2).comp (pr i.1.1)
  have h3 := h2.map_fun K
  convert! h3 using 1
  funext ω i
  obtain ⟨⟨x, o⟩, hi⟩ := i
  rcases o with - | t
  · cases x <;> rfl
  · have ht : t ∈ J := hmem _ hi t rfl
    cases x <;> simp [K, co, pr, primitives, ht]

/-- A finite linear combination of the family is a continuous linear function of finitely many of
its members. -/
theorem exists_of_mem_span {Y : Ω → ℝ} (hY : Y ∈ Submodule.span ℝ (Set.range (primitives S B))) :
    ∃ (I : Finset (Bool × Option ℝ≥0)) (K : (I → ℝ) →L[ℝ] ℝ),
      ∀ ω, Y ω = K (I.restrict (primitives S B · ω)) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hY
  refine ⟨c.support, ∑ i : c.support, c i • ContinuousLinearMap.proj i, fun ω => ?_⟩
  rw [Finsupp.sum, Finset.sum_apply, ← Finset.sum_coe_sort, sum_apply]
  rfl

/-- A finite linear combination of the family is normal. -/
theorem IsChernoffModel.map_of_mem_span (h : IsChernoffModel μ₀ σ₀ σ S B P) {Y : Ω → ℝ}
    (hY : Y ∈ Submodule.span ℝ (Set.range (primitives S B))) :
    HasGaussianLaw Y P := by
  obtain ⟨I, K, hK⟩ := exists_of_mem_span hY
  have h1 := (h.isGaussianProcess.hasGaussianLaw I).map_fun K
  convert! h1 using 1
  funext ω
  exact hK ω

/-- A linear combination of the utility `S x` and the value `B x t`. -/
def linComb (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (x : Bool) (a b : ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ := a * S x ω + b * B x t ω

/-- Linear combinations are in the span of the family. -/
theorem linComb_mem_span (x : Bool) (a b : ℝ) (t : ℝ≥0) :
    linComb S B x a b t ∈ Submodule.span ℝ (Set.range (primitives S B)) :=
  Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨(x, none), rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨(x, some t), rfl⟩))

/-- Linear combinations are square integrable. -/
theorem IsChernoffModel.memLp_linComb (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) (a b : ℝ)
    (t : ℝ≥0) : MemLp (linComb S B x a b t) 2 P := by
  have hG := h.isGaussianProcess
  exact ((hG.hasGaussianLaw_eval (x, none)).memLp_two.const_mul a).add
    ((hG.hasGaussianLaw_eval (x, some t)).memLp_two.const_mul b)

/-- The covariance of two linear combinations. -/
theorem IsChernoffModel.covariance_linComb (h : IsChernoffModel μ₀ σ₀ σ S B P) (x y : Bool)
    (a b a' b' : ℝ) (t r : ℝ≥0) : cov[linComb S B x a b t, linComb S B y a' b' r; P]
      = if x = y then a * a' * σ₀ ^ 2 + b * b' * min t r else 0 := by
  have hP := h.isProbabilityMeasure
  have hG := h.isGaussianProcess
  obtain ⟨-, -, hSm, hBm, -, hS, hB, hSB, hind⟩ := h
  have mS : ∀ x, MemLp (S x) 2 P := fun x => (hG.hasGaussianLaw_eval (x, none)).memLp_two
  have mB : ∀ x t, MemLp (B x t) 2 P := fun x t => (hG.hasGaussianLaw_eval (x, some t)).memLp_two
  have e1 : ∀ x a b t, linComb S B x a b t = (fun ω => a * S x ω) + fun ω => b * B x t ω :=
    fun _ _ _ _ => rfl
  have c1 : ∀ x r, cov[S x, B x r; P] = 0 := fun x r =>
    ((hSB x).comp (φ := id) (ψ := fun f : ℝ≥0 → ℝ => f r) measurable_id
      (measurable_pi_apply r)).covariance_eq_zero (mS x) (mB x r)
  have hp1 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) => p.1 := measurable_fst
  have hp2 : ∀ r, Measurable fun p : ℝ × (ℝ≥0 → ℝ) => p.2 r := fun r =>
    (measurable_pi_apply r).comp measurable_snd
  have d1 : cov[S true, S false; P] = 0 := (hind.comp hp1 hp1).covariance_eq_zero (mS _) (mS _)
  have d2 : ∀ r, cov[S true, B false r; P] = 0 := fun r =>
    (hind.comp hp1 (hp2 r)).covariance_eq_zero (mS _) (mB _ _)
  have d3 : ∀ t, cov[B true t, S false; P] = 0 := fun t =>
    (hind.comp (hp2 t) hp1).covariance_eq_zero (mB _ _) (mS _)
  have d4 : ∀ t r, cov[B true t, B false r; P] = 0 := fun t r =>
    (hind.comp (hp2 t) (hp2 r)).covariance_eq_zero (mB _ _) (mB _ _)
  have hvar : ∀ x, cov[S x, S x; P] = σ₀ ^ 2 := fun x => by
    rw [covariance_self (hSm x).aemeasurable, (hS x).variance_eq, variance_id_gaussianReal]
    push_cast
    rfl
  have hbil : cov[linComb S B x a b t, linComb S B y a' b' r; P]
      = a * a' * cov[S x, S y; P] + a * b' * cov[S x, B y r; P] + b * a' * cov[B x t, S y; P]
        + b * b' * cov[B x t, B y r; P] := by
    rw [e1, e1, covariance_add_left ((mS x).const_mul a) ((mB x t).const_mul b)
      (((mS y).const_mul a').add ((mB y r).const_mul b')),
      covariance_add_right ((mS x).const_mul a) ((mS y).const_mul a') ((mB y r).const_mul b'),
      covariance_add_right ((mB x t).const_mul b) ((mS y).const_mul a') ((mB y r).const_mul b')]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hbil]
  split_ifs with hxy
  · subst hxy
    rw [hvar, c1, covariance_comm (B x t), c1, (hB x).covariance_eval]
    push_cast
    ring
  · cases x <;> cases y
    · exact absurd rfl hxy
    · rw [covariance_comm, d1, covariance_comm, d3, covariance_comm, d2, covariance_comm, d4]
      ring
    · rw [d1, d2, d3, d4]
      ring
    · exact absurd rfl hxy

/-- The signal is a linear combination. -/
theorem signal_eq_linComb (x : Bool) (t : ℝ≥0) :
    signal S B σ x t = linComb S B x t σ t := rfl

/-! ## The information of the agent -/

/-- The two signals are measurable. -/
theorem IsChernoffModel.measurable_signal (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable (signal S B σ x t) :=
  ((h.2.2.1 x).const_mul _).add ((h.2.2.2.1 x t).const_mul _)

/-- The pair of signals at time `t` is measurable. -/
theorem IsChernoffModel.stronglyMeasurable_signals (h : IsChernoffModel μ₀ σ₀ σ S B P)
    (t : ℝ≥0) : StronglyMeasurable fun ω (x : Bool) => signal S B σ x t ω :=
  (Measurable.of_eval fun x => h.measurable_signal x t).stronglyMeasurable

/-- The information of the agent: the signals about both options up to time `t`. -/
def IsChernoffModel.info (h : IsChernoffModel μ₀ σ₀ σ S B P) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω (x : Bool) => signal S B σ x t ω) h.stronglyMeasurable_signals

/-- The signals are known. -/
theorem IsChernoffModel.measurable_signal_info (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable[h.info t] (signal S B σ x t) := by
  have h1 := (Filtration.stronglyAdapted_natural h.stronglyMeasurable_signals t).measurable
  exact (measurable_pi_apply x).comp h1

/-- **Uncorrelated normal variables are independent of the information.** A family of finite
linear combinations of the utilities and the Brownian motions that is uncorrelated with the signals
up to time `t` is independent of the information at time `t`. -/
theorem IsChernoffModel.indep_info (h : IsChernoffModel μ₀ σ₀ σ S B P) {ι : Type*} (t : ℝ≥0)
    {Y : ι → Ω → ℝ} (hYm : ∀ i, Measurable (Y i))
    (hY : ∀ i, Y i ∈ Submodule.span ℝ (Set.range (primitives S B)))
    (hcov : ∀ i x, ∀ r ≤ t, cov[Y i, signal S B σ x r; P] = 0) :
    Indep (MeasurableSpace.comap (fun ω i => Y i ω) inferInstance) (h.info t) P := by
  classical
  set Z : Bool × Set.Iic t → Ω → ℝ := fun p => signal S B σ p.1 p.2 with hZ
  have hG : IsGaussianProcess (Sum.elim Y Z) P := by
    refine h.isGaussianProcess.of_isGaussianProcess fun s => ?_
    rcases s with i | ⟨x, r⟩
    · exact exists_of_mem_span (hY i)
    · refine ⟨{(x, none), (x, some (r : ℝ≥0))},
        ((r : ℝ≥0) : ℝ) • ContinuousLinearMap.proj ⟨(x, none), by simp⟩
          + (σ : ℝ) • ContinuousLinearMap.proj ⟨(x, some (r : ℝ≥0)), by simp⟩, fun ω => ?_⟩
      rfl
  have hind := hG.indepFun_of_covariance_eq_zero (fun i => (hYm i).aemeasurable)
    (fun p => (h.measurable_signal p.1 p.2).aemeasurable) fun i p => hcov i p.1 p.2 p.2.2
  have hcur : Measurable fun (f : Bool × Set.Iic t → ℝ) (r : Set.Iic t) (x : Bool) => f (x, r) :=
    Measurable.of_eval fun r => Measurable.of_eval fun x => measurable_pi_apply _
  have h1 := hind.comp measurable_id hcur
  rw [IndepFun_iff_Indep] at h1
  have e : h.info t = MeasurableSpace.comap
      (fun ω (r : Set.Iic t) (x : Bool) => signal S B σ x r ω) inferInstance :=
    Filtration.natural_eq_comap _ _ t
  rw [e]
  exact h1

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Chernoff model: the posterior

Strzalecki, *Stochastic Choice Theory*, formula (9.6) (p. 129). In the Chernoff model
(`IsChernoffModel`; `exists_chernoffModel` shows that the model exists for all parameters):

* `formula_9_6`: given the signals up to time `t` the utilities are independent, and `S x` is
  normal with the mean `postMean` and the variance `postVar`;
* `condExp_utility`: the posterior mean is the conditional expectation of the utility;
* `isLearningProcess_postDiff`: the difference of the posterior means is a process with continuous
  paths and independent normal increments, whose variance over a period is deterministic;
* `isLearningCurve_diffVar`: less is learned in later periods. This is the nonstationarity that
  makes the optimal boundary decrease.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {μ₀ : Bool → ℝ} {σ₀ σ : ℝ≥0} {S : Bool → Ω → ℝ} {B : Bool → ℝ≥0 → Ω → ℝ}

/-! ## The error of the posterior mean -/

/-- The error `S x - μ x t` of the posterior mean, up to a constant. -/
noncomputable def postError (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (x : Bool)
    (t : ℝ≥0) : Ω → ℝ :=
  linComb S B x (1 - postVar σ₀ σ t / σ ^ 2 * t) (-(postVar σ₀ σ t / σ ^ 2 * σ)) t

/-- The error of the posterior mean is `postError` plus a constant. -/
theorem sub_postMean_eq (x : Bool) (t : ℝ≥0) (ω : Ω) :
    S x ω - postMean μ₀ σ₀ σ S B x t ω
      = postError σ₀ σ S B x t ω + -(μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2)) := by
  simp only [postMean, signal, postError, linComb]
  ring

/-- The errors are measurable. -/
theorem IsChernoffModel.measurable_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable (postError σ₀ σ S B x t) :=
  ((h.2.2.1 x).const_mul _).add ((h.2.2.2.1 x t).const_mul _)

/-- The errors are uncorrelated with the signals so far. -/
theorem IsChernoffModel.covariance_postError_signal (h : IsChernoffModel μ₀ σ₀ σ S B P)
    (x y : Bool) {r t : ℝ≥0} (hr : r ≤ t) :
    cov[postError σ₀ σ S B x t, signal S B σ y r; P] = 0 := by
  have hσ₀ : (0 : ℝ) < σ₀ := h.1
  have hσ : (0 : ℝ) < σ := h.2.1
  have hmul := postVar_mul (σ₀ := σ₀) h.2.1 t
  rw [signal_eq_linComb]
  refine (h.covariance_linComb _ _ _ _ _ _ _ _).trans ?_
  set p : ℝ := ((postVar σ₀ σ t : ℝ≥0) : ℝ) with hp
  have hp' : p = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  split_ifs
  · rw [min_eq_right hr, hp']
    field_simp
    ring
  · rfl

/-- The covariance of the errors at the times `s ≤ t` is the posterior variance at time `t`, and
the errors for the two options are uncorrelated. -/
theorem IsChernoffModel.covariance_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x y : Bool)
    {s t : ℝ≥0} (hs : s ≤ t) : cov[postError σ₀ σ S B x s, postError σ₀ σ S B y t; P]
      = if x = y then (postVar σ₀ σ t : ℝ) else 0 := by
  have hσ₀ : (0 : ℝ) < σ₀ := h.1
  have hσ : (0 : ℝ) < σ := h.2.1
  have hmul := postVar_mul (σ₀ := σ₀) h.2.1 t
  have hmul2 := postVar_mul (σ₀ := σ₀) h.2.1 s
  refine (h.covariance_linComb _ _ _ _ _ _ _ _).trans ?_
  set p : ℝ := ((postVar σ₀ σ t : ℝ≥0) : ℝ) with hp
  set q : ℝ := ((postVar σ₀ σ s : ℝ≥0) : ℝ) with hq
  have hp' : p = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  have hq' : q = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + s * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul2
  split_ifs
  · rw [min_eq_left hs, hp', hq']
    field_simp
    ring
  · rfl

/-- The errors are in the span of the utilities and the Brownian motions. -/
theorem postError_mem_span (x : Bool) (t : ℝ≥0) :
    postError σ₀ σ S B x t ∈ Submodule.span ℝ (Set.range (primitives S B)) :=
  linComb_mem_span _ _ _ _

/-- The errors are square integrable. -/
theorem IsChernoffModel.memLp_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : MemLp (postError σ₀ σ S B x t) 2 P := h.memLp_linComb _ _ _ _

/-- The utilities are square integrable. -/
theorem IsChernoffModel.memLp_utility (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) :
    MemLp (S x) 2 P := (h.isGaussianProcess.hasGaussianLaw_eval (x, none)).memLp_two

/-- The mean of the error, before the constant is added. -/
theorem IsChernoffModel.integral_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : ∫ ω, postError σ₀ σ S B x t ω ∂P = μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2) := by
  have hP := h.isProbabilityMeasure
  have hσ₀ : (0 : ℝ) < σ₀ := h.1
  have hσ : (0 : ℝ) < σ := h.2.1
  have hmul := postVar_mul (σ₀ := σ₀) h.2.1 t
  have hS := (h.memLp_utility x).integrable one_le_two
  have hB := (h.isGaussianProcess.hasGaussianLaw_eval (x, some t)).memLp_two.integrable one_le_two
  have hB' : Integrable (B x t) P := hB
  have e1 : ∫ ω, S x ω ∂P = μ₀ x := by
    rw [(h.2.2.2.2.2.1 x).integral_eq, integral_id_gaussianReal]
  have e2 : ∫ ω, B x t ω ∂P = 0 := (h.2.2.2.2.2.2.1 x).integral_eval t
  simp only [postError, linComb]
  rw [integral_add (hS.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul,
    e1, e2]
  set p : ℝ := ((postVar σ₀ σ t : ℝ≥0) : ℝ) with hp
  have hp' : p = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  rw [hp']
  field_simp
  ring

/-- **The error of the posterior mean is normal** with mean zero and the posterior variance. -/
theorem IsChernoffModel.map_error (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) (t : ℝ≥0) :
    P.map (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) = gaussianReal 0 (postVar σ₀ σ t) := by
  have hP := h.isProbabilityMeasure
  have h1 := (h.map_of_mem_span (postError_mem_span (σ₀ := σ₀) (σ := σ) x t)).map_eq_gaussianReal
  have hv : Var[postError σ₀ σ S B x t; P] = postVar σ₀ σ t := by
    rw [← covariance_self (h.measurable_postError x t).aemeasurable,
      h.covariance_postError x x le_rfl]
    simp
  rw [h.integral_postError, hv, Real.toNNReal_coe] at h1
  simp only [sub_postMean_eq]
  have h2 : P.map (fun ω => postError σ₀ σ S B x t ω + -(μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2)))
      = (P.map (postError σ₀ σ S B x t)).map (· + -(μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2))) :=
    (Measure.map_map (measurable_id.add_const _) (h.measurable_postError x t)).symm
  rw [h2, h1, gaussianReal_map_add_const, add_neg_cancel]

/-! ## The posterior distribution -/

/-- Each member of a family is measurable for the σ-algebra that the family generates. -/
theorem measurable_family {ι : Type*} (f : ι → Ω → ℝ) (i : ι) :
    Measurable[MeasurableSpace.comap (fun ω j => f j ω) inferInstance] (f i) :=
  fun s hs => ⟨(fun g : ι → ℝ => g i) ⁻¹' s, measurable_pi_apply i hs, rfl⟩

/-- The posterior mean is measurable. -/
theorem IsChernoffModel.measurable_postMean (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable (postMean μ₀ σ₀ σ S B x t) :=
  ((h.measurable_signal x t).mul_const _).const_add _

/-- The posterior mean is known at time `t`. -/
theorem IsChernoffModel.measurable_postMean_info (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable[h.info t] (postMean μ₀ σ₀ σ S B x t) :=
  ((h.measurable_signal_info x t).mul_const _).const_add _

/-- The errors for the two options are jointly independent of the information. -/
theorem IsChernoffModel.indep_errors (h : IsChernoffModel μ₀ σ₀ σ S B P) (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω x => postError σ₀ σ S B x t ω) inferInstance)
      (h.info t) P :=
  h.indep_info t (fun x => h.measurable_postError x t) (fun x => postError_mem_span x t)
    fun x y _ hr => h.covariance_postError_signal x y hr

/-- The errors for the two options are independent of each other. -/
theorem IsChernoffModel.indepFun_errors (h : IsChernoffModel μ₀ σ₀ σ S B P) (t : ℝ≥0) :
    IndepFun (fun ω => S true ω - postMean μ₀ σ₀ σ S B true t ω)
      (fun ω => S false ω - postMean μ₀ σ₀ σ S B false t ω) P := by
  have hG : IsGaussianProcess (fun x => postError σ₀ σ S B x t) P :=
    h.isGaussianProcess.of_isGaussianProcess fun x => exists_of_mem_span (postError_mem_span x t)
  have h1 := (hG.hasGaussianLaw_prodMk (s := true) (t := false)).indepFun_of_covariance_eq_zero
    (by rw [h.covariance_postError true false le_rfl]; simp)
  simp only [sub_postMean_eq]
  exact h1.comp (measurable_id.add_const _) (measurable_id.add_const _)

/-- **Formula (9.6)** (Strzalecki, p. 129): the posterior. Given the signals up to time `t`, the
utilities `S ℓ` and `S r` are independent and normal, `S x ∼ N(μ x t, σ t²)`, with
`μ x t = μ₀ x σ t² / σ₀² + M x t σ t² / σ²` and `σ t⁻² = σ₀⁻² + t σ⁻²`. That is, for every event `A`
known at time `t` and every Borel set `C`, the probability of `A` and `(S ℓ, S r) ∈ C` is the
integral over `A` of the probability of `C` under the product of the two normal distributions; and
the parameters are known at time `t`. -/
theorem formula_9_6 (h : IsChernoffModel μ₀ σ₀ σ S B P) (t : ℝ≥0) :
    (postVar σ₀ σ t)⁻¹ = (σ₀ ^ 2)⁻¹ + t * (σ ^ 2)⁻¹ ∧
    (∀ x, Measurable[h.info t] (postMean μ₀ σ₀ σ S B x t)) ∧
    ∀ A, MeasurableSet[h.info t] A → ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      P (A ∩ {ω | (S true ω, S false ω) ∈ C})
        = ∫⁻ ω in A, ((gaussianReal (postMean μ₀ σ₀ σ S B true t ω) (postVar σ₀ σ t)).prod
            (gaussianReal (postMean μ₀ σ₀ σ S B false t ω) (postVar σ₀ σ t))) C ∂P := by
  classical
  have hP := h.isProbabilityMeasure
  refine ⟨postVar_inv h.1 h.2.1 t, fun x => h.measurable_postMean_info x t, fun A hA C hC => ?_⟩
  have hA' : MeasurableSet A := h.info.le t _ hA
  set m : Bool → Ω → ℝ := fun x => postMean μ₀ σ₀ σ S B x t with hm
  set ξ : Ω → ℝ × ℝ := fun ω => (S true ω - m true ω, S false ω - m false ω) with hξ
  set Z : Ω → ℝ≥0∞ × (ℝ × ℝ) := fun ω =>
    (A.indicator (fun _ => 1) ω, (m true ω, m false ω)) with hZ
  have hξm : Measurable ξ := ((h.2.2.1 true).sub (h.measurable_postMean true t)).prodMk
    ((h.2.2.1 false).sub (h.measurable_postMean false t))
  have hZF : Measurable[h.info t] Z :=
    (Measurable.indicator (m := h.info t) measurable_const hA).prodMk
      ((h.measurable_postMean_info true t).prodMk (h.measurable_postMean_info false t))
  have hZm : Measurable Z := hZF.mono (h.info.le t) le_rfl
  have hind : IndepFun ξ Z P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (h.indep_errors t) ?_) hZF.comap_le
    refine Measurable.comap_le ?_
    have h1 : ∀ x, Measurable[MeasurableSpace.comap
        (fun ω x => postError σ₀ σ S B x t ω) inferInstance] (postError σ₀ σ S B x t) :=
      measurable_family fun x => postError σ₀ σ S B x t
    simp only [hξ, hm, sub_postMean_eq]
    exact ((h1 true).add_const _).prodMk ((h1 false).add_const _)
  have hξlaw : P.map ξ
      = (gaussianReal 0 (postVar σ₀ σ t)).prod (gaussianReal 0 (postVar σ₀ σ t)) := by
    have h1 : ∀ x, AEMeasurable (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) P := fun x =>
      ((h.2.2.1 x).sub (h.measurable_postMean x t)).aemeasurable
    have h2 := (h.indepFun_errors t).map_prod_eq_prod_map_map (h1 true) (h1 false)
    rw [h.map_error, h.map_error] at h2
    exact h2
  set Φ : (ℝ × ℝ) × (ℝ≥0∞ × (ℝ × ℝ)) → ℝ≥0∞ := fun p =>
    p.2.1 * C.indicator (fun _ => 1) (p.2.2.1 + p.1.1, p.2.2.2 + p.1.2) with hΦ
  have hg : Measurable fun p : (ℝ × ℝ) × (ℝ≥0∞ × (ℝ × ℝ)) =>
      (p.2.2.1 + p.1.1, p.2.2.2 + p.1.2) := by fun_prop
  have hΦm : Measurable Φ := (measurable_fst.comp measurable_snd).mul
    ((measurable_const.indicator hC).comp hg)
  have key := lintegral_indep_step hξm hZm hind hΦm
  have e1 : ∫⁻ ω, Φ (ξ ω, Z ω) ∂P = P (A ∩ {ω | (S true ω, S false ω) ∈ C}) := by
    have hD : MeasurableSet (A ∩ {ω | (S true ω, S false ω) ∈ C}) :=
      hA'.inter (((h.2.2.1 true).prodMk (h.2.2.1 false)) hC)
    rw [← lintegral_indicator_one hD]
    refine lintegral_congr fun ω => ?_
    simp only [hΦ, hξ, hZ, add_sub_cancel, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h1 : ω ∈ A <;> by_cases h2 : (S true ω, S false ω) ∈ C <;> simp [h1, h2]
  have e2 : ∀ ω, ∫⁻ y, Φ (y, Z ω) ∂P.map ξ = A.indicator (fun ω =>
      ((gaussianReal (m true ω) (postVar σ₀ σ t)).prod
        (gaussianReal (m false ω) (postVar σ₀ σ t))) C) ω := fun ω => by
    have hs : Measurable (Prod.map (m true ω + ·) (m false ω + ·) : ℝ × ℝ → ℝ × ℝ) :=
      (measurable_const_add _).prodMap (measurable_const_add _)
    have h3 : (gaussianReal (m true ω) (postVar σ₀ σ t)).prod
        (gaussianReal (m false ω) (postVar σ₀ σ t)) = (P.map ξ).map
          (Prod.map (m true ω + ·) (m false ω + ·)) := by
      rw [hξlaw, ← Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_add _),
        gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
    by_cases h1 : ω ∈ A
    · rw [Set.indicator_of_mem h1]
      rw [h3, Measure.map_apply hs hC, ← lintegral_indicator_one (hs hC)]
      simp only [hΦ, hZ, Set.indicator_of_mem h1, one_mul]
      rfl
    · rw [Set.indicator_of_notMem h1]
      simp [hΦ, hZ, h1]
  rw [← e1, key, ← lintegral_indicator hA']
  exact lintegral_congr e2

/-- **The posterior mean is the conditional expectation** of the utility. -/
theorem IsChernoffModel.condExp_utility (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) (t : ℝ≥0) :
    postMean μ₀ σ₀ σ S B x t =ᵐ[P] P[S x | h.info t] := by
  have hP := h.isProbabilityMeasure
  have hS := (h.memLp_utility x).integrable one_le_two
  have hE := (h.memLp_postError (σ₀ := σ₀) x t).integrable one_le_two
  have hD : Integrable (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) P := by
    simp only [sub_postMean_eq]
    exact hE.add (integrable_const _)
  have hM : Integrable (postMean μ₀ σ₀ σ S B x t) P := by
    have := hS.sub hD
    convert! this using 1
    funext ω
    simp
  have hle : MeasurableSpace.comap (fun ω x => postError σ₀ σ S B x t ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval fun x => h.measurable_postError x t).comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω x => postError σ₀ σ S B x t ω)
      inferInstance] fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω := by
    simp only [sub_postMean_eq]
    exact ((measurable_family (fun x => postError σ₀ σ S B x t) x).add_const _).stronglyMeasurable
  have h1 := condExp_indep_eq hle (h.info.le t) hsm (h.indep_errors t)
  have hz : ∫ ω, (S x ω - postMean μ₀ σ₀ σ S B x t ω) ∂P = 0 := by
    simp only [sub_postMean_eq]
    rw [integral_add hE (integrable_const _), h.integral_postError]
    simp
  have h2 : P[postMean μ₀ σ₀ σ S B x t | h.info t] = postMean μ₀ σ₀ σ S B x t :=
    condExp_of_stronglyMeasurable (h.info.le t)
      (h.measurable_postMean_info x t).stronglyMeasurable hM
  have h3 := condExp_add hD hM (h.info t)
  have e : (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) + postMean μ₀ σ₀ σ S B x t = S x := by
    funext ω
    simp
  rw [e, h2] at h3
  filter_upwards [h1, h3] with ω h4 h5
  rw [h5, Pi.add_apply, h4, hz, zero_add]

/-! ## The difference of the posterior means -/

/-- The posterior mean difference `μ t = μ ℓ t - μ r t` (Strzalecki, p. 130). -/
noncomputable def postDiff (μ₀ : Bool → ℝ) (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ)
    (B : Bool → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  postMean μ₀ σ₀ σ S B true t ω - postMean μ₀ σ₀ σ S B false t ω

/-- The variance of `μ t` as seen at time zero: `2 (σ₀² - σ t²)`. -/
noncomputable def diffVar (σ₀ σ : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := 2 * (σ₀ ^ 2 - postVar σ₀ σ t)

/-- The posterior variance decreases over time and is at most the prior variance. -/
theorem postVar_antitone (h : 0 < σ) : Antitone (postVar σ₀ σ) ∧ ∀ t, postVar σ₀ σ t ≤ σ₀ ^ 2 := by
  constructor
  · intro s t hst
    unfold postVar
    gcongr
  · intro t
    unfold postVar
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact le_self_add

/-- `diffVar` as a real number. -/
theorem coe_diffVar (h : 0 < σ) (t : ℝ≥0) :
    (diffVar σ₀ σ t : ℝ) = 2 * (σ₀ ^ 2 - postVar σ₀ σ t) := by
  unfold diffVar
  rw [NNReal.coe_mul, NNReal.coe_sub ((postVar_antitone h).2 t)]
  push_cast
  ring

/-- **Less is learned in later periods**: the variance of the posterior mean difference grows, at
a decreasing rate that is at most `2 σ₀⁴ / σ²`. -/
theorem isLearningCurve_diffVar (h : 0 < σ) :
    IsLearningCurve (diffVar σ₀ σ) (2 * σ₀ ^ 4 / σ ^ 2) := by
  have hσ : (0 : ℝ) < σ := h
  have hmono : Monotone (diffVar σ₀ σ) := fun s t hst => by
    unfold diffVar
    gcongr
    exact (postVar_antitone h).1 hst
  have hinc : ∀ q r : ℝ≥0, ((diffVar σ₀ σ (q + r) - diffVar σ₀ σ q : ℝ≥0) : ℝ)
      = 2 * σ₀ ^ 4 * σ ^ 2 * r / ((σ ^ 2 + q * σ₀ ^ 2) * (σ ^ 2 + (q + r) * σ₀ ^ 2)) := by
    intro q r
    rw [NNReal.coe_sub (hmono le_self_add), coe_diffVar h, coe_diffVar h]
    unfold postVar
    push_cast
    field_simp
    ring
  refine ⟨hmono, fun r => fun q q' hq => ?_, fun q r => ?_⟩
  · rw [← NNReal.coe_le_coe, hinc, hinc]
    have : (q : ℝ) ≤ q' := hq
    gcongr
  · rw [← NNReal.coe_le_coe, hinc]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (σ : ℝ) ^ 2 * σ ^ 2 ≤ (σ ^ 2 + q * σ₀ ^ 2) * (σ ^ 2 + (q + r) * σ₀ ^ 2) := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * σ₀ ^ 4 * r)
    refine le_trans (le_of_eq (by ring)) h2

/-- An increment of the posterior mean difference is a difference of errors, up to a constant. -/
theorem postDiff_sub_eq (s t : ℝ≥0) (ω : Ω) :
    postDiff μ₀ σ₀ σ S B t ω - postDiff μ₀ σ₀ σ S B s ω
      = (postError σ₀ σ S B true s - postError σ₀ σ S B false s
          - (postError σ₀ σ S B true t - postError σ₀ σ S B false t)) ω
        + ((μ₀ true - μ₀ false) * ((postVar σ₀ σ t - postVar σ₀ σ s) / σ₀ ^ 2)) := by
  simp only [postDiff, postMean, signal, postError, linComb, Pi.sub_apply]
  ring

/-- **The posterior mean difference has independent normal increments** and continuous paths, and
it is the conditional expectation of `S ℓ - S r`. -/
theorem isLearningProcess_postDiff (h : IsChernoffModel μ₀ σ₀ σ S B P) :
    IsLearningProcess h.info (postDiff μ₀ σ₀ σ S B) (diffVar σ₀ σ)
      (fun ω => S true ω - S false ω) P := by
  have hP := h.isProbabilityMeasure
  have hσ : (0 : ℝ) < σ := h.2.1
  refine ⟨fun t => (h.measurable_postMean_info true t).sub (h.measurable_postMean_info false t),
    fun ω => ?_, fun s t hst => ?_, (h.memLp_utility true).sub (h.memLp_utility false),
    fun t => ?_⟩
  · have h1 : Continuous fun t => ((postVar σ₀ σ t : ℝ≥0) : ℝ) := by
      unfold postVar
      push_cast
      exact continuous_const.div (by fun_prop) fun t => by positivity
    have h2 : ∀ x, Continuous fun t => signal S B σ x t ω := fun x =>
      (NNReal.continuous_coe.mul_const _).add ((h.2.2.2.2.1 x ω).const_mul _)
    have h3 := h2 true
    have h4 := h2 false
    simp only [postDiff, postMean]
    fun_prop
  · set D : Ω → ℝ := postError σ₀ σ S B true s - postError σ₀ σ S B false s
      - (postError σ₀ σ S B true t - postError σ₀ σ S B false t) with hD
    set k : ℝ := (μ₀ true - μ₀ false) * ((postVar σ₀ σ t - postVar σ₀ σ s) / σ₀ ^ 2) with hk
    have L := fun x r => h.memLp_postError (σ₀ := σ₀) x r
    have hL : ∀ r, MemLp (postError σ₀ σ S B true r - postError σ₀ σ S B false r) 2 P := fun r =>
      (L true r).sub (L false r)
    have hDm : Measurable D :=
      ((h.measurable_postError true s).sub (h.measurable_postError false s)).sub
      ((h.measurable_postError true t).sub (h.measurable_postError false t))
    have hDspan : D ∈ Submodule.span ℝ (Set.range (primitives S B)) :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (postError_mem_span _ _) (postError_mem_span _ _))
        (Submodule.sub_mem _ (postError_mem_span _ _) (postError_mem_span _ _))
    have hvst : postVar σ₀ σ t ≤ postVar σ₀ σ s := (postVar_antitone h.2.1).1 hst
    have hcc : ∀ r q, r ≤ q → cov[postError σ₀ σ S B true r - postError σ₀ σ S B false r,
        postError σ₀ σ S B true q - postError σ₀ σ S B false q; P] = 2 * postVar σ₀ σ q := by
      intro r q hrq
      rw [covariance_sub_left (L _ _) (L _ _) (hL q), covariance_sub_right (L _ _) (L _ _) (L _ _),
        covariance_sub_right (L _ _) (L _ _) (L _ _), h.covariance_postError _ _ hrq,
        h.covariance_postError _ _ hrq, h.covariance_postError _ _ hrq,
        h.covariance_postError _ _ hrq]
      simp
      ring
    have hvar : Var[D; P] = ((diffVar σ₀ σ t - diffVar σ₀ σ s : ℝ≥0) : ℝ) := by
      rw [← covariance_self hDm.aemeasurable, hD, covariance_sub_left (hL s) (hL t)
        ((hL s).sub (hL t)), covariance_sub_right (hL s) (hL s) (hL t),
        covariance_sub_right (hL t) (hL s) (hL t), hcc _ _ le_rfl, hcc _ _ le_rfl, hcc _ _ hst,
        covariance_comm, hcc _ _ hst,
        NNReal.coe_sub ((isLearningCurve_diffVar h.2.1).1 hst), coe_diffVar h.2.1,
        coe_diffVar h.2.1]
      ring
    have hmean : ∫ ω, D ω ∂P = -k := by
      have I := fun x r => (L x r).integrable one_le_two
      have e : ∫ ω, D ω ∂P = ∫ ω, (postError σ₀ σ S B true s ω - postError σ₀ σ S B false s ω
          - (postError σ₀ σ S B true t ω - postError σ₀ σ S B false t ω)) ∂P := rfl
      have I2 : ∀ r, Integrable (fun ω => postError σ₀ σ S B true r ω
        - postError σ₀ σ S B false r ω) P := fun r => (I _ _).sub (I _ _)
      rw [e, integral_sub (I2 s) (I2 t), integral_sub (I _ _) (I _ _),
        integral_sub (I _ _) (I _ _), h.integral_postError, h.integral_postError,
        h.integral_postError, h.integral_postError, hk]
      ring
    have hinc : (fun ω => postDiff μ₀ σ₀ σ S B t ω - postDiff μ₀ σ₀ σ S B s ω)
        = fun ω => D ω + k := funext fun ω => postDiff_sub_eq s t ω
    rw [hinc]
    constructor
    · refine ⟨(hDm.add_const _).aemeasurable, ?_⟩
      have h1 := (h.map_of_mem_span hDspan).map_eq_gaussianReal
      rw [hmean, hvar, Real.toNNReal_coe] at h1
      have h2 : P.map (fun ω => D ω + k) = (P.map D).map (· + k) :=
        (Measure.map_map (measurable_id.add_const _) hDm).symm
      rw [h2, h1, gaussianReal_map_add_const, neg_add_cancel]
    · have h1 := h.indep_info (ι := Unit) s (Y := fun _ => D) (fun _ => hDm) (fun _ => hDspan)
        fun _ y r hr => by
          have hsig : MemLp (signal S B σ y r) 2 P := h.memLp_linComb _ _ _ _
          rw [hD, covariance_sub_left (hL s) (hL t) hsig, covariance_sub_left (L _ _) (L _ _) hsig,
            covariance_sub_left (L _ _) (L _ _) hsig, h.covariance_postError_signal _ _ hr,
            h.covariance_postError_signal _ _ hr,
            h.covariance_postError_signal _ _ (hr.trans hst),
            h.covariance_postError_signal _ _ (hr.trans hst)]
          simp
      refine indep_of_indep_of_le_left h1 (Measurable.comap_le ?_)
      exact (measurable_family (fun _ : Unit => D) ()).add_const _
  · have h1 := condExp_sub ((h.memLp_utility true).integrable one_le_two)
      ((h.memLp_utility false).integrable one_le_two) (h.info t)
    filter_upwards [h1, h.condExp_utility true t, h.condExp_utility false t] with ω h2 h3 h4
    have h5 : (P[fun ω => S true ω - S false ω | h.info t]) ω
        = (P[S true | h.info t]) ω - (P[S false | h.info t]) ω := h2
    rw [h5, postDiff, h3, h4]

/-! ## The model exists -/

/-- A Brownian motion on one probability space gives one on every space that maps onto it. -/
theorem isPreBrownianReal_comp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) {g : Ω' → Ω}
    (hg : MeasurePreserving g Q P) : IsPreBrownianReal (fun t ω => W t (g ω)) Q := by
  refine ⟨fun I => ?_⟩
  have hm : Measurable fun ω => I.restrict (W · ω) := Measurable.of_eval fun i => hWm i
  refine ⟨(hm.comp hg.measurable).aemeasurable, ?_⟩
  have h1 : Q.map (fun ω => I.restrict (fun t => W t (g ω)))
      = (Q.map g).map (fun ω => I.restrict (W · ω)) := (Measure.map_map hm hg.measurable).symm
  rw [h1, hg.map_eq, (hW.hasLaw I).map_eq]

/-- Independence is kept under a measure preserving map. -/
theorem indepFun_comp_measurePreserving {Ω' α β : Type*} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace α] [MeasurableSpace β] {Q : Measure Ω'} {f : Ω → α} {f' : Ω → β}
    (hf : Measurable f) (hf' : Measurable f') (h : IndepFun f f' P) {g : Ω' → Ω}
    (hg : MeasurePreserving g Q P) : IndepFun (fun ω => f (g ω)) (fun ω => f' (g ω)) Q := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 := h s t hs ht
  rw [← hg.measure_preimage ((hf hs).inter (hf' ht)).nullMeasurableSet,
    ← hg.measure_preimage (hf hs).nullMeasurableSet,
    ← hg.measure_preimage (hf' ht).nullMeasurableSet] at h1
  exact h1

/-- **The Chernoff model exists**, for all prior means and all positive `σ₀` and `σ`. -/
theorem exists_chernoffModel (μ₀ : Bool → ℝ) {σ₀ σ : ℝ≥0} (h0 : 0 < σ₀) (h : 0 < σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : Bool → Ω → ℝ)
      (B : Bool → ℝ≥0 → Ω → ℝ), IsChernoffModel μ₀ σ₀ σ S B P := by
  obtain ⟨Ω, mΩ, P, hP, W, hW, hWm, hWc⟩ := exists_isBrownianReal_measurable_continuous
  set ν : Bool → Measure (ℝ × Ω) := fun x => (gaussianReal (μ₀ x) (σ₀ ^ 2)).prod P with hν
  have hνP : ∀ x, IsProbabilityMeasure (ν x) := fun x => by
    simp only [hν]
    infer_instance
  let pr : Bool → (ℝ × Ω) × (ℝ × Ω) → ℝ × Ω := fun x ω => if x then ω.1 else ω.2
  have hpr : ∀ x, MeasurePreserving (pr x) ((ν true).prod (ν false)) (ν x) := fun x => by
    cases x
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hWp : Measurable fun ω t => W t ω := Measurable.of_eval hWm
  have hpair : Measurable fun p : ℝ × Ω => (p.1, fun t => W t p.2) :=
    measurable_fst.prodMk (hWp.comp measurable_snd)
  have h1 : ∀ x, MeasurePreserving (fun ω => (pr x ω).1) ((ν true).prod (ν false))
      (gaussianReal (μ₀ x) (σ₀ ^ 2)) := fun x => measurePreserving_fst.comp (hpr x)
  have h2 : ∀ x, MeasurePreserving (fun ω => (pr x ω).2) ((ν true).prod (ν false)) P := fun x =>
    measurePreserving_snd.comp (hpr x)
  refine ⟨(ℝ × Ω) × (ℝ × Ω), inferInstance, (ν true).prod (ν false), fun x ω => (pr x ω).1,
    fun x t ω => W t (pr x ω).2, h0, h, fun x => (h1 x).measurable,
    fun x t => (hWm t).comp (h2 x).measurable, fun x ω => (hWc _).1,
    fun x => ⟨(h1 x).measurable.aemeasurable, (h1 x).map_eq⟩,
    fun x => isPreBrownianReal_comp hW.toIsPreBrownianReal hWm (h2 x), fun x => ?_, ?_⟩
  · exact indepFun_comp_measurePreserving measurable_fst (hWp.comp measurable_snd)
      (indepFun_prod measurable_id hWp) (hpr x)
  · exact indepFun_prod hpair hpair

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Chernoff model: the optimal stopping time

Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130; Fudenberg, Strack and Strzalecki,
2018), with a complete proof (`proposition_9_10`), and footnote 15 (`claim_9_6_regret`).

A policy is a stopping time `τ`, which may be infinite, and a choice `χ` that is known at time `τ`
(`IsPolicy`). Its value is `E[S χ] - c E[τ]` (`policyValue`), which is `-∞` if `E[τ] = ∞`. The
theorem: there is a decreasing function `k`, which depends only on `σ₀`, `σ` and `c`, such that
stopping at `inf {t ≥ 0 : |μ t| ≥ k t}` and choosing the option with the higher posterior mean is
optimal among all policies. With equal prior means the same time is `inf {t ≥ 0 : |M t| ≥ b t}` for
the net signal `M = M ℓ - M r`, with `b t = k t σ² / σ t²`.

Departures from the text. The proposition speaks of "the" optimal stopping time `τ*`; that two
optimal times agree almost surely is not proved here. The function `k` is shown to be nonnegative,
and the optimal time to be finite almost surely with a finite mean.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {μ₀ : Bool → ℝ} {σ₀ σ : ℝ≥0} {S : Bool → Ω → ℝ} {B : Bool → ℝ≥0 → Ω → ℝ} {c : ℝ}

/-! ## Policies -/

/-- **A policy** (Strzalecki, Section 9.6): the stopping time `τ`, with `∞` for never, and the
choice `χ`, which is known at time `τ`. -/
def IsPolicy (F : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0∞) (χ : Ω → Bool) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[F t] {ω | τ ω ≤ t} ∧
    MeasurableSet[F t] ({ω | χ ω = true} ∩ {ω | τ ω ≤ t})

/-- **The value of a policy**: the expected true utility of the chosen option less the expected
cost, `E[S χ] - c E[τ]`. It is `-∞` if the expected time is infinite. -/
noncomputable def policyValue (S : Bool → Ω → ℝ) (c : ℝ) (τ : Ω → ℝ≥0∞) (χ : Ω → Bool)
    (P : Measure Ω) : EReal :=
  ((∫ ω, S (χ ω) ω ∂P : ℝ) : EReal) - ((ENNReal.ofReal c * ∫⁻ ω, τ ω ∂P : ℝ≥0∞) : EReal)

/-- The first time at which the path `m` reaches the boundary `k`, above or below:
`inf {t ≥ 0 : |m t| ≥ k t}`, which is `∞` if the boundary is never reached. -/
noncomputable def crossingTime (k m : ℝ≥0 → ℝ) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : k t ≤ |m t|, (t : ℝ≥0∞)

/-- The crossing time is the hitting time if the boundary is reached. -/
theorem crossingTime_eq {k m : ℝ≥0 → ℝ} (h : Hits k m) : crossingTime k m = hitTime k m := by
  unfold crossingTime
  refine le_antisymm ?_ (le_iInf fun t => le_iInf fun ht => ENNReal.coe_le_coe.2 (hitTime_le ht))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt (s := {t | k t ≤ |m t|}) h
    (lt_add_of_pos_right (hitTime k m) hε)
  refine (iInf₂_le t ht).trans ?_
  exact_mod_cast h1.le

/-- The crossing time is infinite if the boundary is not reached. -/
theorem crossingTime_of_not_hits {k m : ℝ≥0 → ℝ} (h : ¬ Hits k m) : crossingTime k m = ∞ := by
  unfold crossingTime
  exact iInf_eq_top.2 fun t => iInf_eq_top.2 fun ht => absurd ⟨t, ht⟩ h

/-- The policy value when the expected time is finite. -/
theorem policyValue_of_ne_top (hc : 0 < c) {τ : Ω → ℝ≥0∞} (χ : Ω → Bool)
    (hτ : ∫⁻ ω, τ ω ∂P ≠ ∞) : policyValue S c τ χ P
      = ((∫ ω, S (χ ω) ω ∂P - c * (∫⁻ ω, τ ω ∂P).toReal : ℝ) : EReal) := by
  unfold policyValue
  rw [← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hτ),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← EReal.coe_sub]

/-- **A policy is worth the expected posterior mean of the option it chooses.** For a policy with
a finite expected time, `E[S χ]` is the average of the prior means plus `E|μ τ| / 2` at most, with
equality if the policy chooses the option with the higher posterior mean. -/
theorem IsChernoffModel.integral_choice (h : IsChernoffModel μ₀ σ₀ σ S B P) {τ : Ω → ℝ≥0∞}
    {χ : Ω → Bool} (hp : IsPolicy h.info τ χ) (hτ : ∀ᵐ ω ∂P, τ ω ≠ ∞) :
    ∫ ω, S (χ ω) ω ∂P ≤ (μ₀ true + μ₀ false) / 2
        + ∫ ω, |postDiff μ₀ σ₀ σ S B (τ ω).toNNReal ω| / 2 ∂P ∧
      ((∀ᵐ ω ∂P, χ ω = true ↔ 0 ≤ postDiff μ₀ σ₀ σ S B (τ ω).toNNReal ω) →
        ∫ ω, S (χ ω) ω ∂P = (μ₀ true + μ₀ false) / 2
          + ∫ ω, |postDiff μ₀ σ₀ σ S B (τ ω).toNNReal ω| / 2 ∂P) := by
  classical
  have hP := h.isProbabilityMeasure
  have hX := isLearningProcess_postDiff h
  set X := postDiff μ₀ σ₀ σ S B with hXdef
  set T : Ω → ℝ≥0 := fun ω => (τ ω).toNNReal with hT
  set E : Set Ω := {ω | τ ω ≠ ∞} with hE
  set A : Set Ω := {ω | χ ω = true} with hA
  have hET : ∀ t, E ∩ {ω | T ω ≤ t} = {ω | τ ω ≤ t} := fun t => by
    ext ω
    simp only [hE, hT, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← ENNReal.coe_toNNReal h1]
      exact ENNReal.coe_le_coe.2 h2
    · intro h1
      have h2 : τ ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
      rw [← ENNReal.coe_toNNReal h2] at h1
      exact ⟨h2, ENNReal.coe_le_coe.1 h1⟩
  have hF1 : ∀ t, MeasurableSet[h.info t] ((A ∩ E) ∩ {ω | T ω ≤ t}) := fun t => by
    rw [Set.inter_assoc, hET]
    exact (hp t).2
  have hF2 : ∀ t, MeasurableSet[h.info t] ((E \ A) ∩ {ω | T ω ≤ t}) := fun t => by
    have e : (E \ A) ∩ {ω | T ω ≤ t} = {ω | τ ω ≤ t} \ (A ∩ {ω | τ ω ≤ t}) := by
      rw [← hET t]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [e]
    exact (hp t).1.diff (hp t).2
  have hm1 : MeasurableSet (A ∩ E) := measurableSet_of_forall_inter_le hF1
  have hm2 : MeasurableSet (E \ A) := measurableSet_of_forall_inter_le hF2
  have hs : ∀ t, StronglyMeasurable[h.info t] (X t) := fun t => (hX.1 t).stronglyMeasurable
  obtain ⟨i1, o1⟩ := optional_sampling hX.2.2.2.1 hX.2.2.2.2 hs hX.2.1 hF1
  obtain ⟨i2, o2⟩ := optional_sampling hX.2.2.2.1 hX.2.2.2.2 hs hX.2.1 hF2
  have I1 : IntegrableOn (fun ω => X (T ω) ω) (A ∩ E) P := i1.integrable one_le_two
  have I2 : IntegrableOn (fun ω => X (T ω) ω) (E \ A) P := i2.integrable one_le_two
  have hSi := fun x => (h.memLp_utility x).integrable one_le_two
  have hζ : Integrable (fun ω => S true ω - S false ω) P := (hSi true).sub (hSi false)
  have hsum : Integrable (fun ω => (S true ω + S false ω) / 2) P :=
    ((hSi true).add (hSi false)).div_const 2
  have hdisj : Disjoint (A ∩ E) (E \ A) := Set.disjoint_left.2 fun ω h1 h2 => h2.2 h1.1
  have huniv : (A ∩ E ∪ E \ A : Set Ω) =ᵐ[P] Set.univ := by
    refine eventuallyEqSet_univ.2 ?_
    filter_upwards [hτ] with ω hω
    by_cases h1 : ω ∈ A
    · exact Or.inl ⟨h1, hω⟩
    · exact Or.inr ⟨hω, h1⟩
  -- splitting an integral into the two events
  have hsplit : ∀ f : Ω → ℝ, IntegrableOn f (A ∩ E) P → IntegrableOn f (E \ A) P →
      ∫ ω, f ω ∂P = ∫ ω in A ∩ E, f ω ∂P + ∫ ω in E \ A, f ω ∂P := fun f h1 h2 => by
    rw [← setIntegral_union hdisj hm2 h1 h2, setIntegral_congr_set huniv, setIntegral_univ]
  have e1 : ∫ ω in A ∩ E, S (χ ω) ω ∂P
      = ∫ ω in A ∩ E, ((S true ω + S false ω) / 2 + (S true ω - S false ω) / 2) ∂P := by
    refine setIntegral_congr_fun hm1 fun ω hω => ?_
    have : χ ω = true := hω.1
    simp only [this]
    ring
  have e2 : ∫ ω in E \ A, S (χ ω) ω ∂P
      = ∫ ω in E \ A, ((S true ω + S false ω) / 2 - (S true ω - S false ω) / 2) ∂P := by
    refine setIntegral_congr_fun hm2 fun ω hω => ?_
    have : χ ω = false := by simpa [hA] using hω.2
    simp only [this]
    ring
  have J1 : IntegrableOn (fun ω => S (χ ω) ω) (A ∩ E) P :=
    (hSi true).integrableOn.congr_fun (fun ω hω => by
      have : χ ω = true := hω.1
      simp only [this]) hm1
  have J2 : IntegrableOn (fun ω => S (χ ω) ω) (E \ A) P :=
    (hSi false).integrableOn.congr_fun (fun ω hω => by
      have : χ ω = false := by simpa [hA] using hω.2
      simp only [this]) hm2
  have hmean : ∫ ω, (S true ω + S false ω) / 2 ∂P = (μ₀ true + μ₀ false) / 2 := by
    rw [integral_div, integral_add (hSi _) (hSi _), (h.2.2.2.2.2.1 true).integral_eq,
      (h.2.2.2.2.2.1 false).integral_eq, integral_id_gaussianReal, integral_id_gaussianReal]
  have hval : ∫ ω, S (χ ω) ω ∂P = (μ₀ true + μ₀ false) / 2
      + (∫ ω in A ∩ E, X (T ω) ω / 2 ∂P + ∫ ω in E \ A, -(X (T ω) ω / 2) ∂P) := by
    rw [hsplit _ J1 J2, e1, e2,
      integral_add hsum.integrableOn (hζ.div_const 2).integrableOn,
      integral_sub hsum.integrableOn (hζ.div_const 2).integrableOn, ← hmean,
      hsplit _ hsum.integrableOn hsum.integrableOn, integral_neg]
    simp only [integral_div, o1, o2]
    ring
  have K1 : IntegrableOn (fun ω => |X (T ω) ω| / 2) (A ∩ E) P := I1.abs.div_const 2
  have K2 : IntegrableOn (fun ω => |X (T ω) ω| / 2) (E \ A) P := I2.abs.div_const 2
  rw [hval, hsplit _ K1 K2]
  constructor
  · have h1 : ∫ ω in A ∩ E, X (T ω) ω / 2 ∂P ≤ ∫ ω in A ∩ E, |X (T ω) ω| / 2 ∂P :=
      integral_mono (I1.div_const 2) K1 fun ω => by
        have := le_abs_self (X (T ω) ω)
        beta_reduce
        linarith
    have h2 : ∫ ω in E \ A, -(X (T ω) ω / 2) ∂P ≤ ∫ ω in E \ A, |X (T ω) ω| / 2 ∂P :=
      integral_mono (I2.div_const 2).neg K2 fun ω => by
        have := neg_le_abs (X (T ω) ω)
        beta_reduce
        linarith
    linarith
  · intro hχ
    have h1 : ∫ ω in A ∩ E, X (T ω) ω / 2 ∂P = ∫ ω in A ∩ E, |X (T ω) ω| / 2 ∂P := by
      refine setIntegral_congr_ae hm1 ?_
      filter_upwards [hχ] with ω hω hmem
      rw [abs_of_nonneg (hω.1 hmem.1)]
    have h2 : ∫ ω in E \ A, -(X (T ω) ω / 2) ∂P = ∫ ω in E \ A, |X (T ω) ω| / 2 ∂P := by
      refine setIntegral_congr_ae hm2 ?_
      filter_upwards [hχ] with ω hω hmem
      have : X (T ω) ω < 0 := not_le.1 fun h3 => hmem.2 (hω.2 h3)
      rw [abs_of_neg this]
      ring
    rw [h1, h2]

/-! ## The optimal policy -/

/-- The boundary `k` of Proposition 9.10. -/
noncomputable def chernoffBoundary (σ₀ σ : ℝ≥0) (c : ℝ) : ℝ≥0 → ℝ := stopLevel (diffVar σ₀ σ) c

/-- The choice at the time `τ`: the option with the higher posterior mean. -/
noncomputable def bestChoice (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) : Bool :=
  open Classical in decide (0 ≤ X (τ ω).toNNReal ω)

/-- **Optimality of the boundary policy.** Stopping when the posterior mean difference reaches
`chernoffBoundary`, and choosing the option with the higher posterior mean, is a policy; it stops
almost surely, with a finite expected time; and no policy has a higher value. -/
theorem chernoff_optimal (h : IsChernoffModel μ₀ σ₀ σ S B P) (hc : 0 < c) :
    let X := postDiff μ₀ σ₀ σ S B
    let τ := fun ω => crossingTime (chernoffBoundary σ₀ σ c) (X · ω)
    IsPolicy h.info τ (bestChoice X τ) ∧ (∀ᵐ ω ∂P, τ ω ≠ ∞) ∧ ∫⁻ ω, τ ω ∂P ≠ ∞ ∧
      ∀ τ' χ', IsPolicy h.info τ' χ' →
        policyValue S c τ' χ' P ≤ policyValue S c τ (bestChoice X τ) P := by
  classical
  intro X τ
  have hP := h.isProbabilityMeasure
  have hX : IsLearningProcess h.info X _ _ P := isLearningProcess_postDiff h
  have hv := isLearningCurve_diffVar (σ₀ := σ₀) h.2.1
  have hL : 0 < 2 * σ₀ ^ 4 / σ ^ 2 := by
    have h1 := h.1
    have h2 := h.2.1
    positivity
  obtain ⟨hhit, hint, hopt⟩ := stopLevel_optimal hX hv hL hc
  set k := stopLevel (diffVar σ₀ σ) c with hk
  have hτhit : ∀ ω, Hits k (X · ω) → τ ω = hitTime k (X · ω) := fun ω hω => crossingTime_eq hω
  have hτle : ∀ (t : ℝ≥0) ω, τ ω ≤ t ↔ Hits k (X · ω) ∧ hitTime k (X · ω) ≤ t := fun t ω => by
    by_cases hω : Hits k (X · ω)
    · rw [hτhit ω hω, ENNReal.coe_le_coe]
      simp [hω]
    · have : τ ω = ∞ := crossingTime_of_not_hits hω
      simp [this, hω]
  have hpol : IsPolicy h.info τ (bestChoice X τ) := fun t => by
    constructor
    · have e : {ω | τ ω ≤ t} = {ω | Hits k (X · ω)} ∩ {ω | hitTime k (X · ω) ≤ t} :=
        Set.ext fun ω => hτle t ω
      rw [e]
      exact hX.measurableSet_stop hv hL hc t
    · have hB : MeasurableSet {p : ℝ≥0 × ℝ | 0 ≤ p.2} :=
        measurableSet_le measurable_const measurable_snd
      have h1 := measurableSet_hit_event (c := k) hX.1 hX.2.1
        (fun ω => isClosed_stopLevel_hit hv hL hc (hX.2.1 ω))
        (measurableSet_exists_stopLevel_hit hv hL hc hX.1 hX.2.1) hB t
      convert! h1 using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hτle, bestChoice, decide_eq_true_eq]
      constructor
      · rintro ⟨h2, h3, h4⟩
        rw [hτhit ω h3, ENNReal.toNNReal_coe] at h2
        exact ⟨⟨h3, h2⟩, h4⟩
      · rintro ⟨⟨h3, h2⟩, h4⟩
        rw [hτhit ω h3, ENNReal.toNNReal_coe]
        exact ⟨h2, h3, h4⟩
  have hfin : ∀ᵐ ω ∂P, τ ω ≠ ∞ := by
    filter_upwards [hhit] with ω hω
    rw [hτhit ω hω]
    exact ENNReal.coe_ne_top
  have hlint : ∫⁻ ω, τ ω ∂P = ENNReal.ofReal (∫ ω, (hitTime k (X · ω) : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hhit] with ω hω
    rw [hτhit ω hω, ENNReal.ofReal_coe_nnreal]
  have hne : ∫⁻ ω, τ ω ∂P ≠ ∞ := by
    rw [hlint]
    exact ENNReal.ofReal_ne_top
  refine ⟨hpol, hfin, hne, fun τ' χ' hp' => ?_⟩
  by_cases ht : ∫⁻ ω, τ' ω ∂P = ∞
  · unfold policyValue
    rw [ht, ENNReal.mul_top (by simpa using hc)]
    simp
  · rw [policyValue_of_ne_top hc _ ht, policyValue_of_ne_top hc _ hne, EReal.coe_le_coe_iff]
    have hτ'm : Measurable τ' := by
      refine measurable_of_Iic fun a => ?_
      induction a with
      | top => simp
      | coe a => exact h.info.le a _ (hp' a).1
    have hfin' : ∀ᵐ ω ∂P, τ' ω ≠ ∞ := by
      filter_upwards [ae_lt_top hτ'm ht] with ω hω using hω.ne
    have h1 := (h.integral_choice hp' hfin').1
    have h2 := (h.integral_choice hpol hfin).2 (Eventually.of_forall fun ω => by
      simp only [bestChoice, decide_eq_true_eq]
      rfl)
    have hE : ∀ t : ℝ≥0, MeasurableSet[h.info t]
        ({ω | τ' ω ≠ ∞} ∩ {ω | (τ' ω).toNNReal ≤ t}) := fun t => by
      convert! (hp' t).1 using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h3, h4⟩
        rw [← ENNReal.coe_toNNReal h3]
        exact ENNReal.coe_le_coe.2 h4
      · intro h3
        have h4 : τ' ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h3
        rw [← ENNReal.coe_toNNReal h4] at h3
        exact ⟨h4, ENNReal.coe_le_coe.1 h3⟩
    have h3 := hopt _ (fun ω => (τ' ω).toNNReal) hE hfin'
      (integrable_toReal_of_lintegral_ne_top hτ'm.aemeasurable ht)
    have h4 : ∫ ω, ((τ' ω).toNNReal : ℝ) ∂P = (∫⁻ ω, τ' ω ∂P).toReal :=
      integral_toReal hτ'm.aemeasurable (ae_lt_top hτ'm ht)
    have h5 : (∫⁻ ω, τ ω ∂P).toReal = ∫ ω, (hitTime k (X · ω) : ℝ) ∂P := by
      rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun ω => NNReal.coe_nonneg _)]
    have h6 : ∫ ω, |X (τ ω).toNNReal ω| / 2 ∂P
        = ∫ ω, |X (hitTime k (X · ω)) ω| / 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hhit] with ω hω
      rw [hτhit ω hω, ENNReal.toNNReal_coe]
    rw [h4] at h3
    rw [h5]
    change _ = _ + ∫ ω, |X (τ ω).toNNReal ω| / 2 ∂P at h2
    rw [h6] at h2
    linarith

/-- The net signal `M t = M ℓ t - M r t` (Strzalecki, p. 130). -/
def netSignal (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  signal S B σ true t ω - signal S B σ false t ω

/-- **Proposition 9.10** (Strzalecki, p. 130; Fudenberg, Strack and Strzalecki, 2018). For all
`σ₀, σ, c > 0` there is a decreasing function `k ≥ 0` such that in every Chernoff model with these
parameters it is optimal to stop at `τ* = inf {t ≥ 0 : |μ t| ≥ k t}`, where `μ t` is the posterior
mean difference, and to choose the option with the higher posterior mean: no policy has a higher
value, and `τ*` is finite almost surely, with a finite mean. Moreover, there is a function `b` such
that `τ* = inf {t ≥ 0 : |M t| ≥ b t}` for the net signal `M` whenever the prior means are equal. -/
theorem proposition_9_10 {σ₀ σ : ℝ≥0} (h0 : 0 < σ₀) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ k b : ℝ≥0 → ℝ, Antitone k ∧ (∀ t, 0 ≤ k t) ∧
      ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {μ₀ : Bool → ℝ} {S : Bool → Ω → ℝ}
        {B : Bool → ℝ≥0 → Ω → ℝ} (h : IsChernoffModel μ₀ σ₀ σ S B P),
        let X := postDiff μ₀ σ₀ σ S B
        let τ := fun ω => crossingTime k (X · ω)
        IsPolicy h.info τ (bestChoice X τ) ∧ (∀ᵐ ω ∂P, τ ω ≠ ∞) ∧ ∫⁻ ω, τ ω ∂P ≠ ∞ ∧
        (∀ τ' χ', IsPolicy h.info τ' χ' →
          policyValue S c τ' χ' P ≤ policyValue S c τ (bestChoice X τ) P) ∧
        (μ₀ true = μ₀ false → τ = fun ω => crossingTime b (netSignal S B σ · ω)) := by
  have hv := isLearningCurve_diffVar (σ₀ := σ₀) hσ
  have hL : 0 < 2 * σ₀ ^ 4 / σ ^ 2 := by positivity
  refine ⟨chernoffBoundary σ₀ σ c, fun t => chernoffBoundary σ₀ σ c t * (σ ^ 2 / postVar σ₀ σ t),
    antitone_stopLevel hv hL hc, stopLevel_nonneg _ _, ?_⟩
  intro Ω mΩ P μ₀ S B h X τ
  obtain ⟨h1, h2, h3, h4⟩ := chernoff_optimal h hc
  refine ⟨h1, h2, h3, h4, fun hμ => funext fun ω => ?_⟩
  have hp : ∀ t, (0 : ℝ) < postVar σ₀ σ t := fun t => by
    have : 0 < postVar σ₀ σ t := by unfold postVar; positivity
    exact this
  have hs : (0 : ℝ) < σ := hσ
  have e : ∀ t, X t ω = netSignal S B σ t ω * (postVar σ₀ σ t / σ ^ 2) := fun t => by
    simp only [X, postDiff, postMean, netSignal, hμ]
    ring
  have e2 : ∀ t, chernoffBoundary σ₀ σ c t ≤ |X t ω|
      ↔ chernoffBoundary σ₀ σ c t * (σ ^ 2 / postVar σ₀ σ t) ≤ |netSignal S B σ t ω| := fun t => by
    have h5 := hp t
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (postVar σ₀ σ t : ℝ) / σ ^ 2),
      ← div_le_iff₀ (by positivity), div_div_eq_mul_div, mul_div_assoc]
  simp only [τ, crossingTime, e2]

/-! ## Regret -/

/-- **The expected regret of a policy** (Strzalecki, footnote 15): the expected difference between
the higher true utility and the true utility of the choice, plus the expected cost. -/
noncomputable def policyRegret (S : Bool → Ω → ℝ) (c : ℝ) (τ : Ω → ℝ≥0∞) (χ : Ω → Bool)
    (P : Measure Ω) : EReal :=
  ((∫ ω, max (S true ω) (S false ω) ∂P - ∫ ω, S (χ ω) ω ∂P : ℝ) : EReal)
    + ((ENNReal.ofReal c * ∫⁻ ω, τ ω ∂P : ℝ≥0∞) : EReal)

/-- **Chernoff's formulation is equivalent** (Strzalecki, footnote 15): one policy has a higher
value than another if and only if it has a lower expected regret. -/
theorem claim_9_6_regret (S : Bool → Ω → ℝ) (c : ℝ) (τ τ' : Ω → ℝ≥0∞) (χ χ' : Ω → Bool)
    (P : Measure Ω) : policyValue S c τ' χ' P ≤ policyValue S c τ χ P
      ↔ policyRegret S c τ χ P ≤ policyRegret S c τ' χ' P := by
  unfold policyValue policyRegret
  generalize ENNReal.ofReal c * ∫⁻ ω, τ ω ∂P = C
  generalize ENNReal.ofReal c * ∫⁻ ω, τ' ω ∂P = C'
  generalize ∫ ω, max (S true ω) (S false ω) ∂P = M
  generalize ∫ ω, S (χ ω) ω ∂P = a
  generalize ∫ ω, S (χ' ω) ω ∂P = a'
  have t1 : ∀ r : ℝ, (r : EReal) + ((∞ : ℝ≥0∞) : EReal) = ⊤ := fun r => by
    rw [EReal.coe_ennreal_top, EReal.coe_add_top]
  have t2 : ∀ r : ℝ, (r : EReal) - ((∞ : ℝ≥0∞) : EReal) = ⊥ := fun r => by simp
  have t3 : ∀ C : ℝ≥0, ((C : ℝ≥0∞) : EReal) = ((C : ℝ) : EReal) := fun _ => rfl
  induction C with
  | top =>
    rw [t1, t2, le_bot_iff, top_le_iff]
    induction C' with
    | top => rw [t1, t2]; simp only
    | coe C' =>
      rw [t3, ← EReal.coe_sub, ← EReal.coe_add]
      exact ⟨fun h => absurd h (EReal.coe_ne_bot _), fun h => absurd h (EReal.coe_ne_top _)⟩
  | coe C =>
    induction C' with
    | top =>
      rw [t1, t2]
      exact ⟨fun _ => le_top, fun _ => bot_le⟩
    | coe C' =>
      rw [t3, t3, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The value function of the two-state stopping problem

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126): the deterministic part of the
proof of Theorem 9.5 and of its extension to arbitrary i.i.d. messages.

There are two states and the messages have densities `dl` and `dr` with respect to a common
reference law. Instead of the belief `p` we use a pair `(x, y)` of nonnegative weights of the two
states; the belief is `x / (x + y)`. In these coordinates Bayes' rule is multiplication by the
densities, and value functions are positively homogeneous and subadditive. The value function is the
increasing limit of the value functions with a finite horizon. It satisfies the Bellman equation,
and the set where stopping is optimal is given by two constant thresholds on the ratio of the
weights.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory Filter Topology

variable {M : Type*} [MeasurableSpace M]

/-- Two message laws given by their densities with respect to a common reference probability. -/
structure SignalPair (M : Type*) [MeasurableSpace M] where
  /-- the reference law of a message -/
  ref : Measure M
  prob : IsProbabilityMeasure ref
  /-- the density of a message in the first state -/
  dl : M → ℝ
  /-- the density of a message in the second state -/
  dr : M → ℝ
  dl_meas : Measurable dl
  dr_meas : Measurable dr
  dl_nonneg : ∀ m, 0 ≤ dl m
  dr_nonneg : ∀ m, 0 ≤ dr m
  dl_int : Integrable dl ref
  dr_int : Integrable dr ref
  dl_one : ∫ m, dl m ∂ref = 1
  dr_one : ∫ m, dr m ∂ref = 1

/-- The expected value after one more message, in the coordinates `(x, y)`. -/
noncomputable def contOp (S : SignalPair M) (W : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ m, W (x * S.dl m) (y * S.dr m) ∂S.ref

/-- The value of the stopping problem with at most `n` further messages, each at cost `γ`. -/
noncomputable def valueIter (S : SignalPair M) (γ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x y => max x y
  | n + 1 => fun x y => max (max x y) (contOp S (valueIter S γ n) x y - γ * (x + y))

/-- The value function of the stopping problem: the supremum over all finite horizons. -/
noncomputable def valueFn (S : SignalPair M) (γ : ℝ) (x y : ℝ) : ℝ := ⨆ n, valueIter S γ n x y

/-- The properties shared by all value functions: measurable, between the value of stopping and the
value of full information, subadditive and positively homogeneous on nonnegative weights. -/
structure IsConeValue (W : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry W)
  lower : ∀ x y, 0 ≤ x → 0 ≤ y → max x y ≤ W x y
  upper : ∀ x y, 0 ≤ x → 0 ≤ y → W x y ≤ x + y
  sub : ∀ x y x' y', 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' → W (x + x') (y + y') ≤ W x y + W x' y'
  homog : ∀ c x y, 0 ≤ c → 0 ≤ x → 0 ≤ y → W (c * x) (c * y) = c * W x y

/-- The value of stopping at once has the properties of a value function. -/
theorem isConeValue_max : IsConeValue (fun x y => max x y) where
  meas := measurable_fst.max measurable_snd
  lower _ _ _ _ := le_rfl
  upper x y hx hy := max_le (by linarith) (by linarith)
  sub x y x' y' _ _ _ _ := max_le
    (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))
  homog c x y hc _ _ := (mul_max_of_nonneg x y hc).symm

theorem cone_nonneg {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ W x y := (hx.trans (le_max_left x y)).trans (hW.lower x y hx hy)

theorem cone_left {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {x : ℝ} (hx : 0 ≤ x) : W x 0 = x :=
  le_antisymm (by simpa using hW.upper x 0 hx le_rfl)
    ((le_max_left x 0).trans (hW.lower x 0 hx le_rfl))

theorem cone_right {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {y : ℝ} (hy : 0 ≤ y) : W 0 y = y :=
  le_antisymm (by simpa using hW.upper 0 y le_rfl hy)
    ((le_max_right 0 y).trans (hW.lower 0 y le_rfl hy))

theorem cone_measurable_comp (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) (x y : ℝ) :
    Measurable (fun m => W (x * S.dl m) (y * S.dr m)) :=
  hW.meas.comp ((S.dl_meas.const_mul x).prodMk (S.dr_meas.const_mul y))

theorem cone_dom_integrable (S : SignalPair M) (x y : ℝ) :
    Integrable (fun m => x * S.dl m + y * S.dr m) S.ref :=
  (S.dl_int.const_mul x).add (S.dr_int.const_mul y)

theorem cone_dom_integral (S : SignalPair M) (x y : ℝ) :
    ∫ m, (x * S.dl m + y * S.dr m) ∂S.ref = x + y := by
  rw [integral_add (S.dl_int.const_mul x) (S.dr_int.const_mul y), integral_const_mul,
    integral_const_mul, S.dl_one, S.dr_one, mul_one, mul_one]

theorem cone_integrable (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Integrable (fun m => W (x * S.dl m) (y * S.dr m)) S.ref := by
  refine (cone_dom_integrable S x y).mono' (cone_measurable_comp S hW x y).aestronglyMeasurable
    (ae_of_all _ fun m => ?_)
  have h1 := mul_nonneg hx (S.dl_nonneg m)
  have h2 := mul_nonneg hy (S.dr_nonneg m)
  rw [Real.norm_of_nonneg (cone_nonneg hW h1 h2)]
  exact hW.upper _ _ h1 h2

/-- One more message keeps the properties of a value function. -/
theorem contOp_isConeValue (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) :
    IsConeValue (contOp S W) where
  meas := by
    have := S.prob
    have h : Measurable (fun q : (ℝ × ℝ) × M => W (q.1.1 * S.dl q.2) (q.1.2 * S.dr q.2)) :=
      hW.meas.comp (((measurable_fst.comp measurable_fst).mul
        (S.dl_meas.comp measurable_snd)).prodMk ((measurable_snd.comp measurable_fst).mul
        (S.dr_meas.comp measurable_snd)))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  lower x y hx hy := by
    have hi := cone_integrable S hW hx hy
    refine max_le ?_ ?_
    · calc x = ∫ m, x * S.dl m ∂S.ref := by rw [integral_const_mul, S.dl_one, mul_one]
        _ ≤ _ := integral_mono (S.dl_int.const_mul x) hi fun m =>
          (le_max_left _ _).trans (hW.lower _ _ (mul_nonneg hx (S.dl_nonneg m))
            (mul_nonneg hy (S.dr_nonneg m)))
    · calc y = ∫ m, y * S.dr m ∂S.ref := by rw [integral_const_mul, S.dr_one, mul_one]
        _ ≤ _ := integral_mono (S.dr_int.const_mul y) hi fun m =>
          (le_max_right _ _).trans (hW.lower _ _ (mul_nonneg hx (S.dl_nonneg m))
            (mul_nonneg hy (S.dr_nonneg m)))
  upper x y hx hy := by
    rw [← cone_dom_integral S x y]
    exact integral_mono (cone_integrable S hW hx hy) (cone_dom_integrable S x y) fun m =>
      hW.upper _ _ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))
  sub x y x' y' hx hy hx' hy' := by
    unfold contOp
    rw [← integral_add (cone_integrable S hW hx hy) (cone_integrable S hW hx' hy')]
    refine integral_mono (cone_integrable S hW (add_nonneg hx hx') (add_nonneg hy hy'))
      ((cone_integrable S hW hx hy).add (cone_integrable S hW hx' hy')) fun m => ?_
    have := hW.sub _ _ _ _ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))
      (mul_nonneg hx' (S.dl_nonneg m)) (mul_nonneg hy' (S.dr_nonneg m))
    simpa only [add_mul] using this
  homog c x y hc hx hy := by
    unfold contOp
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun m => ?_)
    have := hW.homog c _ _ hc (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))
    simpa only [mul_assoc] using this

theorem contOp_mono (S : SignalPair M) {W W' : ℝ → ℝ → ℝ} (hW : IsConeValue W)
    (hW' : IsConeValue W') (h : ∀ x y, 0 ≤ x → 0 ≤ y → W x y ≤ W' x y) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : contOp S W x y ≤ contOp S W' x y :=
  integral_mono (cone_integrable S hW hx hy) (cone_integrable S hW' hx hy) fun m =>
    h _ _ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))

/-- Every value function with a finite horizon has the properties of a value function. -/
theorem valueIter_isConeValue (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    IsConeValue (valueIter S γ n) := by
  induction n with
  | zero => exact isConeValue_max
  | succ n ih =>
    have hT := contOp_isConeValue S ih
    refine ⟨?_, fun x y _ _ => le_max_left _ _, fun x y hx hy => ?_,
      fun x y x' y' hx hy hx' hy' => ?_, fun c x y hc hx hy => ?_⟩
    · exact (measurable_fst.max measurable_snd).max
        (hT.meas.sub ((measurable_fst.add measurable_snd).const_mul γ))
    · refine max_le (isConeValue_max.upper x y hx hy) ?_
      have := hT.upper x y hx hy
      have := mul_nonneg hγ (add_nonneg hx hy)
      linarith
    · refine max_le ((isConeValue_max.sub x y x' y' hx hy hx' hy').trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
      have h := hT.sub x y x' y' hx hy hx' hy'
      have h1 := le_max_right (max x y) (contOp S (valueIter S γ n) x y - γ * (x + y))
      have h2 := le_max_right (max x' y') (contOp S (valueIter S γ n) x' y' - γ * (x' + y'))
      simp only [valueIter]
      linarith
    · simp only [valueIter]
      rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, hT.homog c x y hc hx hy]
      congr 1
      ring

theorem valueIter_le_succ (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    ∀ x y, 0 ≤ x → 0 ≤ y → valueIter S γ n x y ≤ valueIter S γ (n + 1) x y := by
  induction n with
  | zero => exact fun x y _ _ => le_max_left _ _
  | succ n ih =>
    intro x y hx hy
    exact max_le_max le_rfl (sub_le_sub_right (contOp_mono S (valueIter_isConeValue S hγ n)
      (valueIter_isConeValue S hγ (n + 1)) ih hx hy) _)

theorem valueIter_monotone (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Monotone fun n => valueIter S γ n x y :=
  monotone_nat_of_le_succ fun n => valueIter_le_succ S hγ n x y hx hy

theorem valueIter_bddAbove (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : BddAbove (Set.range fun n => valueIter S γ n x y) :=
  ⟨x + y, by rintro _ ⟨n, rfl⟩; exact (valueIter_isConeValue S hγ n).upper x y hx hy⟩

/-- The values with a finite horizon converge to the value function. -/
theorem valueIter_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Tendsto (fun n => valueIter S γ n x y) atTop (𝓝 (valueFn S γ x y)) :=
  tendsto_atTop_ciSup (valueIter_monotone S hγ hx hy) (valueIter_bddAbove S hγ hx hy)

/-- The value function has the properties of a value function. -/
theorem valueFn_isConeValue (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsConeValue (valueFn S γ) where
  meas := by
    have h : Function.uncurry (valueFn S γ) =
        fun q : ℝ × ℝ => ⨆ n, Function.uncurry (valueIter S γ n) q := rfl
    rw [h]
    exact Measurable.iSup fun n => (valueIter_isConeValue S hγ n).meas
  lower x y hx hy := le_ciSup (valueIter_bddAbove S hγ hx hy) 0
  upper x y hx hy := ciSup_le fun n => (valueIter_isConeValue S hγ n).upper x y hx hy
  sub x y x' y' hx hy hx' hy' := ciSup_le fun n =>
    ((valueIter_isConeValue S hγ n).sub x y x' y' hx hy hx' hy').trans
      (add_le_add (le_ciSup (valueIter_bddAbove S hγ hx hy) n)
        (le_ciSup (valueIter_bddAbove S hγ hx' hy') n))
  homog c x y hc hx hy := by
    unfold valueFn
    rw [Real.mul_iSup_of_nonneg hc]
    exact iSup_congr fun n => (valueIter_isConeValue S hγ n).homog c x y hc hx hy

/-- The Bellman equation: stop, or pay `γ` and look at one more message. -/
theorem valueFn_bellman (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    valueFn S γ x y = max (max x y) (contOp S (valueFn S γ) x y - γ * (x + y)) := by
  have h1 : Tendsto (fun n => valueIter S γ (n + 1) x y) atTop (𝓝 (valueFn S γ x y)) :=
    (valueIter_tendsto S hγ hx hy).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => contOp S (valueIter S γ n) x y) atTop
      (𝓝 (contOp S (valueFn S γ) x y)) := by
    refine tendsto_integral_of_dominated_convergence (fun m => x * S.dl m + y * S.dr m)
      (fun n => (cone_measurable_comp S (valueIter_isConeValue S hγ n) x y).aestronglyMeasurable)
      (cone_dom_integrable S x y) (fun n => ae_of_all _ fun m => ?_) (ae_of_all _ fun m =>
        valueIter_tendsto S hγ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m)))
    have h3 := mul_nonneg hx (S.dl_nonneg m)
    have h4 := mul_nonneg hy (S.dr_nonneg m)
    rw [Real.norm_of_nonneg (cone_nonneg (valueIter_isConeValue S hγ n) h3 h4)]
    exact (valueIter_isConeValue S hγ n).upper _ _ h3 h4
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.max (h2.sub_const _))

/-- The loss from looking at one more message instead of following the optimal rule. -/
noncomputable def waitLoss (S : SignalPair M) (γ : ℝ) (x y : ℝ) : ℝ :=
  valueFn S γ x y - (contOp S (valueFn S γ) x y - γ * (x + y))

theorem waitLoss_nonneg (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ waitLoss S γ x y := by
  have h := valueFn_bellman S hγ hx hy
  have := le_max_right (max x y) (contOp S (valueFn S γ) x y - γ * (x + y))
  unfold waitLoss
  linarith

/-- Where stopping is not optimal, waiting costs nothing. -/
theorem waitLoss_eq_zero (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : max x y < valueFn S γ x y) : waitLoss S γ x y = 0 := by
  have h1 := valueFn_bellman S hγ hx hy
  rcases max_choice (max x y) (contOp S (valueFn S γ) x y - γ * (x + y)) with h2 | h2
  · rw [h2] at h1; exact absurd h1 h.ne'
  · rw [h2] at h1; unfold waitLoss; linarith

/-- Swapping the two states. -/
def SignalPair.swap (S : SignalPair M) : SignalPair M where
  ref := S.ref
  prob := S.prob
  dl := S.dr
  dr := S.dl
  dl_meas := S.dr_meas
  dr_meas := S.dl_meas
  dl_nonneg := S.dr_nonneg
  dr_nonneg := S.dl_nonneg
  dl_int := S.dr_int
  dr_int := S.dl_int
  dl_one := S.dr_one
  dr_one := S.dl_one

theorem valueIter_swap (S : SignalPair M) (γ : ℝ) (n : ℕ) :
    ∀ x y, valueIter S.swap γ n y x = valueIter S γ n x y := by
  induction n with
  | zero => exact fun x y => max_comm _ _
  | succ n ih =>
    intro x y
    have : contOp S.swap (valueIter S.swap γ n) y x = contOp S (valueIter S γ n) x y :=
      integral_congr_ae (ae_of_all _ fun _ => ih _ _)
    simp only [valueIter]
    rw [this, max_comm y x, add_comm y x]

theorem valueFn_swap (S : SignalPair M) (γ x y : ℝ) :
    valueFn S.swap γ y x = valueFn S γ x y := iSup_congr fun n => valueIter_swap S γ n x y

/-- A one-sided threshold: when the first state has the larger weight, stopping is optimal
exactly when the ratio of the weights is at most a constant `c`; and strictly below the
threshold waiting is strictly worse. -/
theorem valueFn_threshold_one_sided (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ γ ⊓ 1 ≤ c ∧
      (∀ x y, 0 < x → 0 ≤ y → y ≤ x → (valueFn S γ x y ≤ x ↔ y ≤ c * x)) ∧
      (∀ x y, 0 < x → 0 ≤ y → y < c * x → 0 < waitLoss S γ x y) := by
  have hV := valueFn_isConeValue S hγ.le
  have hT := contOp_isConeValue S hV
  set A : Set ℝ := {y | 0 < y ∧ y ≤ 1 ∧ valueFn S γ 1 y ≤ 1} with hA
  have hA1 : γ ⊓ 1 ∈ A := by
    have h0 : 0 < γ ⊓ 1 := lt_min hγ one_pos
    have h1 : γ ⊓ 1 ≤ 1 := min_le_right _ _
    have h2 : γ ⊓ 1 ≤ γ := min_le_left _ _
    refine ⟨h0, h1, ?_⟩
    rw [valueFn_bellman S hγ.le zero_le_one h0.le]
    refine max_le (max_le le_rfl h1) ?_
    have := hT.upper 1 (γ ⊓ 1) zero_le_one h0.le
    nlinarith
  have hbdd : BddAbove A := ⟨1, fun y hy => hy.2.1⟩
  set c := sSup A with hc
  have hc0 : γ ⊓ 1 ≤ c := le_csSup hbdd hA1
  have hcpos : 0 < c := lt_of_lt_of_le hA1.1 hc0
  have hc1 : c ≤ 1 := csSup_le ⟨_, hA1⟩ fun y hy => hy.2.1
  have hcA : valueFn S γ 1 c ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hy, hyc⟩ := exists_lt_of_lt_csSup ⟨_, hA1⟩ (sub_lt_self c hε)
    have hyc' : y ≤ c := le_csSup hbdd hy
    have h := hV.sub 1 y 0 (c - y) zero_le_one hy.1.le le_rfl (sub_nonneg.2 hyc')
    rw [cone_right hV (sub_nonneg.2 hyc'), add_zero, add_sub_cancel] at h
    have := hy.2.2
    linarith
  -- a point below the threshold is a mixture of the threshold and of certainty
  have hmix : ∀ W : ℝ → ℝ → ℝ, IsConeValue W → ∀ y, 0 ≤ y → y ≤ c →
      W 1 y ≤ y / c * W 1 c + (1 - y / c) * W 1 0 := by
    intro W hW y hy hyc
    have ht0 : 0 ≤ y / c := div_nonneg hy hcpos.le
    have ht1 : 0 ≤ 1 - y / c := sub_nonneg.2 ((div_le_one hcpos).2 hyc)
    rw [← hW.homog _ _ _ ht0 zero_le_one hcpos.le, ← hW.homog _ _ _ ht1 zero_le_one le_rfl]
    have := hW.sub (y / c * 1) (y / c * c) ((1 - y / c) * 1) ((1 - y / c) * 0)
      (by positivity) (by positivity) (by simpa using ht1) (by simp)
    have e1 : y / c * 1 + (1 - y / c) * 1 = 1 := by ring
    have e2 : y / c * c + (1 - y / c) * 0 = y := by field_simp; ring
    rwa [e1, e2] at this
  have hbelow : ∀ y, 0 ≤ y → y ≤ c → valueFn S γ 1 y ≤ 1 := by
    intro y hy hyc
    have h := hmix _ hV y hy hyc
    rw [cone_left hV zero_le_one] at h
    have ht0 : 0 ≤ y / c := div_nonneg hy hcpos.le
    nlinarith
  have hscale : ∀ x y, 0 < x → 0 ≤ y → valueFn S γ x y = x * valueFn S γ 1 (y / x) := by
    intro x y hx hy
    rw [← hV.homog x 1 (y / x) hx.le zero_le_one (div_nonneg hy hx.le), mul_one,
      mul_div_cancel₀ _ hx.ne']
  refine ⟨c, hcpos, hc1, hc0, fun x y hx hy hyx => ?_, fun x y hx hy hlt => ?_⟩
  · rw [hscale x y hx hy]
    have hyx' : y / x ≤ 1 := (div_le_one hx).2 hyx
    constructor
    · intro h
      have h1 : valueFn S γ 1 (y / x) ≤ 1 := by
        by_contra hcon
        nlinarith
      rcases hy.eq_or_lt with rfl | hy'
      · positivity
      · exact (div_le_iff₀ hx).1 (le_csSup hbdd ⟨div_pos hy' hx, hyx', h1⟩)
    · intro h
      have := hbelow (y / x) (div_nonneg hy hx.le) ((div_le_iff₀ hx).2 h)
      nlinarith
  · have hz0 : 0 ≤ y / x := div_nonneg hy hx.le
    have hzc : y / x < c := (div_lt_iff₀ hx).2 hlt
    have h1 := hmix _ hT (y / x) hz0 hzc.le
    rw [cone_left hT zero_le_one] at h1
    have h2 := waitLoss_nonneg S hγ.le zero_le_one hcpos.le
    have h3 : 1 ≤ valueFn S γ 1 (y / x) :=
      (le_max_left _ _).trans (hV.lower 1 (y / x) zero_le_one hz0)
    have ht0 : 0 ≤ y / x / c := div_nonneg hz0 hcpos.le
    have ht1 : y / x / c < 1 := (div_lt_one hcpos).2 hzc
    have e2 : y / x / c * c = y / x := by field_simp
    have h4 : 0 < waitLoss S γ 1 (y / x) := by
      unfold waitLoss at h2 ⊢
      have h5 : contOp S (valueFn S γ) 1 c ≤ 1 + γ * (1 + c) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 ht0
      have h7 : y / x / c * (1 + γ * (1 + c)) = y / x / c + γ * (y / x / c) + γ * (y / x) := by
        linear_combination γ * e2
      have h8 : 0 < γ * (1 - y / x / c) := mul_pos hγ (by linarith)
      nlinarith
    have h5 : waitLoss S γ x y = x * waitLoss S γ 1 (y / x) := by
      have e : contOp S (valueFn S γ) x y = x * contOp S (valueFn S γ) 1 (y / x) := by
        rw [← hT.homog x 1 (y / x) hx.le zero_le_one hz0, mul_one, mul_div_cancel₀ _ hx.ne']
      unfold waitLoss
      rw [hscale x y hx hy, e]
      field_simp
    rw [h5]
    exact mul_pos hx h4

theorem contOp_swap (S : SignalPair M) (γ x y : ℝ) :
    contOp S.swap (valueFn S.swap γ) y x = contOp S (valueFn S γ) x y :=
  integral_congr_ae (ae_of_all _ fun _ => valueFn_swap S γ _ _)

theorem waitLoss_swap (S : SignalPair M) (γ x y : ℝ) :
    waitLoss S.swap γ y x = waitLoss S γ x y := by
  unfold waitLoss
  rw [valueFn_swap, contOp_swap, add_comm y x]

/-- **Two constant thresholds.** Stopping is optimal exactly when one of the two weights is at most
a constant fraction of the other; and it is strictly better than waiting strictly inside that
region. -/
theorem valueFn_threshold (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c d : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < d ∧ d ≤ 1 ∧ (valueFn S γ 1 1 ≤ 1 ↔ c = 1) ∧
      ((∀ x y, valueFn S γ x y = valueFn S γ y x) → c = d) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 < x + y →
        (valueFn S γ x y ≤ max x y ↔ y ≤ c * x ∨ x ≤ d * y)) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 < x + y → y < c * x ∨ x < d * y → 0 < waitLoss S γ x y) := by
  have hV := valueFn_isConeValue S hγ.le
  obtain ⟨c, hc0, hc1, -, hc, hc'⟩ := valueFn_threshold_one_sided S hγ
  obtain ⟨d, hd0, hd1, -, hd, hd'⟩ := valueFn_threshold_one_sided S.swap hγ
  simp only [valueFn_swap, waitLoss_swap] at hd hd'
  have h11 : valueFn S γ 1 1 ≤ 1 ↔ c = 1 := by
    rw [hc 1 1 one_pos zero_le_one le_rfl, mul_one]
    exact ⟨fun h => le_antisymm hc1 h, fun h => h.ge⟩
  have h11d : valueFn S γ 1 1 ≤ 1 ↔ d = 1 := by
    rw [hd 1 1 one_pos zero_le_one le_rfl, mul_one]
    exact ⟨fun h => le_antisymm hd1 h, fun h => h.ge⟩
  refine ⟨c, d, hc0, hc1, hd0, hd1, h11, fun hs => ?_, fun x y hx hy hxy => ?_,
    fun x y hx hy hxy h => ?_⟩
  · apply le_antisymm
    · have := (hc 1 c one_pos hc0.le hc1).2 (by simp)
      rw [hs] at this
      simpa using (hd 1 c one_pos hc0.le hc1).1 this
    · have := (hd 1 d one_pos hd0.le hd1).2 (by simp)
      rw [← hs] at this
      simpa using (hc 1 d one_pos hd0.le hd1).1 this
  · rcases lt_trichotomy y x with h | h | h
    · have hx' : 0 < x := lt_of_le_of_lt hy h
      rw [max_eq_left h.le, hc x y hx' hy h.le]
      refine ⟨Or.inl, fun h1 => h1.resolve_right fun h2 => ?_⟩
      nlinarith
    · subst h
      have hx' : 0 < y := by linarith
      rw [max_self, hc y y hx' hy le_rfl]
      refine ⟨Or.inl, fun h1 => h1.elim id fun h2 => ?_⟩
      have hd2 : d = 1 := le_antisymm hd1 (by by_contra hcon; nlinarith)
      rw [h11.1 (h11d.2 hd2), one_mul]
    · have hy' : 0 < y := lt_of_le_of_lt hx h
      rw [max_eq_right h.le, hd y x hy' hx h.le]
      refine ⟨Or.inr, fun h1 => h1.resolve_left fun h2 => ?_⟩
      nlinarith
  · rcases h with h | h
    · refine hc' x y ?_ hy h
      by_contra hcon
      have : x = 0 := le_antisymm (not_lt.1 hcon) hx
      subst this; simp only [mul_zero] at h; linarith
    · refine hd' y x ?_ hx h
      by_contra hcon
      have : y = 0 := le_antisymm (not_lt.1 hcon) hy
      subst this; simp only [mul_zero] at h; linarith

/-- With a large cost stopping is optimal even at even odds. -/
theorem valueFn_one_one_large (S : SignalPair M) {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    valueFn S γ 1 1 ≤ 1 := by
  have h0 : 0 ≤ γ := by linarith
  rw [valueFn_bellman S h0 zero_le_one zero_le_one]
  have := (contOp_isConeValue S (valueFn_isConeValue S h0)).upper 1 1 zero_le_one zero_le_one
  exact max_le (by simp) (by linarith)

/-- With a cost smaller than the gain in accuracy from one message, waiting is optimal at even
odds. -/
theorem valueFn_one_one_small (S : SignalPair M) {γ : ℝ} (h0 : 0 ≤ γ)
    (hγ : 2 * γ < ∫ m, max (S.dl m) (S.dr m) ∂S.ref - 1) : 1 < valueFn S γ 1 1 := by
  rw [valueFn_bellman S h0 zero_le_one zero_le_one]
  refine lt_max_of_lt_right ?_
  have hV := valueFn_isConeValue S h0
  have h1 : ∫ m, max (S.dl m) (S.dr m) ∂S.ref ≤ contOp S (valueFn S γ) 1 1 := by
    have := contOp_mono S isConeValue_max hV hV.lower zero_le_one zero_le_one
    simpa only [contOp, one_mul] using this
  linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dynamic learning and stopping times in discrete time

Strzalecki, *Stochastic Choice Theory*, Section 9.2 (pp. 122-124): message histories, stopping
times (Definition 9.3 and footnote 6), conditional expected utility, choice functions and the
optimal stopping problem (9.1).

The sample space is `S × (ℕ → M)`. The coordinate `ω.2 i` is the message that arrives in period
`i + 1`, so the history at time `t` consists of `t` messages and the history at time `0` is empty.
A stopping time may take the value `⊤` (never stop). The stopping times that are compared in (9.1)
stop with probability one.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- The first `t` messages of a sequence of messages. -/
def prefixOf {M : Type*} (t : ℕ) (m : ℕ → M) : Fin t → M := fun i => m i

/-- The message history `M^t` at time `t` (Strzalecki, p. 122). -/
def history {S M : Type*} (t : ℕ) (ω : S × (ℕ → M)) : Fin t → M := prefixOf t ω.2

/-- The restriction of a history of length `t` to its first `s` messages. -/
def shorten {M : Type*} {s t : ℕ} (h : s ≤ t) (m : Fin t → M) : Fin s → M :=
  fun i => m (Fin.castLE h i)

theorem shorten_prefixOf {M : Type*} {s t : ℕ} (h : s ≤ t) (m : ℕ → M) :
    shorten h (prefixOf t m) = prefixOf s m := rfl

/-- A history of positive length extends to a sequence of messages. -/
theorem prefixOf_extends {M : Type*} {t : ℕ} (h : Fin (t + 1) → M) :
    ∃ m : ℕ → M, prefixOf (t + 1) m = h := by
  refine ⟨fun i => if hi : i < t + 1 then h ⟨i, hi⟩ else h 0, ?_⟩
  funext i
  simp only [prefixOf, i.isLt, ↓reduceDIte, Fin.eta]

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]

omit [MeasurableSpace S] in
theorem measurable_prefixOf (t : ℕ) : Measurable (prefixOf (M := M) t) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

theorem measurable_history (t : ℕ) : Measurable (history (S := S) (M := M) t) :=
  (measurable_prefixOf t).comp measurable_snd

theorem measurable_shorten {s t : ℕ} (h : s ≤ t) : Measurable (shorten (M := M) h) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE h i)

/-- The information of the agent: at time `t` they know the first `t` messages. -/
def messageFiltration (S M : Type*) [MeasurableSpace S] [MeasurableSpace M] :
    Filtration ℕ (inferInstance : MeasurableSpace (S × (ℕ → M))) where
  seq t := MeasurableSpace.comap (history t) inferInstance
  mono' s t hst := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨shorten hst ⁻¹' B, measurable_shorten hst hB, rfl⟩
  le' t := (measurable_history t).comap_le

theorem measurableSet_messageFiltration {t : ℕ} {A : Set (S × (ℕ → M))} :
    MeasurableSet[messageFiltration S M t] A ↔
      ∃ B : Set (Fin t → M), MeasurableSet B ∧ history t ⁻¹' B = A := Iff.rfl

theorem measurable_history_filtration (t : ℕ) :
    Measurable[messageFiltration S M t] (history (S := S) (M := M) t) :=
  comap_measurable _

/-- **Definition 9.3** (Strzalecki, p. 123). The map `τ` is the stopping time given by the
collections `Sig t` of message histories after which the agent stops at time `t`. -/
def IsStoppingMap {S M : Type*} (Sig : ∀ t : ℕ, Set (Fin t → M))
    (τ : S × (ℕ → M) → WithTop ℕ) : Prop := ∀ ω, ∀ t : ℕ, τ ω = t ↔ history t ω ∈ Sig t

/-- **Definition 9.3** agrees with the usual notion of a stopping time for the filtration
generated by the messages, if the collections of histories are measurable. -/
theorem definition_9_3 (τ : S × (ℕ → M) → WithTop ℕ) :
    IsStoppingTime (messageFiltration S M) τ ↔
      ∃ Sig : ∀ t : ℕ, Set (Fin t → M), (∀ t, MeasurableSet (Sig t)) ∧ IsStoppingMap Sig τ := by
  constructor
  · intro h
    have h1 : ∀ t : ℕ, ∃ B : Set (Fin t → M), MeasurableSet B ∧
        history t ⁻¹' B = {ω | τ ω = t} := fun t =>
      measurableSet_messageFiltration.1 (h.measurableSet_eq t)
    choose Sig hSig hS using h1
    refine ⟨Sig, hSig, fun ω t => ?_⟩
    have := Set.ext_iff.1 (hS t) ω
    exact this.symm
  · rintro ⟨Sig, hSig, h⟩
    refine isStoppingTime_of_measurableSet_eq fun t => ?_
    refine measurableSet_messageFiltration.2 ⟨Sig t, hSig t, ?_⟩
    ext ω
    exact (h ω t).symm

/-- The histories of length `t` at which the agent has stopped at some time up to `t`; this is the
set `Γ^t` that footnote 6 needs. -/
def stoppedBy {M : Type*} (Sig : ∀ t : ℕ, Set (Fin t → M)) (t : ℕ) : Set (Fin t → M) :=
  {m | ∃ s, ∃ h : s ≤ t, shorten h m ∈ Sig s}

/-- **Footnote 6** (Strzalecki, p. 123), with `Γ^t` the set of histories at which the agent has
stopped at some time up to `t`. The collections `Sig t` define a stopping time exactly when no
history in `Sig (t + 1)` extends a history in `Γ^t`. -/
theorem footnote_6 {S M : Type*} [Nonempty S] (Sig : ∀ t : ℕ, Set (Fin t → M)) :
    (∃ τ : S × (ℕ → M) → WithTop ℕ, IsStoppingMap Sig τ) ↔
      ∀ t, ∀ m ∈ Sig (t + 1), shorten (Nat.le_succ t) m ∉ stoppedBy Sig t := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩ t m hm ⟨s, hs, h⟩
    obtain ⟨m', rfl⟩ := prefixOf_extends m
    obtain ⟨s0⟩ := (inferInstance : Nonempty S)
    have h1 := (hτ (s0, m') (t + 1)).2 hm
    have h2 := (hτ (s0, m') s).2 h
    rw [h1] at h2
    have : t + 1 = s := by exact_mod_cast h2
    omega
  · intro h
    have huniq : ∀ (ω : S × (ℕ → M)) (s t : ℕ), history s ω ∈ Sig s → history t ω ∈ Sig t →
        ¬ s < t := by
      intro ω s t hs ht hst
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hst))
      exact h t _ ht ⟨s, Nat.lt_succ_iff.1 hst, hs⟩
    refine ⟨fun ω => if hω : ∃ t, history t ω ∈ Sig t then ((Nat.find hω : ℕ) : WithTop ℕ) else ⊤,
      fun ω t => ?_⟩
    by_cases hω : ∃ t, history t ω ∈ Sig t
    · simp only [hω, ↓reduceDIte]
      constructor
      · intro h1
        have h2 : Nat.find hω = t := by exact_mod_cast h1
        exact h2 ▸ Nat.find_spec hω
      · intro h1
        have h2 := Nat.find_spec hω
        have h3 := huniq ω _ _ h1 h2
        have h4 := huniq ω _ _ h2 h1
        have : Nat.find hω = t := by omega
        exact_mod_cast this
    · simp only [hω, ↓reduceDIte]
      exact ⟨fun h1 => absurd h1 (by simp), fun h1 => absurd ⟨t, h1⟩ hω⟩

/-- **Footnote 6**, second part. The stopping time stops at a finite time after every sequence of
messages, as in the book where its values are in `T`, exactly when in addition every sequence of
messages has a first part at which the agent stops. -/
theorem footnote_6_finite {S M : Type*} [Nonempty S] (Sig : ∀ t : ℕ, Set (Fin t → M)) :
    (∃ τ : S × (ℕ → M) → ℕ, IsStoppingMap Sig (fun ω => (τ ω : WithTop ℕ))) ↔
      (∀ t, ∀ m ∈ Sig (t + 1), shorten (Nat.le_succ t) m ∉ stoppedBy Sig t) ∧
        ∀ m : ℕ → M, ∃ t, prefixOf t m ∈ Sig t := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨(footnote_6 (S := S) Sig).1 ⟨_, hτ⟩, fun m => ?_⟩
    obtain ⟨s0⟩ := (inferInstance : Nonempty S)
    exact ⟨τ (s0, m), (hτ (s0, m) _).1 rfl⟩
  · rintro ⟨h, h'⟩
    obtain ⟨τ, hτ⟩ := (footnote_6 (S := S) Sig).2 h
    refine ⟨fun ω => (h' ω.2).choose, fun ω t => ?_⟩
    rw [← hτ ω t, (hτ ω _).2 (h' ω.2).choose_spec]

/-- **Footnote 6** with `Γ^t` read as `Σ^t`, the only collection defined in the text, is not enough:
the agent may stop at time 1 and again at time 3. -/
theorem footnote_6_printed_false :
    ∃ Sig : ∀ t : ℕ, Set (Fin t → Unit),
      (∀ t, ∀ m ∈ Sig (t + 1), shorten (Nat.le_succ t) m ∉ Sig t) ∧
        ¬ ∃ τ : Unit × (ℕ → Unit) → WithTop ℕ, IsStoppingMap Sig τ := by
  refine ⟨fun t => {_m | t = 1 ∨ t = 3}, fun t m hm h => ?_, ?_⟩
  · have h1 : t + 1 = 1 ∨ t + 1 = 3 := hm
    have h2 : t = 1 ∨ t = 3 := h
    omega
  · rintro ⟨τ, hτ⟩
    have h1 := (hτ ((), fun _ => ()) 1).2 (Or.inl rfl)
    have h3 := (hτ ((), fun _ => ()) 3).2 (Or.inr rfl)
    rw [h1] at h3
    exact absurd h3 (by decide)

/-- The conditional expected utility `U_t(x)` of option `x` given the history at time `t`
(Strzalecki, p. 123). -/
noncomputable def condUtility {X : Type*} (P : Measure (S × (ℕ → M))) (v : X → S → ℝ) (t : ℕ)
    (x : X) : S × (ℕ → M) → ℝ := P[fun ω => v x ω.1 | messageFiltration S M t]

/-- A choice function (Strzalecki, p. 123): at every time `t` the choice depends only on the
history and maximises the conditional expected utility. Ties are broken in any measurable way. -/
def IsChoiceRule {X : Type*} [MeasurableSpace X] (P : Measure (S × (ℕ → M))) (v : X → S → ℝ)
    (χ : ℕ → S × (ℕ → M) → X) : Prop :=
  ∀ t, Measurable[messageFiltration S M t] (χ t) ∧
    ∀ᵐ ω ∂P, ∀ y, condUtility P v t y ω ≤ condUtility P v t (χ t ω) ω

/-- The stopping times over which the agent optimises: they stop with probability one. -/
def IsAdmissible (P : Measure (S × (ℕ → M))) (τ : S × (ℕ → M) → WithTop ℕ) : Prop :=
  IsStoppingTime (messageFiltration S M) τ ∧ ∀ᵐ ω ∂P, τ ω ≠ ⊤

/-- The expected cost of time `E[c(τ)]` for a nondecreasing cost `c`; it may be infinite. -/
noncomputable def expectedCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℕ → ℝ)
    (τ : Ω → WithTop ℕ) : EReal :=
  (c 0 : EReal) + ((∫⁻ ω, ENNReal.ofReal (c (τ ω).untopA - c 0) ∂P : ℝ≥0∞) : EReal)

/-- The objective of the stopping problem **(9.1)** (Strzalecki, p. 124): expected utility of the
choice made at the stopping time minus the expected cost. The value is `⊥` if the expected cost is
infinite. -/
noncomputable def stoppingObjective {X : Type*} (P : Measure (S × (ℕ → M))) (v : X → S → ℝ)
    (c : ℕ → ℝ) (χ : ℕ → S × (ℕ → M) → X) (τ : S × (ℕ → M) → WithTop ℕ) : EReal :=
  ((∫ ω, condUtility P v (τ ω).untopA (χ (τ ω).untopA ω) ω ∂P : ℝ) : EReal) - expectedCost P c τ

/-- A solution of the stopping problem **(9.1)** (Strzalecki, p. 124). -/
def IsOptimalStopping {X : Type*} (P : Measure (S × (ℕ → M))) (v : X → S → ℝ) (c : ℕ → ℝ)
    (χ : ℕ → S × (ℕ → M) → X) (τ : S × (ℕ → M) → WithTop ℕ) : Prop :=
  IsAdmissible P τ ∧ ∀ τ', IsAdmissible P τ' →
    stoppingObjective P v c χ τ' ≤ stoppingObjective P v c χ τ

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Beliefs in the two-state stopping problem

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126), for arbitrary message laws that
are i.i.d. conditional on the state. The states, and the options that are correct in them, are the
two values of `Bool`: `true` stands for the book's `ℓ` and `false` for `r`.

The joint law of the state and the messages, the posterior belief given by Bayes' rule, the proof
that it is the conditional probability of the state given the history, and the law of motion of the
belief.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M]

/-- The law on histories of length `t` of messages that are i.i.d. with law `μ`. -/
theorem infinitePi_map_prefixOf (μ : Measure M) [IsProbabilityMeasure μ] (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (prefixOf t) = Measure.pi fun _ : Fin t => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_prefixOf t) (MeasurableSet.univ_pi hs)]
  have h : prefixOf t ⁻¹' (Set.univ.pi s) = Set.pi (Finset.range t : Finset ℕ)
      (fun i => if hi : i < t then s ⟨i, hi⟩ else Set.univ) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    refine ⟨fun h i hi => ?_, fun h i => ?_⟩
    · simp only [hi, ↓reduceDIte]
      exact h ⟨i, hi⟩
    · have := h i i.isLt
      simp only [i.isLt, ↓reduceDIte] at this
      exact this
  rw [h, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp only [i.isLt, ↓reduceDIte, Fin.eta]
  · intro i hi
    have hi' : i < t := Finset.mem_range.1 hi
    simpa only [hi', ↓reduceDIte] using hs ⟨i, hi'⟩

/-- A product of laws with densities has the product density. -/
theorem pi_withDensity (ν : Measure M) [IsProbabilityMeasure ν] {f : M → ℝ}
    (h0 : ∀ m, 0 ≤ f m) (hi : Integrable f ν) (t : ℕ) :
    (Measure.pi fun _ : Fin t => ν.withDensity fun m => ENNReal.ofReal (f m)) =
      (Measure.pi fun _ : Fin t => ν).withDensity
        fun h => ENNReal.ofReal (∏ i, f (h i)) := by
  have : IsFiniteMeasure (ν.withDensity fun m => ENNReal.ofReal (f m)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun _ => f) fun i => hi.mono_measure Measure.restrict_le_self)
      (ae_of_all _ fun h => Finset.prod_nonneg fun i _ => h0 _),
    integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg h0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal
    (hi.mono_measure Measure.restrict_le_self) (ae_of_all _ h0)]

/-- The law of a message in the state `s`. -/
noncomputable def messageLaw (S : SignalPair M) (s : Bool) : Measure M :=
  S.ref.withDensity fun m => ENNReal.ofReal (bif s then S.dl m else S.dr m)

theorem isProbabilityMeasure_messageLaw (S : SignalPair M) (s : Bool) :
    IsProbabilityMeasure (messageLaw S s) := by
  constructor
  rw [messageLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  cases s
  · simp only [Bool.cond_false]
    rw [← ofReal_integral_eq_lintegral_ofReal S.dr_int (ae_of_all _ S.dr_nonneg), S.dr_one,
      ENNReal.ofReal_one]
  · simp only [Bool.cond_true]
    rw [← ofReal_integral_eq_lintegral_ofReal S.dl_int (ae_of_all _ S.dl_nonneg), S.dl_one,
      ENNReal.ofReal_one]

/-- The dynamic experiment: in the state `s` the messages are i.i.d. with law `messageLaw S s`. -/
noncomputable def iidExperiment (S : SignalPair M) : Kernel Bool (ℕ → M) :=
  Kernel.ofFunOfCountable fun s => Measure.infinitePi fun _ => messageLaw S s

/-- The prior that gives probability `p` to the state `true`. -/
noncomputable def binaryPrior (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The joint law of the state and the messages. -/
noncomputable def iidLaw (S : SignalPair M) (p : ℝ) : Measure (Bool × (ℕ → M)) :=
  (binaryPrior p) ⊗ₘ (iidExperiment S)

theorem isMarkovKernel_iidExperiment (S : SignalPair M) : IsMarkovKernel (iidExperiment S) :=
  ⟨fun s => by
    have := isProbabilityMeasure_messageLaw S s
    exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => messageLaw S s))⟩

theorem isProbabilityMeasure_binaryPrior {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (binaryPrior p) := by
  constructor
  simp only [binaryPrior, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem isProbabilityMeasure_iidLaw (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (iidLaw S p) := by
  have := isProbabilityMeasure_binaryPrior h0 h1
  have := isMarkovKernel_iidExperiment S
  unfold iidLaw
  infer_instance

/-- Integrals under the joint law are averages over the two states. -/
theorem integral_iidLaw (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {G : Bool × (ℕ → M) → ℝ} (hG : Integrable G (iidLaw S p)) :
    ∫ ω, G ω ∂(iidLaw S p) = p * ∫ m, G (true, m) ∂(iidExperiment S true) +
      (1 - p) * ∫ m, G (false, m) ∂(iidExperiment S false) := by
  have := isProbabilityMeasure_binaryPrior h0 h1
  have := isMarkovKernel_iidExperiment S
  unfold iidLaw at hG ⊢
  rw [Measure.integral_compProd hG, binaryPrior, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - p), smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- The weight of the state `true` after the history `h`: prior times likelihood. -/
noncomputable def weightL (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin t → M) : ℝ :=
  p * ∏ i, S.dl (h i)

/-- The weight of the state `false` after the history `h`: prior times likelihood. -/
noncomputable def weightR (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin t → M) : ℝ :=
  (1 - p) * ∏ i, S.dr (h i)

/-- The posterior probability of the state `true` after the history `h`, by Bayes' rule. -/
noncomputable def posterior (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin t → M) : ℝ :=
  weightL S p h / (weightL S p h + weightR S p h)

theorem weightL_nonneg (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) {t : ℕ} (h : Fin t → M) :
    0 ≤ weightL S p h := mul_nonneg h0 (Finset.prod_nonneg fun _ _ => S.dl_nonneg _)

theorem weightR_nonneg (S : SignalPair M) {p : ℝ} (h1 : p ≤ 1) {t : ℕ} (h : Fin t → M) :
    0 ≤ weightR S p h :=
  mul_nonneg (sub_nonneg.2 h1) (Finset.prod_nonneg fun _ _ => S.dr_nonneg _)

theorem measurable_weightL (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable (weightL S p (t := t)) :=
  (Finset.measurable_prod _ fun i _ => S.dl_meas.comp (measurable_pi_apply i)).const_mul p

theorem measurable_weightR (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable (weightR S p (t := t)) :=
  (Finset.measurable_prod _ fun i _ => S.dr_meas.comp (measurable_pi_apply i)).const_mul (1 - p)

theorem measurable_posterior (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable (posterior S p (t := t)) :=
  (measurable_weightL S p t).div ((measurable_weightL S p t).add (measurable_weightR S p t))

theorem posterior_mem (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ}
    (h : Fin t → M) : 0 ≤ posterior S p h ∧ posterior S p h ≤ 1 :=
  ⟨div_nonneg (weightL_nonneg S h0 h) (add_nonneg (weightL_nonneg S h0 h) (weightR_nonneg S h1 h)),
    div_le_one_of_le₀ (le_add_of_nonneg_right (weightR_nonneg S h1 h))
      (add_nonneg (weightL_nonneg S h0 h) (weightR_nonneg S h1 h))⟩

/-- Before any message the belief is the prior. -/
theorem posterior_zero (S : SignalPair M) (p : ℝ) (h : Fin 0 → M) : posterior S p h = p := by
  simp [posterior, weightL, weightR]

theorem integrable_weightL (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Integrable (weightL S p (t := t)) (Measure.pi fun _ => S.ref) := by
  have := S.prob
  exact (Integrable.fintype_prod (f := fun _ => S.dl) fun _ => S.dl_int).const_mul p

theorem integrable_weightR (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Integrable (weightR S p (t := t)) (Measure.pi fun _ => S.ref) := by
  have := S.prob
  exact (Integrable.fintype_prod (f := fun _ => S.dr) fun _ => S.dr_int).const_mul (1 - p)

/-- The likelihood of a history in the state `s`. -/
noncomputable def likelihood (S : SignalPair M) (s : Bool) {t : ℕ} (h : Fin t → M) : ℝ :=
  ∏ i, bif s then S.dl (h i) else S.dr (h i)

/-- Expectations of functions of the history in the state `s` are integrals against the
likelihood. -/
theorem integral_iidExperiment (S : SignalPair M) (s : Bool) {t : ℕ} {Φ : (Fin t → M) → ℝ}
    (hΦ : Measurable Φ) : ∫ m, Φ (prefixOf t m) ∂(iidExperiment S s) =
      ∫ h, Φ h * likelihood S s h ∂(Measure.pi fun _ => S.ref) := by
  have := S.prob
  have := isProbabilityMeasure_messageLaw S s
  have hf : Measurable fun m => bif s then S.dl m else S.dr m := by
    cases s
    · exact S.dr_meas
    · exact S.dl_meas
  have h0 : ∀ m, 0 ≤ bif s then S.dl m else S.dr m := by
    cases s
    · exact S.dr_nonneg
    · exact S.dl_nonneg
  have hi : Integrable (fun m => bif s then S.dl m else S.dr m) S.ref := by
    cases s
    · exact S.dr_int
    · exact S.dl_int
  have h1 : ∫ m, Φ (prefixOf t m) ∂(iidExperiment S s) =
      ∫ h, Φ h ∂(Measure.pi fun _ : Fin t => messageLaw S s) := by
    rw [← infinitePi_map_prefixOf, integral_map (measurable_prefixOf t).aemeasurable
      hΦ.aestronglyMeasurable]
    rfl
  rw [h1]
  unfold messageLaw
  rw [pi_withDensity S.ref h0 hi t, integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h0 _), mul_comm]
    rfl
  · exact (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).ennreal_ofReal
  · exact ae_of_all _ fun h => ENNReal.ofReal_lt_top

theorem integrable_of_bounded_iidLaw (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {G : Bool × (ℕ → M) → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ ω, |G ω| ≤ C) :
    Integrable G (iidLaw S p) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  exact Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hC)

theorem integrable_mul_weight {t : ℕ} {ν : Measure (Fin t → M)} {Φ w : (Fin t → M) → ℝ}
    (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ h, |Φ h| ≤ C) (hw : Integrable w ν) :
    Integrable (fun h => Φ h * w h) ν :=
  hw.bdd_mul hΦ.aestronglyMeasurable (ae_of_all _ hC)

/-- The change of measure: the joint law of the state and of the history of length `t` has the
weights as its density. -/
theorem integral_state_history (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ}
    {Ψ : Bool → (Fin t → M) → ℝ} (hΨ : ∀ s, Measurable (Ψ s)) {C : ℝ}
    (hC : ∀ s h, |Ψ s h| ≤ C) :
    ∫ ω, Ψ ω.1 (history t ω) ∂(iidLaw S p) =
      ∫ h, (Ψ true h * weightL S p h + Ψ false h * weightR S p h)
        ∂(Measure.pi fun _ => S.ref) := by
  have := S.prob
  have hm : Measurable fun ω : Bool × (ℕ → M) => Ψ ω.1 (history t ω) := by
    have : Measurable (Function.uncurry Ψ) := measurable_from_prod_countable_right hΨ
    exact this.comp (measurable_fst.prodMk (measurable_history t))
  rw [integral_iidLaw S h0 h1 (integrable_of_bounded_iidLaw S h0 h1 hm fun ω => hC _ _)]
  simp only [history]
  rw [integral_iidExperiment S true (hΨ true), integral_iidExperiment S false (hΨ false),
    integral_add (integrable_mul_weight (hΨ true) (hC true) (integrable_weightL S p t))
      (integrable_mul_weight (hΨ false) (hC false) (integrable_weightR S p t)),
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [likelihood, weightL, Bool.cond_true]
    ring
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [likelihood, weightR, Bool.cond_false]
    ring

/-- The change of measure for functions of the history. -/
theorem integral_history (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ}
    {Φ : (Fin t → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ h, |Φ h| ≤ C) :
    ∫ ω, Φ (history t ω) ∂(iidLaw S p) =
      ∫ h, Φ h * (weightL S p h + weightR S p h) ∂(Measure.pi fun _ => S.ref) := by
  rw [integral_state_history S h0 h1 (Ψ := fun _ => Φ) (fun _ => hΦ) (fun _ => hC)]
  simp only [mul_add]

/-- **Bayes' rule** (Strzalecki, p. 125): the conditional probability of the state `true` given
the message history is the posterior. -/
theorem condExp_state_true (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    (iidLaw S p)[fun ω => if ω.1 = true then (1 : ℝ) else 0 | messageFiltration Bool M t]
      =ᵐ[iidLaw S p] fun ω => posterior S p (history t ω) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hs : Measurable fun ω : Bool × (ℕ → M) => if ω.1 = true then (1 : ℝ) else 0 :=
    (measurable_of_countable fun s : Bool => if s = true then (1 : ℝ) else 0).comp measurable_fst
  have hp : Measurable fun ω : Bool × (ℕ → M) => posterior S p (history t ω) :=
    (measurable_posterior S p t).comp (measurable_history t)
  have hpb : ∀ h : Fin t → M, |posterior S p h| ≤ 1 := fun h =>
    abs_le.2 ⟨by linarith [(posterior_mem S h0 h1 h).1], (posterior_mem S h0 h1 h).2⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((messageFiltration Bool M).le t)
    (integrable_of_bounded_iidLaw S h0 h1 hs (C := 1) fun ω => by split_ifs <;> simp)
    (fun s _ _ => (integrable_of_bounded_iidLaw S h0 h1 hp fun ω => hpb _).integrableOn)
    ?_ ?_
  · rintro A hA -
    have hA' := (messageFiltration Bool M).le t A hA
    obtain ⟨B, hB, rfl⟩ := measurableSet_messageFiltration.1 hA
    rw [← integral_indicator hA', ← integral_indicator hA']
    have e1 : ((history t ⁻¹' B).indicator fun ω => posterior S p (history t ω)) =
        fun ω : Bool × (ℕ → M) => (B.indicator (posterior S p)) (history t ω) := rfl
    have e2 : ((history t ⁻¹' B).indicator fun ω => if ω.1 = true then (1 : ℝ) else 0) =
        fun ω : Bool × (ℕ → M) => (fun (s : Bool) => B.indicator
          (fun _ => if s = true then (1 : ℝ) else 0)) ω.1 (history t ω) := rfl
    rw [e1, e2, integral_history S h0 h1 ((measurable_posterior S p t).indicator hB) (C := 1)
      fun h => ?_, integral_state_history S h0 h1 (C := 1)
        (Ψ := fun s => B.indicator fun _ => if s = true then (1 : ℝ) else 0)
        (fun s => measurable_const.indicator hB) fun s h => ?_]
    · refine integral_congr_ae (ae_of_all _ fun h => ?_)
      by_cases hh : h ∈ B
      · simp only [Set.indicator_of_mem hh, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
          add_zero]
        rcases (add_nonneg (weightL_nonneg S h0 h) (weightR_nonneg S h1 h)).eq_or_lt with h2 | h2
        · have h3 := weightL_nonneg S h0 h
          have h4 := weightR_nonneg S h1 h
          rw [← h2, mul_zero]; linarith
        · exact div_mul_cancel₀ _ h2.ne'
      · simp only [Set.indicator_of_notMem hh, zero_mul, add_zero]
    · by_cases hh : h ∈ B
      · rw [Set.indicator_of_mem hh]; split_ifs <;> simp
      · rw [Set.indicator_of_notMem hh]; simp
    · by_cases hh : h ∈ B
      · rw [Set.indicator_of_mem hh]; exact hpb h
      · rw [Set.indicator_of_notMem hh]; simp
  · exact ((measurable_posterior S p t).comp
      (measurable_history_filtration t)).stronglyMeasurable.aestronglyMeasurable

/-- A positively homogeneous function of the belief and of the complementary belief, times the
density of the history, is the function of the weights. -/
theorem homog_posterior (S : SignalPair M) {W : ℝ → ℝ → ℝ}
    (hW : ∀ c x y, 0 ≤ c → 0 ≤ x → 0 ≤ y → W (c * x) (c * y) = c * W x y) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ} (h : Fin t → M) :
    W (posterior S p h) (1 - posterior S p h) * (weightL S p h + weightR S p h) =
      W (weightL S p h) (weightR S p h) := by
  have hl := weightL_nonneg S h0 h
  have hr := weightR_nonneg S h1 h
  have hp := posterior_mem S h0 h1 h
  rcases (add_nonneg hl hr).eq_or_lt with h2 | h2
  · have h3 : weightL S p h = 0 := by linarith
    have h4 : weightR S p h = 0 := by linarith
    have := hW 0 0 0 le_rfl le_rfl le_rfl
    simp only [mul_zero, zero_mul] at this
    rw [h3, h4, this, add_zero, mul_zero]
  · rw [mul_comm, ← hW _ _ _ h2.le hp.1 (sub_nonneg.2 hp.2)]
    unfold posterior
    congr 1 <;> field_simp
    ring

/-- The first `t` entries of a history of length `t + 1`. -/
theorem weightL_succ (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin (t + 1) → M) :
    weightL S p h = weightL S p (shorten (Nat.le_succ t) h) * S.dl (h (Fin.last t)) := by
  unfold weightL
  rw [Fin.prod_univ_castSucc, mul_assoc]
  rfl

theorem weightR_succ (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin (t + 1) → M) :
    weightR S p h = weightR S p (shorten (Nat.le_succ t) h) * S.dr (h (Fin.last t)) := by
  unfold weightR
  rw [Fin.prod_univ_castSucc, mul_assoc]
  rfl

/-- **The law of motion of the belief.** On an event known at time `t`, the expectation of a
function of the belief at time `t + 1` is that of its expected value after one more message. -/
theorem integral_posterior_succ (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ} {B : Set (Fin t → M)} (hB : MeasurableSet B) :
    ∫ ω in history t ⁻¹' B, W (posterior S p (history (t + 1) ω))
        (1 - posterior S p (history (t + 1) ω)) ∂(iidLaw S p) =
      ∫ ω in history t ⁻¹' B, contOp S W (posterior S p (history t ω))
        (1 - posterior S p (history t ω)) ∂(iidLaw S p) := by
  have := S.prob
  have hT := contOp_isConeValue S hW
  have hmeas : ∀ {W : ℝ → ℝ → ℝ}, IsConeValue W → ∀ n : ℕ, Measurable fun h : Fin n → M =>
      W (posterior S p h) (1 - posterior S p h) := fun hW n =>
    hW.meas.comp ((measurable_posterior S p n).prodMk
      (measurable_const.sub (measurable_posterior S p n)))
  have hbd : ∀ {W : ℝ → ℝ → ℝ}, IsConeValue W → ∀ {n : ℕ} (h : Fin n → M),
      |W (posterior S p h) (1 - posterior S p h)| ≤ 1 := by
    intro W hW n h
    have hp := posterior_mem S h0 h1 h
    rw [abs_of_nonneg (cone_nonneg hW hp.1 (sub_nonneg.2 hp.2))]
    simpa using hW.upper _ _ hp.1 (sub_nonneg.2 hp.2)
  have hind : ∀ {n : ℕ} (A : Set (Fin n → M)) {Φ : (Fin n → M) → ℝ}, (∀ h, |Φ h| ≤ 1) →
      ∀ h, |A.indicator Φ h| ≤ 1 := by
    intro n A Φ hΦ h
    by_cases hh : h ∈ A
    · rw [Set.indicator_of_mem hh]; exact hΦ h
    · rw [Set.indicator_of_notMem hh]; simp
  have hA : MeasurableSet (history (S := Bool) t ⁻¹' B) := measurable_history t hB
  rw [← integral_indicator hA, ← integral_indicator hA]
  set B' : Set (Fin (t + 1) → M) := shorten (Nat.le_succ t) ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := measurable_shorten _ hB
  have e1 : ((history t ⁻¹' B).indicator fun ω : Bool × (ℕ → M) =>
      W (posterior S p (history (t + 1) ω)) (1 - posterior S p (history (t + 1) ω))) =
      fun ω => B'.indicator (fun h => W (posterior S p h) (1 - posterior S p h))
        (history (t + 1) ω) := rfl
  have e2 : ((history t ⁻¹' B).indicator fun ω : Bool × (ℕ → M) =>
      contOp S W (posterior S p (history t ω)) (1 - posterior S p (history t ω))) =
      fun ω => B.indicator (fun h => contOp S W (posterior S p h) (1 - posterior S p h))
        (history t ω) := rfl
  rw [e1, e2, integral_history S h0 h1 ((hmeas hW _).indicator hB'm) (hind _ (hbd hW)),
    integral_history S h0 h1 ((hmeas hT _).indicator hB) (hind _ (hbd hT))]
  have key1 : ∀ h : Fin (t + 1) → M,
      B'.indicator (fun h => W (posterior S p h) (1 - posterior S p h)) h *
        (weightL S p h + weightR S p h) =
      (fun q : M × (Fin t → M) => B.indicator (fun h' => W (weightL S p h' * S.dl q.1)
        (weightR S p h' * S.dr q.1)) q.2)
        (MeasurableEquiv.piFinSuccAbove (fun _ => M) (Fin.last t) h) := by
    intro h
    have e3 : (MeasurableEquiv.piFinSuccAbove (fun _ => M) (Fin.last t) h) =
        (h (Fin.last t), shorten (Nat.le_succ t) h) := by
      refine Prod.ext rfl (funext fun i => ?_)
      change h ((Fin.last t).succAbove i) = h (Fin.castSucc i)
      rw [Fin.succAbove_last]
    rw [e3]
    by_cases hh : shorten (Nat.le_succ t) h ∈ B
    · have hh' : h ∈ B' := hh
      simp only [Set.indicator_of_mem hh, Set.indicator_of_mem hh']
      rw [homog_posterior S hW.homog h0 h1, weightL_succ, weightR_succ]
    · have hh' : h ∉ B' := hh
      simp only [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh', zero_mul]
  have key2 : ∀ h : Fin t → M,
      B.indicator (fun h => contOp S W (posterior S p h) (1 - posterior S p h)) h *
        (weightL S p h + weightR S p h) =
      ∫ m, B.indicator (fun h' => W (weightL S p h' * S.dl m) (weightR S p h' * S.dr m)) h
        ∂S.ref := by
    intro h
    by_cases hh : h ∈ B
    · simp only [Set.indicator_of_mem hh]
      rw [homog_posterior S hT.homog h0 h1]
      rfl
    · simp only [Set.indicator_of_notMem hh, zero_mul, integral_zero]
  simp only [key1, key2]
  rw [(measurePreserving_piFinSuccAbove (fun _ => S.ref) (Fin.last t)).integral_comp'
    (f := MeasurableEquiv.piFinSuccAbove (fun _ => M) (Fin.last t))
    (fun q : M × (Fin t → M) => B.indicator (fun h' => W (weightL S p h' * S.dl q.1)
        (weightR S p h' * S.dr q.1)) q.2), integral_prod_symm]
  have hdom : Integrable (fun q : M × (Fin t → M) => S.dl q.1 * weightL S p q.2 +
      S.dr q.1 * weightR S p q.2) (S.ref.prod (Measure.pi fun _ => S.ref)) :=
    (S.dl_int.mul_prod (integrable_weightL S p t)).add
      (S.dr_int.mul_prod (integrable_weightR S p t))
  refine hdom.mono' ?_ (ae_of_all _ fun q => ?_)
  · have h3 : Measurable fun q : M × (Fin t → M) =>
        W (weightL S p q.2 * S.dl q.1) (weightR S p q.2 * S.dr q.1) :=
      hW.meas.comp ((((measurable_weightL S p t).comp measurable_snd).mul
        (S.dl_meas.comp measurable_fst)).prodMk (((measurable_weightR S p t).comp
        measurable_snd).mul (S.dr_meas.comp measurable_fst)))
    exact (h3.indicator (measurable_snd hB)).aestronglyMeasurable
  · have h3 := mul_nonneg (weightL_nonneg S h0 q.2) (S.dl_nonneg q.1)
    have h4 := mul_nonneg (weightR_nonneg S h1 q.2) (S.dr_nonneg q.1)
    by_cases hh : q.2 ∈ B
    · simp only [Set.indicator_of_mem hh]
      rw [Real.norm_of_nonneg (cone_nonneg hW h3 h4)]
      have := hW.upper _ _ h3 h4
      linarith
    · simp only [Set.indicator_of_notMem hh, norm_zero]
      linarith

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal stopping with two states and i.i.d. messages

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126): the proof of Theorem 9.5 for
arbitrary message laws. The option has to match the state, time costs `γ` per period, and the
messages are i.i.d. conditional on the state with any two laws given by densities.

* `netValue_step`: the value function at the stopped belief, net of cost, falls by the
  expected loss from waiting.
* `wald_optimal`: stopping the first time that the value function equals the value of an immediate
  choice is optimal, and its value is the value function at the prior.
* `claim_9_3_constant_boundary`: the optimal rule is given by two thresholds for the belief that
  depend neither on time nor on the prior (p. 126 and footnote 10).
* `claim_9_3_symmetric_boundary`: one threshold for the absolute value of the log odds, if a
  symmetry exchanges the two message laws.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M]

/-- The payoff of the Wald model (Strzalecki, p. 125): one if the choice matches the state. -/
def matchUtility (x s : Bool) : ℝ := if s = x then 1 else 0

/-- The belief at time `t`: the posterior probability of the state `true`. -/
noncomputable def belief (S : SignalPair M) (p : ℝ) (t : ℕ) (ω : Bool × (ℕ → M)) : ℝ :=
  posterior S p (history t ω)

theorem belief_mem (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ)
    (ω : Bool × (ℕ → M)) : 0 ≤ belief S p t ω ∧ belief S p t ω ≤ 1 := posterior_mem S h0 h1 _

theorem belief_zero (S : SignalPair M) (p : ℝ) (ω : Bool × (ℕ → M)) : belief S p 0 ω = p :=
  posterior_zero S p _

theorem measurable_belief_filtration (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable[messageFiltration Bool M t] (belief S p t) :=
  (measurable_posterior S p t).comp (measurable_history_filtration t)

theorem measurable_belief (S : SignalPair M) (p : ℝ) (t : ℕ) : Measurable (belief S p t) :=
  (measurable_posterior S p t).comp (measurable_history t)

/-- The conditional expected utility of `true` is the belief. -/
theorem condUtility_true (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    condUtility (iidLaw S p) matchUtility t true =ᵐ[iidLaw S p] belief S p t :=
  condExp_state_true S h0 h1 t

/-- The conditional expected utility of `false` is one minus the belief. -/
theorem condUtility_false (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    condUtility (iidLaw S p) matchUtility t false =ᵐ[iidLaw S p] fun ω => 1 - belief S p t ω := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hs : Measurable fun ω : Bool × (ℕ → M) => matchUtility true ω.1 :=
    (measurable_of_countable (matchUtility true)).comp measurable_fst
  have hi := integrable_of_bounded_iidLaw S h0 h1 hs (C := 1) fun ω => by
    unfold matchUtility; split_ifs <;> simp
  have e : (fun ω : Bool × (ℕ → M) => matchUtility false ω.1) =
      (fun _ => (1 : ℝ)) - fun ω => matchUtility true ω.1 := by
    ext ω
    rcases ω with ⟨s, m⟩
    cases s <;> simp [matchUtility]
  have h := condExp_sub (integrable_const (1 : ℝ)) hi (messageFiltration Bool M t)
  unfold condUtility
  rw [e]
  filter_upwards [h, condUtility_true S h0 h1 t] with ω h2 h3
  rw [h2, Pi.sub_apply, condExp_const ((messageFiltration Bool M).le t)]
  unfold condUtility at h3
  rw [h3]

/-- The value of an immediate choice at a given belief. -/
noncomputable def stopValue (q : ℝ) : ℝ := max q (1 - q)

/-- Under any choice function the conditional expected utility of the choice is the larger of the
belief and its complement. -/
theorem condUtility_choice (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) :
    ∀ᵐ ω ∂(iidLaw S p), ∀ t,
      condUtility (iidLaw S p) matchUtility t (χ t ω) ω = stopValue (belief S p t ω) := by
  rw [ae_all_iff]
  intro t
  filter_upwards [(hχ t).2, condUtility_true S h0 h1 t, condUtility_false S h0 h1 t] with ω h2 h3 h4
  have h5 := h2 true
  have h6 := h2 false
  unfold stopValue
  cases h : χ t ω
  · rw [h] at h5
    rw [h3, h4] at h5
    rw [h4, max_eq_right h5]
  · rw [h] at h6
    rw [h3, h4] at h6
    rw [h3, max_eq_left h6]

/-- There is a choice function: choose `true` when the belief is at least one half. -/
theorem exists_choiceRule (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ χ : ℕ → Bool × (ℕ → M) → Bool, IsChoiceRule (iidLaw S p) matchUtility χ := by
  classical
  refine ⟨fun t ω => decide (1 / 2 ≤ belief S p t ω), fun t => ⟨?_, ?_⟩⟩
  · refine @measurable_to_bool _ (messageFiltration Bool M t) _ ?_
    have : (fun ω => decide (1 / 2 ≤ belief S p t ω)) ⁻¹' {true} =
        belief S p t ⁻¹' Set.Ici (1 / 2) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_Ici]
    rw [this]
    exact measurable_belief_filtration S p t measurableSet_Ici
  · filter_upwards [condUtility_true S h0 h1 t, condUtility_false S h0 h1 t] with ω h3 h4 y
    by_cases h : 1 / 2 ≤ belief S p t ω
    · simp only [h, decide_true]
      cases y
      · rw [h3, h4]; linarith
      · exact le_rfl
    · simp only [h, decide_false]
      cases y
      · exact le_rfl
      · rw [h3, h4]; linarith

/-- The minimum of `n` and of the stopping time. -/
noncomputable def clock {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) : ℕ → ℕ
  | 0 => 0
  | n + 1 => open Classical in clock τ ω n + if (n : WithTop ℕ) < τ ω then 1 else 0

theorem clock_of_le {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) (n : ℕ) (h : (n : WithTop ℕ) ≤ τ ω) :
    clock τ ω n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (n : WithTop ℕ) < τ ω :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h
    simp only [clock, h1, ↓reduceIte, ih h1.le]

theorem clock_of_ge {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) {k : ℕ} (h : τ ω = k) {n : ℕ}
    (hn : k ≤ n) : clock τ ω n = k := by
  induction n, hn using Nat.le_induction with
  | base => exact clock_of_le τ ω k h.ge
  | succ n hn ih =>
    have h1 : ¬ (n : WithTop ℕ) < τ ω := by
      rw [h, not_lt]; exact_mod_cast hn
    simp only [clock, h1, ↓reduceIte, ih, add_zero]

theorem clock_mono {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) : Monotone (clock τ ω) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem clock_le {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) (n : ℕ) : clock τ ω n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [clock]; split_ifs <;> omega

theorem measurable_clock {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    Measurable fun ω => clock τ ω n := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact (messageFiltration Bool M).le n _ (hτ.measurableSet_gt n)

/-- A function of the belief at a random time is measurable. -/
theorem measurable_at_time {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => F (N ω) ω := by
  have : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact this.comp (hN.prodMk measurable_id)

/-- The value function as a function of the belief. -/
noncomputable def beliefValue (S : SignalPair M) (γ q : ℝ) : ℝ := valueFn S γ q (1 - q)

/-- The loss from waiting as a function of the belief. -/
noncomputable def beliefLoss (S : SignalPair M) (γ q : ℝ) : ℝ := waitLoss S γ q (1 - q)

theorem measurable_beliefValue (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable (beliefValue S γ) :=
  (valueFn_isConeValue S hγ).meas.comp (measurable_id.prodMk (measurable_const.sub measurable_id))

theorem beliefValue_mem (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : stopValue q ≤ beliefValue S γ q ∧ 0 ≤ beliefValue S γ q ∧
      beliefValue S γ q ≤ 1 := by
  have hV := valueFn_isConeValue S hγ
  refine ⟨hV.lower _ _ h0 (sub_nonneg.2 h1), cone_nonneg hV h0 (sub_nonneg.2 h1), ?_⟩
  have := hV.upper _ _ h0 (sub_nonneg.2 h1)
  rwa [add_sub_cancel] at this

theorem measurable_beliefCont (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable fun q => contOp S (valueFn S γ) q (1 - q) :=
  (contOp_isConeValue S (valueFn_isConeValue S hγ)).meas.comp
    (measurable_id.prodMk (measurable_const.sub measurable_id))

theorem beliefCont_mem (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : 0 ≤ contOp S (valueFn S γ) q (1 - q) ∧
      contOp S (valueFn S γ) q (1 - q) ≤ 1 := by
  have hV := contOp_isConeValue S (valueFn_isConeValue S hγ)
  refine ⟨cone_nonneg hV h0 (sub_nonneg.2 h1), ?_⟩
  have := hV.upper _ _ h0 (sub_nonneg.2 h1)
  rwa [add_sub_cancel] at this

theorem beliefLoss_eq (S : SignalPair M) (γ q : ℝ) :
    beliefLoss S γ q = beliefValue S γ q - contOp S (valueFn S γ) q (1 - q) + γ := by
  unfold beliefLoss waitLoss beliefValue
  ring

theorem measurable_beliefLoss (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable (beliefLoss S γ) := by
  have : beliefLoss S γ = fun q => beliefValue S γ q - contOp S (valueFn S γ) q (1 - q) + γ :=
    funext (beliefLoss_eq S γ)
  rw [this]
  exact ((measurable_beliefValue S hγ).sub (measurable_beliefCont S hγ)).add_const γ

theorem beliefLoss_mem (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : 0 ≤ beliefLoss S γ q ∧ beliefLoss S γ q ≤ 1 + γ := by
  refine ⟨waitLoss_nonneg S hγ h0 (sub_nonneg.2 h1), ?_⟩
  rw [beliefLoss_eq]
  have := (beliefValue_mem S hγ h0 h1).2.2
  have := (beliefCont_mem S hγ h0 h1).1
  linarith

/-- The value function at the stopped belief, net of the cost of time up to `n`. -/
noncomputable def waldNetValue (S : SignalPair M) (γ p : ℝ) (τ : Bool × (ℕ → M) → WithTop ℕ)
    (n : ℕ) : ℝ :=
  ∫ ω, (beliefValue S γ (belief S p (clock τ ω n) ω) - γ * clock τ ω n) ∂(iidLaw S p)

theorem netValue_zero (S : SignalPair M) {γ p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (τ : Bool × (ℕ → M) → WithTop ℕ) : waldNetValue S γ p τ 0 = beliefValue S γ p := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  simp only [waldNetValue, clock, belief_zero, Nat.cast_zero, mul_zero, sub_zero]
  simp

theorem integrable_stoppedBelief (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {N : Bool × (ℕ → M) → ℕ} (hN : Measurable N) :
    Integrable (fun ω => beliefValue S γ (belief S p (N ω) ω)) (iidLaw S p) := by
  refine integrable_of_bounded_iidLaw S h0 h1 (measurable_at_time
    (F := fun n ω => beliefValue S γ (belief S p n ω))
    (fun n => (measurable_beliefValue S hγ).comp (measurable_belief S p n)) hN) (C := 1) fun ω => ?_
  have hb := belief_mem S h0 h1 (N ω) ω
  have hv := beliefValue_mem S hγ hb.1 hb.2
  rw [abs_of_nonneg hv.2.1]
  exact hv.2.2

theorem integrable_clock (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    Integrable (fun ω => (clock τ ω n : ℝ)) (iidLaw S p) := by
  refine integrable_of_bounded_iidLaw S h0 h1
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_clock hτ n)) (C := n)
    fun ω => ?_
  rw [Nat.abs_cast]
  exact_mod_cast clock_le τ ω n

theorem measurable_clockCost (γ : ℝ) {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    Measurable fun ω => ENNReal.ofReal (γ * clock τ ω n) :=
  (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_clock hτ n)).const_mul γ).ennreal_ofReal

/-- **One step.** The net value of a stopping rule falls from time `n` to time `n + 1` by the
expected loss from waiting on the event that the agent has not stopped by time `n`. -/
theorem netValue_step (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    waldNetValue S γ p τ (n + 1) = waldNetValue S γ p τ n -
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefLoss S γ (belief S p n ω) ∂(iidLaw S p) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hA := hτ.measurableSet_gt n
  have hA' : MeasurableSet {ω | (n : WithTop ℕ) < τ ω} := (messageFiltration Bool M).le n _ hA
  obtain ⟨B, hB, hBA'⟩ := measurableSet_messageFiltration.1 hA
  have hBA : history n ⁻¹' B = {ω | (n : WithTop ℕ) < τ ω} := hBA'
  have hi : ∀ k, Integrable (fun ω => beliefValue S γ (belief S p (clock τ ω k) ω) -
      γ * clock τ ω k) (iidLaw S p) := fun k =>
    (integrable_stoppedBelief S hγ h0 h1 (measurable_clock hτ k)).sub
      ((integrable_clock S h0 h1 hτ k).const_mul γ)
  have hv : ∀ k, Integrable (fun ω => beliefValue S γ (belief S p k ω)) (iidLaw S p) := fun k =>
    integrable_stoppedBelief S hγ h0 h1 measurable_const
  have hc : Integrable (fun ω => contOp S (valueFn S γ) (belief S p n ω) (1 - belief S p n ω))
      (iidLaw S p) := by
    refine integrable_of_bounded_iidLaw S h0 h1
      ((measurable_beliefCont S hγ).comp (measurable_belief S p n)) (C := 1) fun ω => ?_
    have hb := belief_mem S h0 h1 n ω
    have hv := beliefCont_mem S hγ hb.1 hb.2
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hstep : waldNetValue S γ p τ (n + 1) - waldNetValue S γ p τ n =
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, (beliefValue S γ (belief S p (n + 1) ω) -
        beliefValue S γ (belief S p n ω) - γ) ∂(iidLaw S p) := by
    unfold waldNetValue
    rw [← integral_sub (hi _) (hi _), ← integral_indicator hA']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : (n : WithTop ℕ) < τ ω
    · have h2 : ω ∈ {ω | (n : WithTop ℕ) < τ ω} := h
      simp only [Set.indicator_of_mem h2, clock, h, ↓reduceIte, clock_of_le τ ω n h.le]
      push_cast
      ring
    · have h2 : ω ∉ {ω | (n : WithTop ℕ) < τ ω} := h
      simp only [Set.indicator_of_notMem h2, clock, h, ↓reduceIte, add_zero, sub_self]
  have hK := integral_posterior_succ S (valueFn_isConeValue S hγ) h0 h1 hB
  rw [hBA] at hK
  have hcr := (integrable_const (μ := iidLaw S p) γ).integrableOn
    (s := {ω | (n : WithTop ℕ) < τ ω})
  have e1 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, (beliefValue S γ (belief S p (n + 1) ω) -
        beliefValue S γ (belief S p n ω) - γ) ∂(iidLaw S p) =
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p (n + 1) ω) ∂(iidLaw S p) -
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p n ω) ∂(iidLaw S p) -
      ∫ _ω in {ω | (n : WithTop ℕ) < τ ω}, γ ∂(iidLaw S p) := by
    have h2 : IntegrableOn (fun ω => beliefValue S γ (belief S p (n + 1) ω) -
        beliefValue S γ (belief S p n ω)) {ω | (n : WithTop ℕ) < τ ω} (iidLaw S p) :=
      ((hv _).sub (hv _)).integrableOn
    rw [integral_sub h2 hcr, integral_sub (hv _).integrableOn (hv _).integrableOn]
  have e2 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefLoss S γ (belief S p n ω) ∂(iidLaw S p) =
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p n ω) ∂(iidLaw S p) -
      ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, contOp S (valueFn S γ) (belief S p n ω)
        (1 - belief S p n ω) ∂(iidLaw S p) +
      ∫ _ω in {ω | (n : WithTop ℕ) < τ ω}, γ ∂(iidLaw S p) := by
    simp only [beliefLoss_eq]
    have h2 : IntegrableOn (fun ω => beliefValue S γ (belief S p n ω) - contOp S (valueFn S γ)
        (belief S p n ω) (1 - belief S p n ω)) {ω | (n : WithTop ℕ) < τ ω} (iidLaw S p) :=
      ((hv _).sub hc).integrableOn
    rw [integral_add h2 hcr, integral_sub (hv _).integrableOn hc.integrableOn]
  have e3 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefValue S γ (belief S p (n + 1) ω)
        ∂(iidLaw S p) = ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, contOp S (valueFn S γ)
        (belief S p n ω) (1 - belief S p n ω) ∂(iidLaw S p) := hK
  linarith

theorem loss_nonneg (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (A : Set (Bool × (ℕ → M))) (n : ℕ) :
    0 ≤ ∫ ω in A, beliefLoss S γ (belief S p n ω) ∂(iidLaw S p) :=
  integral_nonneg fun ω => (beliefLoss_mem S hγ (belief_mem S h0 h1 n ω).1
    (belief_mem S h0 h1 n ω).2).1

theorem netValue_antitone (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) : Antitone (waldNetValue S γ p τ) :=
  antitone_nat_of_succ_le fun n => by
    rw [netValue_step S hγ h0 h1 hτ n]
    have := loss_nonneg S hγ h0 h1 {ω | (n : WithTop ℕ) < τ ω} n
    linarith

/-- The expected cost up to time `n` is at most the value of information. -/
theorem netValue_eq (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    waldNetValue S γ p τ n = ∫ ω, beliefValue S γ (belief S p (clock τ ω n) ω) ∂(iidLaw S p) -
      ∫ ω, γ * clock τ ω n ∂(iidLaw S p) :=
  integral_sub (integrable_stoppedBelief S hγ h0 h1 (measurable_clock hτ n))
    ((integrable_clock S h0 h1 hτ n).const_mul γ)

theorem clock_tendsto {Ω : Type*} {τ : Ω → WithTop ℕ} {ω : Ω} (h : τ ω ≠ ⊤) :
    ∀ᶠ n in atTop, clock τ ω n = (τ ω).untopA := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [clock_of_ge τ ω hk.symm hn, ← hk]
  rfl

/-- The cost of a stopping time as an extended nonnegative number. -/
noncomputable def timeCost (P : Measure (Bool × (ℕ → M))) (γ : ℝ)
    (τ : Bool × (ℕ → M) → WithTop ℕ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (γ * (τ ω).untopA) ∂P

theorem expectedCost_linear (P : Measure (Bool × (ℕ → M))) (γ : ℝ)
    (τ : Bool × (ℕ → M) → WithTop ℕ) :
    expectedCost P (fun t => γ * t) τ = (timeCost P γ τ : EReal) := by
  simp [expectedCost, timeCost]

/-- The expected cost up to time `n` converges to the expected cost, finite or not. -/
theorem clockCost_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ}
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p)) atTop
      (𝓝 (timeCost (iidLaw S p) γ τ)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (ae_of_all _ fun ω a b hab => ?_) ?_
  · exact (measurable_clockCost γ hτ.1 n).aemeasurable
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hγ)
    exact_mod_cast clock_mono τ ω hab
  · filter_upwards [hτ.2] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clock_tendsto hω] with n hn
    rw [hn]

theorem clockCost_eq (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsStoppingTime (messageFiltration Bool M) τ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p) =
      ENNReal.ofReal (∫ ω, γ * clock τ ω n ∂(iidLaw S p)) :=
  (ofReal_integral_eq_lintegral_ofReal ((integrable_clock S h0 h1 hτ n).const_mul γ)
    (ae_of_all _ fun _ => mul_nonneg hγ (Nat.cast_nonneg _))).symm

theorem measurable_untopA {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsStoppingTime (messageFiltration Bool M) τ) : Measurable fun ω => (τ ω).untopA := by
  have h : Measurable τ := by
    refine measurable_to_countable' fun k => ?_
    induction k using WithTop.recTopCoe with
    | top =>
      have : τ ⁻¹' {⊤} = ⋂ n : ℕ, {ω | (n : WithTop ℕ) < τ ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
        refine ⟨fun h n => ?_, fun h => ?_⟩
        · change (n : WithTop ℕ) < τ ω
          rw [h]; exact WithTop.coe_lt_top n
        · by_contra hcon
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hcon
          have : (k : WithTop ℕ) < τ ω := h k
          rw [← hk] at this
          exact lt_irrefl _ this
      rw [this]
      exact MeasurableSet.iInter fun n => (messageFiltration Bool M).le n _ (hτ.measurableSet_gt n)
    | coe k => exact (messageFiltration Bool M).le k _ (hτ.measurableSet_eq k)
  exact (measurable_of_countable _).comp h

/-- The expected value at the stopped belief converges to that at the stopping time. -/
theorem stoppedBelief_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ) :
    Tendsto (fun n => ∫ ω, beliefValue S γ (belief S p (clock τ ω n) ω) ∂(iidLaw S p)) atTop
      (𝓝 (∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p))) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_stoppedBelief S hγ h0 h1 (measurable_clock hτ.1 n)).1)
    (integrable_const 1) (fun n => ae_of_all _ fun ω => ?_) ?_
  · have hb := belief_mem S h0 h1 (clock τ ω n) ω
    have hv := beliefValue_mem S hγ hb.1 hb.2
    rw [Real.norm_of_nonneg hv.2.1]
    exact hv.2.2
  · filter_upwards [hτ.2] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clock_tendsto hω] with n hn
    rw [hn]

/-- For a stopping time with finite expected cost the net values converge. -/
theorem netValue_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ)
    (hfin : timeCost (iidLaw S p) γ τ ≠ ⊤) :
    Tendsto (waldNetValue S γ p τ) atTop
      (𝓝 (∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p) -
        (timeCost (iidLaw S p) γ τ).toReal)) := by
  have h2 : Tendsto (fun n => ∫ ω, γ * clock τ ω n ∂(iidLaw S p)) atTop
      (𝓝 (timeCost (iidLaw S p) γ τ).toReal) := by
    have h3 := (ENNReal.tendsto_toReal hfin).comp (clockCost_tendsto S hγ hτ)
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [clockCost_eq S hγ h0 h1 hτ.1 n, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => mul_nonneg hγ (Nat.cast_nonneg _)
  exact ((stoppedBelief_tendsto S hγ h0 h1 hτ).sub h2).congr fun n =>
    (netValue_eq S hγ h0 h1 hτ.1 n).symm

/-- The objective of the stopping problem in terms of the belief. -/
theorem objective_eq (S : SignalPair M) {γ p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ)
    (τ : Bool × (ℕ → M) → WithTop ℕ) :
    stoppingObjective (iidLaw S p) matchUtility (fun t => γ * t) χ τ =
      ((∫ ω, stopValue (belief S p (τ ω).untopA ω) ∂(iidLaw S p) : ℝ) : EReal) -
        (timeCost (iidLaw S p) γ τ : EReal) := by
  unfold stoppingObjective
  rw [expectedCost_linear]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [condUtility_choice S h0 h1 hχ] with ω hω
  exact hω _

theorem integrable_stopValue (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {N : Bool × (ℕ → M) → ℕ} (hN : Measurable N) :
    Integrable (fun ω => stopValue (belief S p (N ω) ω)) (iidLaw S p) := by
  have hm : Measurable stopValue := measurable_id.max (measurable_const.sub measurable_id)
  refine integrable_of_bounded_iidLaw S h0 h1 (measurable_at_time
    (F := fun n ω => stopValue (belief S p n ω))
    (fun n => hm.comp (measurable_belief S p n)) hN) (C := 1) fun ω => ?_
  have hb := belief_mem S h0 h1 (N ω) ω
  unfold stopValue
  rw [abs_of_nonneg (hb.1.trans (le_max_left _ _))]
  exact max_le hb.2 (by linarith)

/-- The first time at which a condition holds; `⊤` if it never holds. -/
noncomputable def firstTime {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) : WithTop ℕ :=
  open Classical in if h : ∃ t, D t ω then ((Nat.find h : ℕ) : WithTop ℕ) else ⊤

/-- `firstTime` is the minimum of the times at which the condition holds. -/
theorem firstTime_eq_iff {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) (t : ℕ) :
    firstTime D ω = t ↔ IsLeast {t | D t ω} t := by
  classical
  unfold firstTime
  constructor
  · intro h
    split_ifs at h with h1
    · have h2 : Nat.find h1 = t := by exact_mod_cast h
      exact ⟨h2 ▸ Nat.find_spec h1, fun s hs => h2 ▸ Nat.find_min' h1 hs⟩
    · exact absurd h (by simp)
  · rintro ⟨h1, h2⟩
    have h3 : ∃ t, D t ω := ⟨t, h1⟩
    simp only [h3, ↓reduceDIte]
    have : Nat.find h3 = t := le_antisymm (Nat.find_min' h3 h1) (h2 (Nat.find_spec h3))
    exact_mod_cast this

theorem lt_firstTime_iff {Ω : Type*} (D : ℕ → Ω → Prop) (ω : Ω) (n : ℕ) :
    (n : WithTop ℕ) < firstTime D ω ↔ ∀ t ≤ n, ¬ D t ω := by
  classical
  unfold firstTime
  split_ifs with h
  · rw [← Nat.lt_find_iff h]
    exact WithTop.coe_lt_coe
  · exact ⟨fun _ t _ ht => h ⟨t, ht⟩, fun _ => WithTop.coe_lt_top n⟩

theorem isStoppingTime_firstTime {D : ℕ → Bool × (ℕ → M) → Prop}
    (hD : ∀ t, MeasurableSet[messageFiltration Bool M t] {ω | D t ω}) :
    IsStoppingTime (messageFiltration Bool M) (firstTime D) := by
  intro n
  have : {ω | firstTime D ω ≤ n} = ⋃ t ∈ Set.Iic n, {ω | D t ω} := by
    ext ω
    have := lt_firstTime_iff D ω n
    simp only [Set.mem_iUnion, Set.mem_Iic]
    change firstTime D ω ≤ n ↔ ∃ t, ∃ _ : t ≤ n, D t ω
    rw [← not_lt, this]
    push Not
    simp only [exists_prop]
  change MeasurableSet[messageFiltration Bool M n] {ω | firstTime D ω ≤ (n : WithTop ℕ)}
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t ht =>
    (messageFiltration Bool M).mono ht _ (hD t)

/-- Stopping is optimal at the belief `q`. -/
def StopRegion (S : SignalPair M) (γ q : ℝ) : Prop := beliefValue S γ q ≤ stopValue q

theorem measurableSet_stopRegion (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ) (t : ℕ) :
    MeasurableSet[messageFiltration Bool M t] {ω | StopRegion S γ (belief S p t ω)} := by
  have hm : Measurable stopValue := measurable_id.max (measurable_const.sub measurable_id)
  have : MeasurableSet {q | StopRegion S γ q} :=
    measurableSet_le (measurable_beliefValue S hγ) hm
  exact measurable_belief_filtration S p t this

/-- The objective of any stopping rule is at most the value function at the prior. -/
theorem objective_le (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ)
    {τ : Bool × (ℕ → M) → WithTop ℕ} (hτ : IsAdmissible (iidLaw S p) τ) :
    stoppingObjective (iidLaw S p) matchUtility (fun t => γ * t) χ τ ≤ (beliefValue S γ p : ℝ) := by
  rw [objective_eq S h0 h1 hχ]
  by_cases hfin : timeCost (iidLaw S p) γ τ = ⊤
  · rw [hfin]
    simp
  · have h2 := (netValue_antitone S hγ h0 h1 hτ.1).le_of_tendsto
      (netValue_tendsto S hγ h0 h1 hτ hfin) 0
    rw [netValue_zero S h0 h1] at h2
    have h3 : ∫ ω, stopValue (belief S p (τ ω).untopA ω) ∂(iidLaw S p) ≤
        ∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p) :=
      integral_mono (integrable_stopValue S h0 h1 (measurable_untopA hτ.1))
        (integrable_stoppedBelief S hγ h0 h1 (measurable_untopA hτ.1)) fun ω =>
          (beliefValue_mem S hγ (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).1
    rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- The time at which the agent first finds stopping optimal. -/
noncomputable def optimalTime (S : SignalPair M) (γ p : ℝ) : Bool × (ℕ → M) → WithTop ℕ :=
  firstTime fun t ω => StopRegion S γ (belief S p t ω)

theorem isStoppingTime_optimalTime (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ) :
    IsStoppingTime (messageFiltration Bool M) (optimalTime S γ p) :=
  isStoppingTime_firstTime (measurableSet_stopRegion S hγ p)

theorem netValue_optimalTime (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (n : ℕ) : waldNetValue S γ p (optimalTime S γ p) n = beliefValue S γ p := by
  have hst := isStoppingTime_optimalTime S hγ p
  induction n with
  | zero => exact netValue_zero S h0 h1 _
  | succ n ih =>
    rw [netValue_step S hγ h0 h1 hst n, ih, sub_eq_self]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
    have h2 := (lt_firstTime_iff _ ω n).1 hω n le_rfl
    have hb := belief_mem S h0 h1 n ω
    exact waitLoss_eq_zero S hγ hb.1 (sub_nonneg.2 hb.2) (not_le.1 h2)

/-- The rule stops with probability one, because its expected cost is bounded. -/
theorem optimalTime_admissible (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) : IsAdmissible (iidLaw S p) (optimalTime S γ p) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hst := isStoppingTime_optimalTime S hγ.le p
  refine ⟨hst, ?_⟩
  set τ := optimalTime S γ p with hτ
  have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p) ≤ 1 := by
    intro n
    rw [clockCost_eq S hγ.le h0 h1 hst n, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := netValue_optimalTime S hγ.le h0 h1 n
    rw [netValue_eq S hγ.le h0 h1 hst n] at h2
    have h3 : ∫ ω, beliefValue S γ (belief S p (clock τ ω n) ω) ∂(iidLaw S p) ≤
        ∫ _ω, (1 : ℝ) ∂(iidLaw S p) :=
      integral_mono (integrable_stoppedBelief S hγ.le h0 h1 (measurable_clock hst n))
        (integrable_const 1) fun ω =>
          (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).2.2
    have h4 := (beliefValue_mem S hγ.le h0 h1).2.1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    linarith
  have hsup : ∫⁻ ω, ⨆ n, ENNReal.ofReal (γ * clock τ ω n) ∂(iidLaw S p) ≤ 1 := by
    rw [lintegral_iSup (measurable_clockCost γ hst) ?_]
    · exact iSup_le hbound
    · intro a b hab ω
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hγ.le)
      exact_mod_cast clock_mono τ ω hab
  have hae := ae_lt_top (μ := iidLaw S p) (Measurable.iSup (measurable_clockCost γ hst))
    (lt_of_le_of_lt hsup ENNReal.one_lt_top).ne
  filter_upwards [hae] with ω hω htop
  refine hω.ne (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / γ)
  refine le_trans ?_ (le_iSup _ n)
  rw [clock_of_le τ ω n (by rw [htop]; exact le_top), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hγ] at hn
  linarith

theorem optimalTime_mem (S : SignalPair M) (γ p : ℝ) {ω : Bool × (ℕ → M)}
    (h : optimalTime S γ p ω ≠ ⊤) :
    StopRegion S γ (belief S p (optimalTime S γ p ω).untopA ω) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
  have h1 := ((firstTime_eq_iff _ ω k).1 hk.symm).1
  rw [← hk]
  exact h1

/-- The value of the optimal rule is the value function at the prior. -/
theorem objective_optimalTime (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {χ : ℕ → Bool × (ℕ → M) → Bool}
    (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) :
    stoppingObjective (iidLaw S p) matchUtility (fun t => γ * t) χ (optimalTime S γ p) =
      (beliefValue S γ p : ℝ) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hτ := optimalTime_admissible S hγ h0 h1
  have hfin : timeCost (iidLaw S p) γ (optimalTime S γ p) ≠ ⊤ := by
    refine (lt_of_le_of_lt (le_of_tendsto' (clockCost_tendsto S hγ.le hτ) (b := 1) fun n => ?_)
      ENNReal.one_lt_top).ne
    rw [clockCost_eq S hγ.le h0 h1 hτ.1 n, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := netValue_optimalTime S hγ.le h0 h1 n
    rw [netValue_eq S hγ.le h0 h1 hτ.1 n] at h2
    have h3 := integral_mono (integrable_stoppedBelief S hγ.le h0 h1 (measurable_clock hτ.1 n))
        (integrable_const (1 : ℝ)) fun ω =>
          (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).2.2
    have h4 := (beliefValue_mem S hγ.le h0 h1).2.1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    linarith
  have h2 := tendsto_nhds_unique (netValue_tendsto S hγ.le h0 h1 hτ hfin)
    (tendsto_const_nhds.congr fun n => (netValue_optimalTime S hγ.le h0 h1 n).symm)
  have h3 : ∫ ω, stopValue (belief S p (optimalTime S γ p ω).untopA ω) ∂(iidLaw S p) =
      ∫ ω, beliefValue S γ (belief S p (optimalTime S γ p ω).untopA ω) ∂(iidLaw S p) := by
    refine integral_congr_ae ?_
    filter_upwards [hτ.2] with ω hω
    exact le_antisymm (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1
      (belief_mem S h0 h1 _ ω).2).1 (optimalTime_mem S γ p hω)
  rw [objective_eq S h0 h1 hχ, h3, ← h2, EReal.coe_sub]
  congr 1
  rw [← EReal.coe_toReal (x := ((timeCost (iidLaw S p) γ (optimalTime S γ p) : ℝ≥0∞) : EReal))
    (by simpa using hfin) (by simp)]
  simp

/-- **Optimality.** Stopping the first time that the value function equals the value of an
immediate choice solves the stopping problem (9.1) with linear cost. -/
theorem wald_optimal (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {χ : ℕ → Bool × (ℕ → M) → Bool} (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) :
    IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ (optimalTime S γ p) :=
  ⟨optimalTime_admissible S hγ h0 h1, fun τ' hτ' => by
    rw [objective_optimalTime S hγ h0 h1 hχ]
    exact objective_le S hγ.le h0 h1 hχ hτ'⟩

/-- **Essential uniqueness.** Any solution of the stopping problem (9.1) stops only where stopping
is optimal, and continues only where waiting costs nothing. -/
theorem wald_optimal_unique (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {χ : ℕ → Bool × (ℕ → M) → Bool}
    (hχ : IsChoiceRule (iidLaw S p) matchUtility χ) {τ : Bool × (ℕ → M) → WithTop ℕ}
    (hτ : IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ τ) :
    ∀ᵐ ω ∂(iidLaw S p), optimalTime S γ p ω ≤ τ ω ∧
      ∀ n : ℕ, (n : WithTop ℕ) < τ ω → beliefLoss S γ (belief S p n ω) = 0 := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hval := hτ.2 _ (optimalTime_admissible S hγ h0 h1)
  rw [objective_optimalTime S hγ h0 h1 hχ, objective_eq S h0 h1 hχ] at hval
  have hfin : timeCost (iidLaw S p) γ τ ≠ ⊤ := by
    intro h
    rw [h] at hval
    simp at hval
  rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hval
  have hanti := netValue_antitone S hγ.le h0 h1 hτ.1.1
  have hlim := netValue_tendsto S hγ.le h0 h1 hτ.1 hfin
  have hle := fun n => hanti.le_of_tendsto hlim n
  have hi1 := integrable_stopValue S h0 h1 (measurable_untopA hτ.1.1)
  have hi2 := integrable_stoppedBelief S hγ.le h0 h1 (measurable_untopA hτ.1.1)
  have hpt : ∀ ω, stopValue (belief S p (τ ω).untopA ω) ≤
      beliefValue S γ (belief S p (τ ω).untopA ω) := fun ω =>
    (beliefValue_mem S hγ.le (belief_mem S h0 h1 _ ω).1 (belief_mem S h0 h1 _ ω).2).1
  have hint := integral_mono hi1 hi2 hpt
  have hz := netValue_zero S (γ := γ) h0 h1 τ
  have hle0 := hle 0
  have hEq : ∫ ω, stopValue (belief S p (τ ω).untopA ω) ∂(iidLaw S p) =
      ∫ ω, beliefValue S γ (belief S p (τ ω).untopA ω) ∂(iidLaw S p) := by linarith
  have hstop := (integral_eq_iff_of_ae_le hi1 hi2 (ae_of_all _ hpt)).1 hEq
  have hconst : ∀ n, waldNetValue S γ p τ n = beliefValue S γ p := fun n => by
    have h2 := hle n
    have h3 := hanti (Nat.zero_le n)
    linarith
  have hloss : ∀ᵐ ω ∂(iidLaw S p), ∀ n : ℕ, (n : WithTop ℕ) < τ ω →
      beliefLoss S γ (belief S p n ω) = 0 := by
    rw [ae_all_iff]
    intro n
    have h2 := netValue_step S hγ.le h0 h1 hτ.1.1 n
    rw [hconst, hconst] at h2
    have h3 : ∫ ω in {ω | (n : WithTop ℕ) < τ ω}, beliefLoss S γ (belief S p n ω)
        ∂(iidLaw S p) = 0 := by linarith
    have hA' := (messageFiltration Bool M).le n _ (hτ.1.1.measurableSet_gt n)
    have hil : Integrable (fun ω => beliefLoss S γ (belief S p n ω)) (iidLaw S p) := by
      refine integrable_of_bounded_iidLaw S h0 h1
        ((measurable_beliefLoss S hγ.le).comp (measurable_belief S p n)) (C := 1 + γ) fun ω => ?_
      have hb := beliefLoss_mem S hγ.le (belief_mem S h0 h1 n ω).1 (belief_mem S h0 h1 n ω).2
      rw [abs_of_nonneg hb.1]
      exact hb.2
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => (beliefLoss_mem S hγ.le
      (belief_mem S h0 h1 n ω).1 (belief_mem S h0 h1 n ω).2).1) hil.integrableOn] at h3
    exact (ae_restrict_iff' hA').1 h3
  filter_upwards [hstop, hloss, hτ.1.2] with ω h2 h3 h4
  refine ⟨?_, h3⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h4
  rw [← hk] at h2 ⊢
  by_contra hcon
  exact (lt_firstTime_iff _ ω k).1 (not_le.1 hcon) k le_rfl (le_of_eq h2.symm)

/-- **Constant boundaries** (Strzalecki, p. 126 and footnote 10). For any two message laws the
stopping problem of the Wald model is solved by stopping the first time that the belief leaves an
interval `(a, b)`. The two boundaries depend neither on time nor on the prior. -/
theorem claim_9_3_constant_boundary (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 / 2 ≤ b ∧ b < 1 ∧
      ∀ p, 0 ≤ p → p ≤ 1 → ∀ χ, IsChoiceRule (iidLaw S p) matchUtility χ →
        IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => belief S p t ω ≤ a ∨ b ≤ belief S p t ω) ∧
        ∀ τ, IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ τ →
          ∀ᵐ ω ∂(iidLaw S p),
            firstTime (fun t ω => belief S p t ω ≤ a ∨ b ≤ belief S p t ω) ω ≤ τ ω ∧
            ∀ n : ℕ, (n : WithTop ℕ) < τ ω → a ≤ belief S p n ω ∧ belief S p n ω ≤ b := by
  obtain ⟨c, d, hc0, hc1, hd0, hd1, -, -, hstop, hloss⟩ := valueFn_threshold S hγ
  have ha : ∀ q : ℝ, q ≤ d / (1 + d) ↔ q ≤ d * (1 - q) := fun q => by
    rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  have hb : ∀ q : ℝ, 1 / (1 + c) ≤ q ↔ 1 - q ≤ c * q := fun q => by
    rw [div_le_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  refine ⟨d / (1 + d), 1 / (1 + c), by positivity, ?_, ?_, ?_, fun p h0 h1 χ hχ => ?_⟩
  · rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  · rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith
  · have hreg : (fun (t : ℕ) (ω : Bool × (ℕ → M)) => belief S p t ω ≤ d / (1 + d) ∨
        1 / (1 + c) ≤ belief S p t ω) = fun t ω => StopRegion S γ (belief S p t ω) := by
      funext t ω
      have hq := belief_mem S h0 h1 t ω
      have := hstop _ _ hq.1 (sub_nonneg.2 hq.2) (by linarith)
      exact propext (((or_congr (ha _) (hb _)).trans or_comm).trans this.symm)
    rw [hreg]
    refine ⟨wald_optimal S hγ h0 h1 hχ, fun τ hτ => ?_⟩
    filter_upwards [wald_optimal_unique S hγ h0 h1 hχ hτ] with ω hω
    refine ⟨hω.1, fun n hn => ?_⟩
    have hq := belief_mem S h0 h1 n ω
    have h3 := mt (hloss _ _ hq.1 (sub_nonneg.2 hq.2) (by linarith))
      (by have := hω.2 n hn; unfold beliefLoss at this; exact this.not_gt)
    rw [not_or, not_lt, not_lt] at h3
    constructor
    · rw [div_le_iff₀ (by linarith)]; linarith [h3.2]
    · rw [le_div_iff₀ (by linarith)]; linarith [h3.1]

/-- A symmetry of the message space that exchanges the two message laws. -/
def IsSymmetricPair (S : SignalPair M) : Prop :=
  ∃ θ : M ≃ᵐ M, MeasurePreserving θ S.ref S.ref ∧ (∀ m, S.dl (θ m) = S.dr m) ∧
    ∀ m, S.dr (θ m) = S.dl m

theorem valueIter_symm {S : SignalPair M} (hS : IsSymmetricPair S) (γ : ℝ) (n : ℕ) :
    ∀ x y, valueIter S γ n x y = valueIter S γ n y x := by
  obtain ⟨θ, hθ, hl, hr⟩ := hS
  induction n with
  | zero => exact fun x y => max_comm _ _
  | succ n ih =>
    intro x y
    have : contOp S (valueIter S γ n) x y = contOp S (valueIter S γ n) y x := by
      unfold contOp
      rw [← hθ.integral_comp' (fun m => valueIter S γ n (x * S.dl m) (y * S.dr m))]
      refine integral_congr_ae (ae_of_all _ fun m => ?_)
      simp only [hl, hr]
      exact ih _ _
    simp only [valueIter]
    rw [this, max_comm x y, add_comm x y]

theorem valueFn_symm {S : SignalPair M} (hS : IsSymmetricPair S) (γ x y : ℝ) :
    valueFn S γ x y = valueFn S γ y x := iSup_congr fun n => valueIter_symm hS γ n x y

/-- The posterior log odds `L_t` of the two states (Strzalecki, (9.2)). -/
noncomputable def logOdds (S : SignalPair M) (p : ℝ) (t : ℕ) (ω : Bool × (ℕ → M)) : ℝ :=
  Real.log (belief S p t ω / (1 - belief S p t ω))

/-- With positive densities and a prior that gives positive probability to both states the belief
is never zero or one. -/
theorem belief_pos {S : SignalPair M} (hl : ∀ m, 0 < S.dl m) (hr : ∀ m, 0 < S.dr m) {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) (t : ℕ) (ω : Bool × (ℕ → M)) :
    0 < belief S p t ω ∧ belief S p t ω < 1 := by
  have hL : 0 < weightL S p (history t ω) := mul_pos h0 (Finset.prod_pos fun i _ => hl _)
  have hR : 0 < weightR S p (history t ω) :=
    mul_pos (sub_pos.2 h1) (Finset.prod_pos fun i _ => hr _)
  exact ⟨div_pos hL (add_pos hL hR), (div_lt_one (add_pos hL hR)).2 (by linarith)⟩

theorem logOdds_ge_iff {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    -Real.log c ≤ Real.log (q / (1 - q)) ↔ 1 - q ≤ c * q := by
  have h1 : 0 < 1 - q := sub_pos.2 hq1
  rw [← Real.log_inv, Real.log_le_log_iff (inv_pos.2 hc) (div_pos hq0 h1), inv_eq_one_div,
    div_le_div_iff₀ hc h1, one_mul, mul_comm q c]

theorem logOdds_neg (q : ℝ) : Real.log ((1 - q) / (1 - (1 - q))) = -Real.log (q / (1 - q)) := by
  rw [sub_sub_cancel, ← Real.log_inv, inv_div]

theorem abs_logOdds_ge_iff {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    -Real.log c ≤ |Real.log (q / (1 - q))| ↔ 1 - q ≤ c * q ∨ q ≤ c * (1 - q) := by
  have h2 := logOdds_ge_iff (sub_pos.2 hq1) (by linarith : 1 - q < 1) hc
  rw [logOdds_neg, sub_sub_cancel] at h2
  rw [le_abs, logOdds_ge_iff hq0 hq1 hc, h2]

/-- **One symmetric boundary.** If a symmetry of the message space exchanges the two message laws
and the densities are positive, stopping the first time that `|L_t| ≥ k` is optimal, for a constant
`k ≥ 0` that does not depend on the prior. It is positive exactly when waiting is strictly optimal
at even odds. Any other solution differs only when the log odds are equal to `k` in absolute
value. -/
theorem claim_9_3_symmetric_boundary {S : SignalPair M} (hS : IsSymmetricPair S)
    (hl : ∀ m, 0 < S.dl m) (hr : ∀ m, 0 < S.dr m) {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℝ, 0 ≤ k ∧ (0 < k ↔ 1 < valueFn S γ 1 1) ∧
      ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (iidLaw S p) matchUtility χ →
        IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => k ≤ |logOdds S p t ω|) ∧
        ∀ τ, IsOptimalStopping (iidLaw S p) matchUtility (fun t => γ * t) χ τ →
          ∀ᵐ ω ∂(iidLaw S p), firstTime (fun t ω => k ≤ |logOdds S p t ω|) ω ≤ τ ω ∧
            ∀ n : ℕ, (n : WithTop ℕ) < τ ω → |logOdds S p n ω| ≤ k := by
  obtain ⟨c, d, hc0, hc1, hd0, hd1, h11, hsym, hstop, hloss⟩ := valueFn_threshold S hγ
  obtain rfl := hsym (valueFn_symm hS γ)
  refine ⟨-Real.log c, by linarith [Real.log_nonpos hc0.le hc1], ?_, fun p h0 h1 χ hχ => ?_⟩
  · rw [neg_pos, Real.log_neg_iff hc0, ← not_le (a := valueFn S γ 1 1), h11]
    exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne hc1 h⟩
  · have hreg : (fun (t : ℕ) (ω : Bool × (ℕ → M)) => -Real.log c ≤ |logOdds S p t ω|) =
        fun t ω => StopRegion S γ (belief S p t ω) := by
      funext t ω
      have hq := belief_pos hl hr h0 h1 t ω
      have := hstop _ _ hq.1.le (sub_nonneg.2 hq.2.le) (by linarith)
      exact propext ((abs_logOdds_ge_iff hq.1 hq.2 hc0).trans this.symm)
    rw [hreg]
    refine ⟨wald_optimal S hγ h0.le h1.le hχ, fun τ hτ => ?_⟩
    filter_upwards [wald_optimal_unique S hγ h0.le h1.le hχ hτ] with ω hω
    refine ⟨hω.1, fun n hn => ?_⟩
    have hq := belief_pos hl hr h0 h1 n ω
    have h3 := mt (hloss _ _ hq.1.le (sub_nonneg.2 hq.2.le) (by linarith))
      (by have := hω.2 n hn; unfold beliefLoss at this; exact this.not_gt)
    rw [not_or, not_lt, not_lt] at h3
    have h4 : 0 < 1 - belief S p n ω := sub_pos.2 hq.2
    unfold logOdds
    rw [abs_le, neg_neg]
    constructor
    · rw [Real.log_le_log_iff hc0 (div_pos hq.1 h4), le_div_iff₀ h4]; exact h3.2
    · rw [← Real.log_inv, Real.log_le_log_iff (div_pos hq.1 h4) (inv_pos.2 hc0), inv_eq_one_div,
        div_le_div_iff₀ h4 hc0]
      linarith [h3.1]

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Normal messages

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (p. 125): the messages of the Wald model. In the
state `ℓ` they are i.i.d. Normal with mean `η` and variance `σ²`, in the state `r` the mean is `-η`.
The two laws have densities with respect to the Normal law with mean zero, so the Wald model is a
case of the two-state model with i.i.d. messages. The module also has the law of the running sum
and the facts about the standard Normal distribution function that the chapter uses.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The variance `σ²` as a nonnegative number. -/
def varOf (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

theorem varOf_ne_zero {σ : ℝ} (hσ : 0 < σ) : varOf σ ≠ 0 := by
  intro h
  have : ((varOf σ : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
  exact (pow_pos hσ 2).ne' this

/-- The density of the Normal law with mean `d` with respect to that with mean zero. -/
noncomputable def shiftDensity (d σ : ℝ) (m : ℝ) : ℝ :=
  Real.exp (d * m / σ ^ 2 - d ^ 2 / (2 * σ ^ 2))

theorem shiftDensity_pos (d σ m : ℝ) : 0 < shiftDensity d σ m := Real.exp_pos _

theorem measurable_shiftDensity (d σ : ℝ) : Measurable (shiftDensity d σ) := by
  unfold shiftDensity
  fun_prop

theorem gaussianReal_eq_withDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianReal d (varOf σ) = (gaussianReal 0 (varOf σ)).withDensity
      fun m => ENNReal.ofReal (shiftDensity d σ m) := by
  have hv := varOf_ne_zero hσ
  rw [gaussianReal_of_var_ne_zero d hv, gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 (varOf σ))
      (measurable_shiftDensity d σ).ennreal_ofReal]
  congr 1
  funext m
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal shiftDensity
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  change -(m - d) ^ 2 / (2 * σ ^ 2) = -(m - 0) ^ 2 / (2 * σ ^ 2) +
    (d * m / σ ^ 2 - d ^ 2 / (2 * σ ^ 2))
  field_simp
  ring

theorem lintegral_shiftDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ m, ENNReal.ofReal (shiftDensity d σ m) ∂(gaussianReal 0 (varOf σ)) = 1 := by
  have h := measure_univ (μ := gaussianReal d (varOf σ))
  rwa [gaussianReal_eq_withDensity d hσ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

theorem integrable_shiftDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (shiftDensity d σ) (gaussianReal 0 (varOf σ)) := by
  refine ⟨(measurable_shiftDensity d σ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun m => (shiftDensity_pos d σ m).le),
    lintegral_shiftDensity d hσ]
  exact ENNReal.one_lt_top

theorem integral_shiftDensity (d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ m, shiftDensity d σ m ∂(gaussianReal 0 (varOf σ)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun m => (shiftDensity_pos d σ m).le)
    (measurable_shiftDensity d σ).aestronglyMeasurable, lintegral_shiftDensity d hσ,
    ENNReal.toReal_one]

/-- The messages of the Wald model (Strzalecki, p. 125). -/
noncomputable def normalPair (η : ℝ) {σ : ℝ} (hσ : 0 < σ) : SignalPair ℝ where
  ref := gaussianReal 0 (varOf σ)
  prob := inferInstance
  dl := shiftDensity η σ
  dr := shiftDensity (-η) σ
  dl_meas := measurable_shiftDensity _ _
  dr_meas := measurable_shiftDensity _ _
  dl_nonneg m := (shiftDensity_pos _ _ m).le
  dr_nonneg m := (shiftDensity_pos _ _ m).le
  dl_int := integrable_shiftDensity _ hσ
  dr_int := integrable_shiftDensity _ hσ
  dl_one := integral_shiftDensity _ hσ
  dr_one := integral_shiftDensity _ hσ

/-- The drift `δ(s)` in the state `s` (Strzalecki, p. 125). -/
def driftOf (η : ℝ) (s : Bool) : ℝ := bif s then η else -η

/-- In the state `s` a message is Normal with mean `δ(s)` and variance `σ²`. -/
theorem messageLaw_normalPair (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : Bool) :
    messageLaw (normalPair η hσ) s = gaussianReal (driftOf η s) (varOf σ) := by
  rw [gaussianReal_eq_withDensity _ hσ]
  cases s <;> rfl

/-- The reflection `m ↦ -m` exchanges the two message laws. -/
theorem isSymmetricPair_normalPair (η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSymmetricPair (normalPair η hσ) := by
  refine ⟨MeasurableEquiv.neg ℝ, ⟨measurable_neg, ?_⟩, fun m => ?_, fun m => ?_⟩
  · change (gaussianReal 0 (varOf σ)).map (fun x => -x) = gaussianReal 0 (varOf σ)
    rw [gaussianReal_map_neg, neg_zero]
  · change shiftDensity η σ (-m) = shiftDensity (-η) σ m
    unfold shiftDensity
    congr 1
    ring
  · change shiftDensity (-η) σ (-m) = shiftDensity η σ m
    unfold shiftDensity
    congr 1
    ring

/-- The sum of the first `t` of a sequence of i.i.d. Normal messages is Normal. -/
theorem map_sum_gaussian (d : ℝ) (v : ℝ≥0) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => gaussianReal d v).map
      (fun m => ∑ i ∈ Finset.range t, m i) = gaussianReal (t * d) (t * v) := by
  have hind : iIndepFun (fun (i : ℕ) (m : ℕ → ℝ) => m i)
      (Measure.infinitePi fun _ : ℕ => gaussianReal d v) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : HasLaw (fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i)
        (gaussianReal (t * d) (t * v)) (Measure.infinitePi fun _ : ℕ => gaussianReal d v) :=
      ⟨(Finset.measurable_sum _ fun i _ => measurable_pi_apply i).aemeasurable, ih⟩
    have h1 : HasLaw (fun m : ℕ → ℝ => m t) (gaussianReal d v)
        (Measure.infinitePi fun _ : ℕ => gaussianReal d v) :=
      ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval _ t⟩
    have h2 := hind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i)
      (s := Finset.range t) (i := t) (by simp)
    have h3 : (∑ i ∈ Finset.range t, fun m : ℕ → ℝ => m i) =
        fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i := by
      funext m; simp
    rw [h3] at h2
    have h4 := gaussianReal_add_gaussianReal_of_indepFun h2 hs h1
    have h5 : ((fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i) + fun m => m t) =
        fun m => ∑ i ∈ Finset.range (t + 1), m i := by
      funext m; simp [Finset.sum_range_succ]
    rw [h5] at h4
    rw [h4]
    congr 1
    · push_cast; ring
    · push_cast; ring

/-- The distribution function `Φ` of the standard Normal distribution. -/
noncomputable def normalCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem normalCdf_strictMono : StrictMono normalCdf := by
  intro a b hab
  have hd : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1 h2.1
  unfold normalCdf
  rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_union_Ioc_eq_Iic hab.le,
    measureReal_union hd measurableSet_Ioc]
  have h : 0 < (gaussianReal 0 1).real (Set.Ioc a b) := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  linarith

theorem normalCdf_neg (x : ℝ) : normalCdf (-x) = 1 - normalCdf x := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  unfold normalCdf
  rw [cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  have h : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_lhs => rw [← h]
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  have e : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = Set.Ici x := by
    ext y; simp
  rw [e]
  exact (measureReal_congr Ioi_ae_eq_Ici).symm

theorem normalCdf_zero : normalCdf 0 = 1 / 2 := by
  have := normalCdf_neg 0
  rw [neg_zero] at this
  linarith

theorem normalCdf_tendsto_atTop : Tendsto normalCdf atTop (𝓝 1) := tendsto_cdf_atTop _

/-- The upper tail of a Normal law in terms of `Φ`. -/
theorem gaussianReal_Ioi (d w : ℝ) {v : ℝ≥0} {s : ℝ} (hs : 0 < s) (hv : (v : ℝ) = s ^ 2) :
    (gaussianReal d v).real (Set.Ioi w) = 1 - normalCdf ((w - d) / s) := by
  have h : gaussianReal d v = (gaussianReal 0 1).map fun x => d + s * x := by
    have h1 : (fun x : ℝ => d + s * x) = (fun x => d + x) ∘ fun x => s * x := rfl
    rw [h1, ← Measure.map_map (measurable_const_add d) (measurable_const_mul s),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · rw [mul_one]
      exact NNReal.eq hv
  rw [h, map_measureReal_apply (by fun_prop) measurableSet_Ioi, normalCdf, cdf_eq_real,
    ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- The probability of a correct guess from one message, in terms of the densities. -/
theorem integral_max_density {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    ∫ m, max ((normalPair η hσ).dl m) ((normalPair η hσ).dr m) ∂(normalPair η hσ).ref =
      2 * normalCdf (η / σ) := by
  change ∫ m, max (shiftDensity η σ m) (shiftDensity (-η) σ m) ∂(gaussianReal 0 (varOf σ)) = _
  have hle : ∀ m : ℝ, shiftDensity (-η) σ m ≤ shiftDensity η σ m ↔ 0 ≤ m := by
    intro m
    unfold shiftDensity
    rw [Real.exp_le_exp]
    have h1 : η * m / σ ^ 2 - η ^ 2 / (2 * σ ^ 2) - (-η * m / σ ^ 2 - (-η) ^ 2 / (2 * σ ^ 2)) =
      2 * η / σ ^ 2 * m := by ring
    have h2 : 0 < 2 * η / σ ^ 2 := by positivity
    rw [← sub_nonneg, h1]
    exact mul_nonneg_iff_of_pos_left h2
  have hset : ∀ (d : ℝ) {A : Set ℝ}, MeasurableSet A →
      ∫ m in A, shiftDensity d σ m ∂(gaussianReal 0 (varOf σ)) =
        (gaussianReal d (varOf σ)).real A := by
    intro d A hA
    rw [Measure.real, gaussianReal_eq_withDensity d hσ, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun m => (shiftDensity_pos d σ m).le)
      (measurable_shiftDensity d σ).aestronglyMeasurable]
  have hv : ((varOf σ : ℝ≥0) : ℝ) = σ ^ 2 := rfl
  have hi : Integrable (fun m => max (shiftDensity η σ m) (shiftDensity (-η) σ m))
      (gaussianReal 0 (varOf σ)) :=
    (integrable_shiftDensity η hσ).sup (integrable_shiftDensity (-η) hσ)
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hi,
    setIntegral_congr_fun (g := shiftDensity η σ) measurableSet_Ioi
      fun m hm => max_eq_left ((hle m).2 (le_of_lt hm)),
    setIntegral_congr_fun (g := shiftDensity (-η) σ) measurableSet_Ioi.compl fun m hm => ?_,
    hset _ measurableSet_Ioi, hset _ measurableSet_Ioi.compl,
    probReal_compl_eq_one_sub measurableSet_Ioi, gaussianReal_Ioi η 0 hσ hv,
    gaussianReal_Ioi (-η) 0 hσ hv]
  · have e1 : (0 - η) / σ = -(η / σ) := by ring
    have e2 : (0 - -η) / σ = η / σ := by ring
    rw [e1, e2, normalCdf_neg]
    ring
  · have hm' : m ≤ 0 := not_lt.1 hm
    refine max_eq_right ?_
    rcases hm'.eq_or_lt with rfl | h
    · unfold shiftDensity; simp
    · exact (not_le.1 fun h2 => absurd ((hle m).1 h2) (not_le.2 h)).le

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Wald model

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126).

* `formula_9_2`, `formula_9_2_sum`: the posterior log odds given the message history, and given the
  running sum of the messages only;
* `claim_9_3_forced_choice`: the probability of the correct choice when the agent has to choose at
  time `t`; the book prints `√(2t) σ` where the standard deviation of the sum is `√t σ`;
* `claim_9_3_accuracy_symmetric`, `footnote_9`: when this probability increases with time;
* `theorem_9_5`, `theorem_9_5_symmetric`: Wald's theorem with a threshold `k ≥ 0`;
* `theorem_9_5_small_cost`: the threshold is positive if the cost of time is small;
* `theorem_9_5_unique`: the optimal stopping time is unique up to probability zero;
* `theorem_9_5_printed_false`: with a large cost no positive threshold is optimal.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The running sum of the messages up to time `t` (Strzalecki, p. 125). -/
def cumSignal {S : Type*} (t : ℕ) (ω : S × (ℕ → ℝ)) : ℝ := ∑ i ∈ Finset.range t, ω.2 i

theorem measurable_cumSignal {S : Type*} [MeasurableSpace S] (t : ℕ) :
    Measurable (cumSignal (S := S) t) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd

/-- The joint law of the state and the messages in the Wald model, for the prior probability `p` of
the state `ℓ`. -/
noncomputable def waldLaw (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) : Measure (Bool × (ℕ → ℝ)) :=
  iidLaw (normalPair η hσ) p

/-- The posterior log odds `L_t` as printed in (9.2) (Strzalecki, p. 125): a linear function of the
running sum. -/
noncomputable def waldLogOdds (η σ p : ℝ) (t : ℕ) (ω : Bool × (ℕ → ℝ)) : ℝ :=
  Real.log (p / (1 - p)) + cumSignal t ω * (2 * η / σ ^ 2)

theorem prod_shiftDensity (d σ : ℝ) (t : ℕ) (m : ℕ → ℝ) :
    ∏ i : Fin t, shiftDensity d σ (m i) =
      Real.exp (d * (∑ i ∈ Finset.range t, m i) / σ ^ 2 - t * (d ^ 2 / (2 * σ ^ 2))) := by
  unfold shiftDensity
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range
    (fun i => d * m i / σ ^ 2) t, ← Finset.sum_div, ← Finset.mul_sum]
  simp

/-- The odds of the two states given the history. -/
theorem belief_odds (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) :
    belief (normalPair η hσ) p t ω / (1 - belief (normalPair η hσ) p t ω) =
      p / (1 - p) * Real.exp (cumSignal t ω * (2 * η / σ ^ 2)) := by
  have hp : 0 < 1 - p := sub_pos.2 h1
  have hL : weightL (normalPair η hσ) p (history t ω) = p * Real.exp (η * cumSignal t ω / σ ^ 2 -
      t * (η ^ 2 / (2 * σ ^ 2))) := congrArg (p * ·) (prod_shiftDensity η σ t ω.2)
  have hR : weightR (normalPair η hσ) p (history t ω) = (1 - p) * Real.exp (-η * cumSignal t ω /
      σ ^ 2 - t * ((-η) ^ 2 / (2 * σ ^ 2))) := congrArg ((1 - p) * ·)
        (prod_shiftDensity (-η) σ t ω.2)
  have hL0 : 0 < weightL (normalPair η hσ) p (history t ω) := by rw [hL]; positivity
  have hR0 : 0 < weightR (normalPair η hσ) p (history t ω) := by rw [hR]; positivity
  have e : belief (normalPair η hσ) p t ω / (1 - belief (normalPair η hσ) p t ω) =
      weightL (normalPair η hσ) p (history t ω) / weightR (normalPair η hσ) p (history t ω) := by
    have hs := (add_pos hL0 hR0).ne'
    have h2 : 1 - belief (normalPair η hσ) p t ω = weightR (normalPair η hσ) p (history t ω) /
        (weightL (normalPair η hσ) p (history t ω) +
          weightR (normalPair η hσ) p (history t ω)) := by
      unfold belief posterior
      field_simp
      ring
    rw [h2]
    unfold belief posterior
    exact div_div_div_cancel_right₀ hs _ _
  rw [e, hL, hR, mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- The log odds of the belief are the printed linear function of the running sum. -/
theorem logOdds_eq (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) : logOdds (normalPair η hσ) p t ω = waldLogOdds η σ p t ω := by
  have hp : 0 < 1 - p := sub_pos.2 h1
  unfold logOdds waldLogOdds
  rw [belief_odds η hσ h0 h1, Real.log_mul (div_pos h0 hp).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **Formula (9.2)** (Strzalecki, p. 125), given the whole history `M^t`: the log ratio of the
conditional probabilities of the two states is `log (P(ℓ) / P(r)) + M̂^t 2η / σ²`. -/
theorem formula_9_2 (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ) :
    ∀ᵐ ω ∂(waldLaw η hσ p), Real.log
      (((waldLaw η hσ p)[fun ω => if ω.1 = true then (1 : ℝ) else 0 |
          messageFiltration Bool ℝ t]) ω /
        ((waldLaw η hσ p)[fun ω => if ω.1 = false then (1 : ℝ) else 0 |
          messageFiltration Bool ℝ t]) ω) =
      Real.log (p / (1 - p)) + cumSignal t ω * (2 * η / σ ^ 2) := by
  filter_upwards [condUtility_true (normalPair η hσ) h0.le h1.le t,
    condUtility_false (normalPair η hσ) h0.le h1.le t] with ω h2 h3
  have h4 := logOdds_eq η hσ h0 h1 t ω
  unfold condUtility matchUtility at h2 h3
  unfold waldLaw
  rw [h2, h3]
  exact h4

/-- The belief is a function of the running sum. -/
theorem belief_eq_sum (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) : belief (normalPair η hσ) p t ω =
      1 - 1 / (1 + p / (1 - p) * Real.exp (cumSignal t ω * (2 * η / σ ^ 2))) := by
  have hb := belief_pos (S := normalPair η hσ) (shiftDensity_pos _ _) (shiftDensity_pos _ _)
    h0 h1 t ω
  have h2 : 1 - belief (normalPair η hσ) p t ω ≠ 0 := (sub_pos.2 hb.2).ne'
  rw [← belief_odds η hσ h0 h1]
  field_simp
  ring

/-- **The running sum is sufficient** (Strzalecki, p. 125): the conditional probability of the state
given the running sum equals the one given the whole history. -/
theorem claim_9_3_sufficient (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (t : ℕ) (x : Bool) :
    (waldLaw η hσ p)[fun ω => if ω.1 = x then (1 : ℝ) else 0 |
        MeasurableSpace.comap (cumSignal t) inferInstance] =ᵐ[waldLaw η hσ p]
      (waldLaw η hσ p)[fun ω => if ω.1 = x then (1 : ℝ) else 0 | messageFiltration Bool ℝ t] := by
  have := isProbabilityMeasure_iidLaw (normalPair η hσ) h0.le h1.le
  have : IsProbabilityMeasure (waldLaw η hσ p) := this
  have hle : MeasurableSpace.comap (cumSignal (S := Bool) t) inferInstance ≤
      messageFiltration Bool ℝ t := by
    rintro A ⟨B, hB, rfl⟩
    refine measurableSet_messageFiltration.2 ⟨(fun h : Fin t → ℝ => ∑ i, h i) ⁻¹' B,
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) hB, ?_⟩
    ext ω
    have : ∑ i : Fin t, history t ω i = cumSignal t ω :=
      Fin.sum_univ_eq_sum_range (fun i => ω.2 i) t
    simp only [Set.mem_preimage, this]
  -- the version of the conditional probability is a function of the running sum
  have hv : ∃ g : ℝ → ℝ, Measurable g ∧
      (waldLaw η hσ p)[fun ω => if ω.1 = x then (1 : ℝ) else 0 | messageFiltration Bool ℝ t]
        =ᵐ[waldLaw η hσ p] fun ω => g (cumSignal t ω) := by
    cases x
    · refine ⟨fun y => 1 - (1 - 1 / (1 + p / (1 - p) * Real.exp (y * (2 * η / σ ^ 2)))),
        by fun_prop, ?_⟩
      filter_upwards [condUtility_false (normalPair η hσ) h0.le h1.le t] with ω h2
      rw [← belief_eq_sum η hσ h0 h1]
      exact h2
    · refine ⟨fun y => 1 - 1 / (1 + p / (1 - p) * Real.exp (y * (2 * η / σ ^ 2))),
        by fun_prop, ?_⟩
      filter_upwards [condUtility_true (normalPair η hσ) h0.le h1.le t] with ω h2
      rw [← belief_eq_sum η hσ h0 h1]
      exact h2
  obtain ⟨g, hg, hgv⟩ := hv
  have hgm : StronglyMeasurable[MeasurableSpace.comap (cumSignal (S := Bool) t) inferInstance]
      fun ω => g (cumSignal t ω) := (hg.comp (comap_measurable _)).stronglyMeasurable
  have hgi : Integrable (fun ω => g (cumSignal t ω)) (waldLaw η hσ p) :=
    integrable_condExp.congr hgv
  have h2 := condExp_condExp_of_le (μ := waldLaw η hσ p)
    (f := fun ω => if ω.1 = x then (1 : ℝ) else 0) hle ((messageFiltration Bool ℝ).le t)
  have h3 := condExp_congr_ae
    (m := MeasurableSpace.comap (cumSignal (S := Bool) t) inferInstance) hgv
  rw [condExp_of_stronglyMeasurable (measurable_cumSignal t).comap_le hgm hgi] at h3
  exact (h2.symm.trans h3).trans hgv.symm

/-- **Formula (9.2)** (Strzalecki, p. 125) as printed, given the running sum `M̂^t` only. -/
theorem formula_9_2_sum (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ) :
    ∀ᵐ ω ∂(waldLaw η hσ p), Real.log
      (((waldLaw η hσ p)[fun ω => if ω.1 = true then (1 : ℝ) else 0 |
          MeasurableSpace.comap (cumSignal t) inferInstance]) ω /
        ((waldLaw η hσ p)[fun ω => if ω.1 = false then (1 : ℝ) else 0 |
          MeasurableSpace.comap (cumSignal t) inferInstance]) ω) =
      Real.log (p / (1 - p)) + cumSignal t ω * (2 * η / σ ^ 2) := by
  filter_upwards [formula_9_2 η hσ h0 h1 t, claim_9_3_sufficient η hσ h0 h1 t true,
    claim_9_3_sufficient η hσ h0 h1 t false] with ω h2 h3 h4
  rw [h3, h4]
  exact h2

/-- With two states, a running sum equal to zero is pure noise, however long the agent has waited:
the belief is back at the prior (Strzalecki, p. 126). -/
theorem claim_9_3_zero_signal (η σ p : ℝ) (t : ℕ) (ω : Bool × (ℕ → ℝ)) (h : cumSignal t ω = 0) :
    waldLogOdds η σ p t ω = Real.log (p / (1 - p)) := by
  rw [waldLogOdds, h, zero_mul, add_zero]

/-- In each state the running sum is Normal with mean `t δ(s)` and variance `t σ²`. -/
theorem cumSignal_law (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : Bool) (t : ℕ) :
    (iidExperiment (normalPair η hσ) s).map (fun m => ∑ i ∈ Finset.range t, m i) =
      gaussianReal (t * driftOf η s) (t * varOf σ) := by
  rw [← map_sum_gaussian]
  change (Measure.infinitePi fun _ => messageLaw (normalPair η hσ) s).map _ = _
  simp only [messageLaw_normalPair]

/-- After at least one message the running sum hits a given value with probability zero. -/
theorem cumSignal_ne (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : Bool) {t : ℕ} (ht : t ≠ 0) (w : ℝ) :
    ∀ᵐ m ∂(iidExperiment (normalPair η hσ) s), ∑ i ∈ Finset.range t, m i ≠ w := by
  have hm : Measurable fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hv : (t : ℝ≥0) * varOf σ ≠ 0 := mul_ne_zero (by exact_mod_cast ht) (varOf_ne_zero hσ)
  have := nullSingletonClass_gaussianReal (μ := t * driftOf η s) hv
  have h : (iidExperiment (normalPair η hσ) s).map (fun m => ∑ i ∈ Finset.range t, m i)
      {w} = 0 := by
    rw [cumSignal_law]
    exact measure_singleton w
  rw [Measure.map_apply hm (measurableSet_singleton w)] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- An event has probability one if it does so in each state. -/
theorem ae_iidLaw {M : Type*} [MeasurableSpace M] (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {A : Set (Bool × (ℕ → M))} (hA : MeasurableSet A)
    (h : ∀ s, ∀ᵐ m ∂(iidExperiment S s), (s, m) ∈ A) : ∀ᵐ ω ∂(iidLaw S p), ω ∈ A := by
  have := isProbabilityMeasure_binaryPrior h0 h1
  have := isMarkovKernel_iidExperiment S
  exact (Measure.ae_compProd_iff hA).2 (ae_of_all _ h)

/-- An event with probability one has probability one in each state that has positive prior
probability. -/
theorem ae_iidExperiment {M : Type*} [MeasurableSpace M] (S : SignalPair M) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) {Q : Bool × (ℕ → M) → Prop} (h : ∀ᵐ ω ∂(iidLaw S p), Q ω) (s : Bool) :
    ∀ᵐ m ∂(iidExperiment S s), Q (s, m) := by
  have := isProbabilityMeasure_binaryPrior h0.le h1.le
  have := isMarkovKernel_iidExperiment S
  have h2 := Measure.ae_ae_of_ae_compProd h
  have h3 : binaryPrior p {s} ≠ 0 := by
    cases s
    · simp [binaryPrior, h1]
    · simp [binaryPrior, h0]
  by_contra hcon
  exact h3 (measure_mono_null (Set.singleton_subset_iff.2 hcon) h2)

/-- **No ties** (Strzalecki, p. 123, footnote 5): in the Wald model, after at least one message, the
two options have the same conditional expected utility with probability zero. -/
theorem claim_9_2_no_ties {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {t : ℕ} (ht : t ≠ 0) : ∀ᵐ ω ∂(waldLaw η hσ p),
      condUtility (waldLaw η hσ p) matchUtility t true ω ≠
        condUtility (waldLaw η hσ p) matchUtility t false ω := by
  have h2 : ∀ᵐ ω ∂(waldLaw η hσ p),
      ω ∈ {ω | cumSignal t ω ≠ -Real.log (p / (1 - p)) / (2 * η / σ ^ 2)} :=
    ae_iidLaw _ h0.le h1.le (measurable_cumSignal t (measurableSet_singleton _).compl)
      fun s => cumSignal_ne η hσ s ht _
  filter_upwards [h2, condUtility_true (normalPair η hσ) h0.le h1.le t,
    condUtility_false (normalPair η hσ) h0.le h1.le t] with ω h3 h4 h5 h6
  refine h3 ?_
  unfold waldLaw at h6
  rw [h4, h5] at h6
  have h7 : belief (normalPair η hσ) p t ω = 1 / 2 := by linarith
  have h8 := logOdds_eq η hσ h0 h1 t ω
  unfold logOdds waldLogOdds at h8
  rw [h7] at h8
  norm_num at h8
  have : (0 : ℝ) < 2 * η / σ ^ 2 := by positivity
  rw [eq_div_iff this.ne']
  linarith

/-- The belief exceeds one half exactly when the running sum exceeds the book's
`w = σ² / (2η) log (P(r) / P(ℓ))` (Strzalecki, p. 125). -/
theorem half_lt_belief_iff {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (t : ℕ) (ω : Bool × (ℕ → ℝ)) : 1 / 2 < belief (normalPair η hσ) p t ω ↔
      σ ^ 2 / (2 * η) * Real.log ((1 - p) / p) < cumSignal t ω := by
  have hb := belief_pos (S := normalPair η hσ) (shiftDensity_pos _ _) (shiftDensity_pos _ _)
    h0 h1 t ω
  have hb2 := sub_pos.2 hb.2
  have h8 := logOdds_eq η hσ h0 h1 t ω
  have h9 : 1 / 2 < belief (normalPair η hσ) p t ω ↔ 0 < logOdds (normalPair η hσ) p t ω := by
    unfold logOdds
    rw [Real.log_pos_iff (div_pos hb.1 hb2).le, one_lt_div hb2]
    constructor <;> intro h <;> linarith
  have h10 : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by rw [← Real.log_inv, inv_div]
  have h11 : cumSignal t ω * (2 * η / σ ^ 2) * (σ ^ 2 / (2 * η)) = cumSignal t ω := by
    field_simp
  have h12 : 0 < σ ^ 2 / (2 * η) := by positivity
  rw [h9, h8, h10, waldLogOdds]
  constructor
  · intro h
    have := mul_pos h h12
    rw [add_mul, h11] at this
    linarith
  · intro h
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h12.le
    rw [add_mul, h11] at this
    linarith

/-- The probability `P^ℓ(M̂^t > w)`, with the standard deviation `√t σ` of the running sum. -/
noncomputable def forcedAccuracy (η σ w t : ℝ) : ℝ :=
  1 - normalCdf ((w - t * η) / (Real.sqrt t * σ))

theorem cumSignal_tail (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℕ} (ht : t ≠ 0) (w : ℝ) :
    (iidExperiment (normalPair η hσ) true).real {m | w < ∑ i ∈ Finset.range t, m i} =
      forcedAccuracy η σ w t := by
  have hm : Measurable fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have h := map_measureReal_apply (μ := iidExperiment (normalPair η hσ) true) hm
    (measurableSet_Ioi (a := w))
  rw [cumSignal_law, gaussianReal_Ioi _ w (mul_pos (Real.sqrt_pos.2 ht') hσ) ?_] at h
  · exact h.symm
  · rw [mul_pow, Real.sq_sqrt ht'.le]
    rfl

/-- **Forced choice** (Strzalecki, p. 125, corrected): if the agent has to choose at time `t ≥ 1`,
in the state `ℓ` they choose `ℓ` with probability `1 - Φ((w - tη) / (√t σ))`. -/
theorem claim_9_3_forced_choice {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) {χ : ℕ → Bool × (ℕ → ℝ) → Bool}
    (hχ : IsChoiceRule (waldLaw η hσ p) matchUtility χ) {t : ℕ} (ht : t ≠ 0) :
    (iidExperiment (normalPair η hσ) true).real {m | χ t (true, m) = true} =
      1 - normalCdf ((σ ^ 2 / (2 * η) * Real.log ((1 - p) / p) - t * η) / (Real.sqrt t * σ)) := by
  rw [← forcedAccuracy, ← cumSignal_tail η hσ ht]
  refine measureReal_congr ?_
  have h2 := ae_iidExperiment (normalPair η hσ) h0 h1 (hχ t).2 true
  have h3 := ae_iidExperiment (normalPair η hσ) h0 h1 (claim_9_2_no_ties hη hσ h0 h1 ht) true
  have h4 := ae_iidExperiment (normalPair η hσ) h0 h1
    (condUtility_true (normalPair η hσ) h0.le h1.le t) true
  have h5 := ae_iidExperiment (normalPair η hσ) h0 h1
    (condUtility_false (normalPair η hσ) h0.le h1.le t) true
  filter_upwards [h2, h3, h4, h5] with m h2 h3 h4 h5
  refine propext ?_
  change χ t (true, m) = true ↔ _ < cumSignal t (true, m)
  rw [← half_lt_belief_iff hη hσ h0 h1]
  unfold waldLaw at h2 h3
  rw [h4, h5] at h3
  constructor
  · intro h
    have h6 := h2 false
    rw [h, h4, h5] at h6
    by_contra hcon
    exact h3 (by linarith)
  · intro h
    by_contra hcon
    have h6 := h2 true
    rw [Bool.eq_false_iff.2 hcon, h4, h5] at h6
    linarith

/-- The printed denominator `√(2t) σ` is wrong: with `η = σ = 1`, an even prior and `t = 1` the
probability is not `1 - Φ((w - tη) / (√(2t) σ))`. -/
theorem claim_9_3_forced_choice_printed_false :
    ∃ χ : ℕ → Bool × (ℕ → ℝ) → Bool,
      IsChoiceRule (waldLaw 1 one_pos (1 / 2)) matchUtility χ ∧
      (iidExperiment (normalPair 1 one_pos) true).real {m | χ 1 (true, m) = true} ≠
        1 - normalCdf (((1 : ℝ) ^ 2 / (2 * 1) * Real.log ((1 - 1 / 2) / (1 / 2)) - (1 : ℕ) * 1) /
          (Real.sqrt (2 * (1 : ℕ)) * 1)) := by
  obtain ⟨χ, hχ⟩ := exists_choiceRule (normalPair 1 one_pos) (p := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨χ, hχ, ?_⟩
  rw [claim_9_3_forced_choice one_pos one_pos (by norm_num) (by norm_num) hχ one_ne_zero]
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have h3 : (-1 : ℝ) < -(1 / Real.sqrt 2) := by
    rw [neg_lt_neg_iff, div_lt_one (by linarith)]; exact h2
  have h4 := normalCdf_strictMono h3
  have e1 : ((1 : ℝ) ^ 2 / (2 * 1) * Real.log ((1 - 1 / 2) / (1 / 2)) - (1 : ℕ) * 1) /
      (Real.sqrt (1 : ℕ) * 1) = -1 := by norm_num
  have e2 : ((1 : ℝ) ^ 2 / (2 * 1) * Real.log ((1 - 1 / 2) / (1 / 2)) - (1 : ℕ) * 1) /
      (Real.sqrt (2 * (1 : ℕ)) * 1) = -(1 / Real.sqrt 2) := by norm_num [neg_div]
  rw [e1, e2]
  intro h
  linarith

theorem forcedAccuracy_eq {η σ w t : ℝ} (ht : 0 < t) :
    forcedAccuracy η σ w t = 1 - normalCdf ((w / Real.sqrt t - Real.sqrt t * η) / σ) := by
  have hs := Real.sqrt_pos.2 ht
  have h2 : (w - t * η) / (Real.sqrt t * σ) = (w / Real.sqrt t - Real.sqrt t * η) / σ := by
    rw [← div_div]
    congr 1
    rw [sub_div]
    congr 1
    rw [mul_comm, mul_div_assoc, Real.div_sqrt, mul_comm]
  rw [forcedAccuracy, h2]

theorem forcedAccuracy_lt_iff {η σ w t t' : ℝ} (hσ : 0 < σ) (ht : 0 < t) (ht' : 0 < t') :
    forcedAccuracy η σ w t < forcedAccuracy η σ w t' ↔
      w / Real.sqrt t' - Real.sqrt t' * η < w / Real.sqrt t - Real.sqrt t * η := by
  rw [forcedAccuracy_eq ht, forcedAccuracy_eq ht', sub_lt_sub_iff_left,
    normalCdf_strictMono.lt_iff_lt, div_lt_div_iff_of_pos_right hσ]

/-- **Speed and accuracy** (Strzalecki, p. 125): if the state `ℓ` is not more likely than `r` under
the prior, in particular if the prior is symmetric (`w = 0`), the probability of the correct choice
in the state `ℓ` is strictly increasing in the time at which the agent has to choose. -/
theorem claim_9_3_accuracy_symmetric {η σ w : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hw : 0 ≤ w) :
    StrictMonoOn (forcedAccuracy η σ w) (Set.Ioi 0) := by
  intro t ht t' ht' htt
  have ht0 : 0 < t := ht
  have ht0' : 0 < t' := ht'
  rw [forcedAccuracy_lt_iff hσ ht0 ht0']
  have hs := Real.sqrt_pos.2 ht0
  have hss := Real.sqrt_lt_sqrt ht0.le htt
  have h2 : w / Real.sqrt t' ≤ w / Real.sqrt t := div_le_div_of_nonneg_left hw hs hss.le
  have h3 := mul_lt_mul_of_pos_right hss hη
  linarith

/-- **Footnote 9** (Strzalecki, p. 125). If the agent initially believes that `ℓ` is more likely, so
that `w < 0`, the probability of the correct choice in the state `ℓ` first falls and then rises with
the time at which the agent has to choose; the turning point is `|w| / η`. It tends to one both for
short and for long times. -/
theorem footnote_9 {η σ w : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hw : w < 0) :
    StrictAntiOn (forcedAccuracy η σ w) (Set.Ioc 0 (-w / η)) ∧
      StrictMonoOn (forcedAccuracy η σ w) (Set.Ici (-w / η)) ∧
      Tendsto (forcedAccuracy η σ w) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (forcedAccuracy η σ w) atTop (𝓝 1) := by
  have hpos : 0 < -w / η := div_pos (neg_pos.2 hw) hη
  have key : ∀ {s s' : ℝ}, 0 < s → 0 < s' → (w / s' - s' * η) - (w / s - s * η) =
      (s' - s) * (-w / (s * s') - η) := by
    intro s s' hs hs'
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht t' ht' htt
    have hs := Real.sqrt_pos.2 ht.1
    have hs' := Real.sqrt_pos.2 ht'.1
    have hss := Real.sqrt_lt_sqrt ht.1.le htt
    rw [forcedAccuracy_lt_iff hσ ht'.1 ht.1, ← sub_pos, key hs hs']
    refine mul_pos (sub_pos.2 hss) (sub_pos.2 ?_)
    rw [lt_div_iff₀ (mul_pos hs hs')]
    have h2 : Real.sqrt t * Real.sqrt t' < t' := by
      calc _ < Real.sqrt t' * Real.sqrt t' := mul_lt_mul_of_pos_right hss hs'
        _ = t' := Real.mul_self_sqrt ht'.1.le
    have h3 := (le_div_iff₀ hη).1 ht'.2
    nlinarith
  · intro t ht t' ht' htt
    have ht0 : 0 < t := lt_of_lt_of_le hpos ht
    have ht0' : 0 < t' := ht0.trans htt
    have hs := Real.sqrt_pos.2 ht0
    have hs' := Real.sqrt_pos.2 ht0'
    have hss := Real.sqrt_lt_sqrt ht0.le htt
    rw [forcedAccuracy_lt_iff hσ ht0 ht0', ← sub_neg, key hs hs']
    refine mul_neg_of_pos_of_neg (sub_pos.2 hss) (sub_neg.2 ?_)
    rw [div_lt_iff₀ (mul_pos hs hs')]
    have h2 : t < Real.sqrt t * Real.sqrt t' := by
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0.le).symm
        _ < _ := mul_lt_mul_of_pos_left hss hs
    have h3 := (div_le_iff₀ hη).1 ht
    nlinarith
  · have h2 : Tendsto (fun t : ℝ => (-w / Real.sqrt t + Real.sqrt t * η) / σ) (𝓝[>] 0) atTop := by
      refine Tendsto.atTop_div_const hσ ?_
      have h3 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          rwa [Real.sqrt_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
      have h4 : Tendsto (fun t : ℝ => -w / Real.sqrt t) (𝓝[>] 0) atTop := by
        simp only [div_eq_mul_inv]
        exact (tendsto_inv_nhdsGT_zero.comp h3).const_mul_atTop (neg_pos.2 hw)
      exact tendsto_atTop_mono
        (fun t => le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hη.le)) h4
    refine (normalCdf_tendsto_atTop.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [forcedAccuracy_eq ht, ← normalCdf_neg]
    simp only [Function.comp_apply]
    congr 1
    ring
  · have h2 : Tendsto (fun t : ℝ => (-w / Real.sqrt t + Real.sqrt t * η) / σ) atTop atTop := by
      refine Tendsto.atTop_div_const hσ ?_
      exact tendsto_atTop_mono
        (fun t => le_add_of_nonneg_left (div_nonneg (neg_pos.2 hw).le (Real.sqrt_nonneg _)))
        (Real.tendsto_sqrt_atTop.atTop_mul_const hη)
    refine (normalCdf_tendsto_atTop.comp h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [forcedAccuracy_eq ht, ← normalCdf_neg]
    simp only [Function.comp_apply]
    congr 1
    ring

/-- **Footnote 9**, at time zero: if `ℓ` is more likely under the prior, the agent who has to choose
before any message chooses `ℓ`. -/
theorem footnote_9_time_zero {η σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 1 / 2 < p) (h1 : p < 1)
    {χ : ℕ → Bool × (ℕ → ℝ) → Bool} (hχ : IsChoiceRule (waldLaw η hσ p) matchUtility χ) :
    ∀ᵐ ω ∂(waldLaw η hσ p), χ 0 ω = true := by
  have hp : 0 < p := by linarith
  filter_upwards [(hχ 0).2, condUtility_true (normalPair η hσ) hp.le h1.le 0,
    condUtility_false (normalPair η hσ) hp.le h1.le 0] with ω h2 h3 h4
  by_contra hcon
  have h5 := h2 true
  unfold waldLaw at h5
  rw [Bool.eq_false_iff.2 hcon, h3, h4, belief_zero] at h5
  linarith

/-- **Modal choice** (Strzalecki, p. 124): with a symmetric prior an agent who has to choose at some
time `t ≥ 1` chooses the correct option with probability above one half. -/
theorem claim_9_2_modal_choice {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    1 / 2 < forcedAccuracy η σ 0 t := by
  have h2 : (0 - t * η) / (Real.sqrt t * σ) < 0 :=
    div_neg_of_neg_of_pos (by have := mul_pos ht hη; linarith)
      (mul_pos (Real.sqrt_pos.2 ht) hσ)
  have h3 := normalCdf_strictMono h2
  rw [normalCdf_zero] at h3
  unfold forcedAccuracy
  linarith

/-- **Theorem 9.5** (Wald; Strzalecki, p. 125, corrected to `k ≥ 0`). In the Wald model there is a
constant `k ≥ 0` such that `τ* = min {t ≥ 0 : |L_t| ≥ k}` solves the stopping problem (9.1), with
`L_t` given by (9.2). The constant is the same for all priors, and it is positive exactly when at
even odds the value function exceeds the value of an immediate choice. -/
theorem theorem_9_5 {η σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ k : ℝ, 0 ≤ k ∧ (0 < k ↔ 1 < valueFn (normalPair η hσ) γ 1 1) ∧
      ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (waldLaw η hσ p) matchUtility χ →
        IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|) ∧
        ∀ τ, IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ τ →
          ∀ᵐ ω ∂(waldLaw η hσ p), firstTime (fun t ω => k ≤ |waldLogOdds η σ p t ω|) ω ≤ τ ω ∧
            ∀ n : ℕ, (n : WithTop ℕ) < τ ω → |waldLogOdds η σ p n ω| ≤ k := by
  obtain ⟨k, hk, hk', h⟩ := claim_9_3_symmetric_boundary (isSymmetricPair_normalPair η hσ)
    (shiftDensity_pos _ _) (shiftDensity_pos _ _) hγ
  refine ⟨k, hk, hk', fun p h0 h1 χ hχ => ?_⟩
  have := h p h0 h1 χ hχ
  simp only [logOdds_eq η hσ h0 h1] at this
  exact this

theorem waldLogOdds_half {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (k : ℝ) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) :
    k ≤ |waldLogOdds η σ (1 / 2) t ω| ↔ k * (σ ^ 2 / (2 * η)) ≤ |cumSignal t ω| := by
  have h2 : (0 : ℝ) < 2 * η / σ ^ 2 := by positivity
  have h3 : waldLogOdds η σ (1 / 2) t ω = cumSignal t ω * (2 * η / σ ^ 2) := by
    unfold waldLogOdds; norm_num
  rw [h3, abs_mul, abs_of_pos h2, ← div_le_iff₀ h2, div_eq_mul_inv, inv_div]

/-- **Theorem 9.5**, second part (Strzalecki, p. 125, corrected to `b ≥ 0`). With a symmetric prior
the optimal rule is `τ* = min {t ≥ 0 : |M̂^t| ≥ b}` for a constant `b ≥ 0`, namely
`b = k σ² / (2η)`. -/
theorem theorem_9_5_symmetric {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ b : ℝ, 0 ≤ b ∧ (0 < b ↔ 1 < valueFn (normalPair η hσ) γ 1 1) ∧
      ∀ χ, IsChoiceRule (waldLaw η hσ (1 / 2)) matchUtility χ →
        IsOptimalStopping (waldLaw η hσ (1 / 2)) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => b ≤ |cumSignal t ω|) := by
  obtain ⟨k, hk, hk', h⟩ := theorem_9_5 (η := η) hσ hγ
  have h2 : 0 < σ ^ 2 / (2 * η) := by positivity
  refine ⟨k * (σ ^ 2 / (2 * η)), mul_nonneg hk h2.le,
    (mul_pos_iff_of_pos_right h2).trans hk', fun χ hχ => ?_⟩
  have h3 := (h (1 / 2) (by norm_num) (by norm_num) χ hχ).1
  simp only [waldLogOdds_half hη hσ] at h3
  exact h3

/-- **Theorem 9.5 as printed, for a small cost.** If the cost of a period is below the gain in
accuracy `Φ(η/σ) - 1/2` from one message at an even prior, the constants `k` and `b` are
positive. -/
theorem theorem_9_5_small_cost {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ)
    (hsmall : γ < normalCdf (η / σ) - 1 / 2) :
    (∃ k : ℝ, 0 < k ∧ ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (waldLaw η hσ p) matchUtility χ →
      IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ
        (firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|)) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ χ, IsChoiceRule (waldLaw η hσ (1 / 2)) matchUtility χ →
      IsOptimalStopping (waldLaw η hσ (1 / 2)) matchUtility (fun t => γ * t) χ
        (firstTime fun t ω => b ≤ |cumSignal t ω|) := by
  have hV : 1 < valueFn (normalPair η hσ) γ 1 1 := by
    refine valueFn_one_one_small _ hγ.le ?_
    rw [integral_max_density hη hσ]
    linarith
  obtain ⟨k, -, hk', h⟩ := theorem_9_5 (η := η) hσ hγ
  obtain ⟨b, -, hb', h'⟩ := theorem_9_5_symmetric hη hσ hγ
  exact ⟨⟨k, hk'.2 hV, fun p h0 h1 χ hχ => (h p h0 h1 χ hχ).1⟩, ⟨b, hb'.2 hV, h'⟩⟩

/-- **Uniqueness of the optimal stopping time.** Unless the prior log odds lie exactly on the
boundary, every solution of the stopping problem agrees with the threshold rule of Theorem 9.5
with probability one. -/
theorem theorem_9_5_unique {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (waldLaw η hσ p) matchUtility χ →
      IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ
        (firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|) ∧
      (|Real.log (p / (1 - p))| ≠ k → ∀ τ,
        IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ τ →
          τ =ᵐ[waldLaw η hσ p] firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|) := by
  obtain ⟨k, hk, -, h⟩ := theorem_9_5 (η := η) hσ hγ
  refine ⟨k, hk, fun p h0 h1 χ hχ => ⟨(h p h0 h1 χ hχ).1, fun hne τ hτ => ?_⟩⟩
  have hc : (0 : ℝ) < 2 * η / σ ^ 2 := by positivity
  have hnull : ∀ᵐ ω ∂(waldLaw η hσ p), ∀ n : ℕ, |waldLogOdds η σ p n ω| ≠ k := by
    rw [ae_all_iff]
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · refine ae_of_all _ fun ω => ?_
      simpa [waldLogOdds, cumSignal] using hne
    · have h2 : ∀ a : ℝ, ∀ᵐ ω ∂(waldLaw η hσ p), ω ∈ {ω | cumSignal n ω ≠ a} := fun a =>
        ae_iidLaw _ h0.le h1.le (measurable_cumSignal n (measurableSet_singleton _).compl)
          fun s => cumSignal_ne η hσ s hn _
      filter_upwards [h2 ((k - Real.log (p / (1 - p))) / (2 * η / σ ^ 2)),
        h2 ((-k - Real.log (p / (1 - p))) / (2 * η / σ ^ 2))] with ω h3 h4 h5
      rcases (abs_eq hk).1 h5 with h6 | h6
      · refine h3 ((eq_div_iff hc.ne').2 ?_)
        unfold waldLogOdds at h6; linarith
      · refine h4 ((eq_div_iff hc.ne').2 ?_)
        unfold waldLogOdds at h6; linarith
  filter_upwards [(h p h0 h1 χ hχ).2 τ hτ, hnull] with ω h2 h3
  refine le_antisymm (not_lt.1 fun hlt => ?_) h2.1
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have h4 : k ≤ |waldLogOdds η σ p n ω| := ((firstTime_eq_iff _ ω n).1 hn.symm).1
  rw [← hn] at hlt
  exact h3 n (le_antisymm (h2.2 n hlt) h4)

/-- **Theorem 9.5 is false as printed.** With `η = σ = 1`, a symmetric prior and the cost `γ = 1`
per period it is optimal to stop at once, and no rule of the form (9.3) with `k > 0` or of the form
(9.4) with `b > 0` solves the stopping problem, because these rules wait for at least one
message. -/
theorem theorem_9_5_printed_false :
    ∃ χ : ℕ → Bool × (ℕ → ℝ) → Bool, IsChoiceRule (waldLaw 1 one_pos (1 / 2)) matchUtility χ ∧
      IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ
        (fun _ => ((0 : ℕ) : WithTop ℕ)) ∧
      (∀ k : ℝ, 0 < k →
        ¬ IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ
          (firstTime fun t ω => k ≤ |waldLogOdds 1 1 (1 / 2) t ω|)) ∧
      ∀ b : ℝ, 0 < b →
        ¬ IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ
          (firstTime fun t ω => b ≤ |cumSignal t ω|) := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨χ, hχ⟩ := exists_choiceRule (normalPair 1 one_pos) hp0 hp1
  have hprob := isProbabilityMeasure_iidLaw (normalPair 1 one_pos) hp0 hp1
  have hloss : 0 < beliefLoss (normalPair 1 one_pos) 1 (1 / 2) := by
    rw [beliefLoss_eq]
    have h2 := (beliefValue_mem (normalPair 1 one_pos) zero_le_one hp0 hp1).1
    have h3 := (beliefCont_mem (normalPair 1 one_pos) zero_le_one hp0 hp1).2
    have h4 : (1 / 2 : ℝ) ≤ stopValue (1 / 2) := le_max_left _ _
    linarith
  -- a rule that waits for a message is not optimal
  have key : ∀ τ : Bool × (ℕ → ℝ) → WithTop ℕ, (∀ ω, ((0 : ℕ) : WithTop ℕ) < τ ω) →
      ¬ IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ τ := by
    intro τ hτ hopt
    have h2 := wald_optimal_unique (normalPair 1 one_pos) one_pos hp0 hp1 hχ hopt
    obtain ⟨ω, hω⟩ := h2.exists
    have h3 := hω.2 0 (hτ ω)
    rw [belief_zero] at h3
    exact hloss.ne' h3
  refine ⟨χ, hχ, ?_, fun k hk => key _ fun ω => ?_, fun b hb => key _ fun ω => ?_⟩
  · have h2 := wald_optimal (normalPair 1 one_pos) one_pos hp0 hp1 hχ
    have h3 : optimalTime (normalPair 1 one_pos) 1 (1 / 2) = fun _ => ((0 : ℕ) : WithTop ℕ) := by
      funext ω
      refine (firstTime_eq_iff _ ω 0).2 ⟨?_, fun _ _ => Nat.zero_le _⟩
      change StopRegion _ _ (belief _ _ 0 ω)
      rw [belief_zero]
      have hV := valueFn_isConeValue (normalPair 1 one_pos) zero_le_one
      have h4 := hV.homog (1 / 2) 1 1 hp0 zero_le_one zero_le_one
      have h5 := valueFn_one_one_large (normalPair 1 one_pos) (γ := 1) (by norm_num)
      have h6 : (1 / 2 : ℝ) ≤ stopValue (1 / 2) := le_max_left _ _
      have e : beliefValue (normalPair 1 one_pos) 1 (1 / 2) =
          valueFn (normalPair 1 one_pos) 1 (1 / 2 * 1) (1 / 2 * 1) := by
        unfold beliefValue; norm_num
      unfold StopRegion
      rw [e, h4]
      linarith
    rw [h3] at h2
    exact h2
  · refine (lt_firstTime_iff _ ω 0).2 fun t ht => ?_
    obtain rfl := Nat.le_zero.1 ht
    simp only [waldLogOdds, cumSignal, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      not_le]
    norm_num
    exact hk
  · refine (lt_firstTime_iff _ ω 0).2 fun t ht => ?_
    obtain rfl := Nat.le_zero.1 ht
    simp only [cumSignal, Finset.range_zero, Finset.sum_empty, abs_zero, not_le]
    exact hb

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Observed choices and response times in discrete time

Strzalecki, *Stochastic Choice Theory*, Sections 9.1-9.3 (pp. 120-125).

* `observedLaw`: the distribution `ρ^s` of the choice and the stopping time in the state `s`;
* `observedLaw_accuracy`: accuracy (Definition 9.4) in discrete time as an elementary conditional
  probability;
* `claim_9_2_exogenous`: with an exogenous stopping time the conditional choice probability at time
  `t` is the probability of the choice of an agent who is forced to choose at time `t`;
* `claim_9_1_forced_accuracy`: if the agent is forced to choose at time `t`, the expected utility of
  the choice, for example the probability of a correct choice, is nondecreasing in `t`;
* `claim_9_1_wald_accuracy`: in the Wald model choices at every time are correct with probability at
  least `e^k / (1 + e^k)`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter

variable {S M X : Type*} [MeasurableSpace S] [MeasurableSpace M] [MeasurableSpace X]

/-- The distribution `ρ^s` of the choice `χ_τ` and of the stopping time `τ` in the state `s`
(Strzalecki, p. 123). -/
noncomputable def observedLaw (κ : Kernel S (ℕ → M)) (χ : ℕ → S × (ℕ → M) → X)
    (τ : S × (ℕ → M) → WithTop ℕ) (s : S) : Measure (X × ℕ) :=
  (κ s).map fun m => (χ (τ (s, m)).untopA (s, m), (τ (s, m)).untopA)

/-- The option `x_s` that is correct in the state `s` (Strzalecki, p. 124): the unique maximiser
of the utility. -/
def IsCorrect {S X : Type*} (v : X → S → ℝ) (correct : S → X) : Prop :=
  ∀ s x, x ≠ correct s → v x s < v (correct s) s

/-- In the Wald model the correct option is the one that matches the state. -/
theorem isCorrect_matchUtility : IsCorrect matchUtility (fun s => s) := by
  intro s x hx
  have h : s ≠ x := fun h => hx h.symm
  simp only [matchUtility, h, ↓reduceIte]
  exact one_pos

theorem measurable_choice_at {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → X}
    (hF : ∀ n, Measurable (F n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => F (N ω) ω := by
  have : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact this.comp (hN.prodMk measurable_id)

/-- The probability under `ρ^s` of choosing `x` at time `t`. -/
theorem observedLaw_singleton [MeasurableSingletonClass X] (κ : Kernel S (ℕ → M))
    {χ : ℕ → S × (ℕ → M) → X} (hχ : ∀ t, Measurable (χ t)) {τ : S × (ℕ → M) → WithTop ℕ}
    (hτ : Measurable fun ω => (τ ω).untopA) {s : S} (hfin : ∀ᵐ m ∂(κ s), τ (s, m) ≠ ⊤) (x : X)
    (t : ℕ) : observedLaw κ χ τ s {(x, t)} = κ s {m | χ t (s, m) = x ∧ τ (s, m) = t} ∧
      timeLaw (observedLaw κ χ τ s) {t} = κ s {m | τ (s, m) = t} := by
  have hs : Measurable fun m : ℕ → M => (s, m) := measurable_prodMk_left
  have hm : Measurable fun m : ℕ → M => (χ (τ (s, m)).untopA (s, m), (τ (s, m)).untopA) :=
    ((measurable_choice_at hχ hτ).comp hs).prodMk (hτ.comp hs)
  have hiff : ∀ m, τ (s, m) ≠ ⊤ → ((τ (s, m)).untopA = t ↔ τ (s, m) = t) := by
    intro m hm
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hm
    rw [← hk]
    exact WithTop.coe_inj.symm
  constructor
  · rw [observedLaw, Measure.map_apply hm (measurableSet_singleton _)]
    refine measure_congr ?_
    filter_upwards [hfin] with m h
    refine propext ?_
    change (_, _) = (x, t) ↔ χ t (s, m) = x ∧ τ (s, m) = t
    rw [Prod.mk.injEq, hiff m h]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [(hiff m h).2 h2] at h1
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [(hiff m h).2 h2]
      exact h1
  · rw [timeLaw_apply _ (measurableSet_singleton t), observedLaw,
      Measure.map_apply hm (MeasurableSet.univ.prod (measurableSet_singleton _))]
    refine measure_congr ?_
    filter_upwards [hfin] with m h
    refine propext ?_
    change _ ∈ Set.univ ×ˢ {t} ↔ τ (s, m) = t
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact hiff m h

/-- **Definition 9.4 in discrete time** (Strzalecki, p. 124). If in the state `s` the agent stops at
time `t` with positive probability, accuracy is the probability of the correct choice conditional
on stopping at time `t`. -/
theorem observedLaw_accuracy [StandardBorelSpace X] [Nonempty X] (κ : Kernel S (ℕ → M))
    [IsFiniteKernel κ] {χ : ℕ → S × (ℕ → M) → X} (hχ : ∀ t, Measurable (χ t))
    {τ : S × (ℕ → M) → WithTop ℕ} (hτ : Measurable fun ω => (τ ω).untopA)
    [∀ s, IsFiniteMeasure (observedLaw κ χ τ s)] (correct : S → X) {s : S}
    (hfin : ∀ᵐ m ∂(κ s), τ (s, m) ≠ ⊤) {t : ℕ} (ht : κ s {m | τ (s, m) = t} ≠ 0) :
    accuracy (observedLaw κ χ τ) correct s t =
      (κ s).real {m | χ t (s, m) = correct s ∧ τ (s, m) = t} / (κ s).real {m | τ (s, m) = t} := by
  obtain ⟨h1, h2⟩ := observedLaw_singleton κ hχ hτ hfin (correct s) t
  have ht' : timeLaw (observedLaw κ χ τ s) {t} ≠ 0 := by rwa [h2]
  rw [accuracy, Measure.real, choiceAt_of_timeLaw_ne_zero _ ht', h1, h2, ENNReal.toReal_div]
  rfl

/-- **Exogenous stopping** (Strzalecki, p. 123). Let the stopping time `T` be independent of the
messages `m`, and let `c t` be the choice of an agent who is forced to choose at time `t`. Then the
conditional choice probabilities at time `t` are those of `c t`. -/
theorem claim_9_2_exogenous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [StandardBorelSpace X] [Nonempty X] {m : Ω → ℕ → M} {T : Ω → ℕ}
    (hm : Measurable m) (hT : Measurable T) (hind : IndepFun T m P) {c : ℕ → (ℕ → M) → X}
    (hc : ∀ t, Measurable (c t)) {t : ℕ}
    (ht : P (T ⁻¹' {t}) ≠ 0) (x : X) :
    choiceAt (P.map fun ω => (c (T ω) (m ω), T ω)) t {x} = P {ω | c t (m ω) = x} := by
  have h1 : Measurable fun ω => (c (T ω) (m ω), T ω) :=
    (measurable_choice_at (F := fun n ω => c n (m ω)) (fun n => (hc n).comp hm) hT).prodMk hT
  have h2 : timeLaw (P.map fun ω => (c (T ω) (m ω), T ω)) {t} = P (T ⁻¹' {t}) := by
    rw [timeLaw_apply _ (measurableSet_singleton t),
      Measure.map_apply h1 (MeasurableSet.univ.prod (measurableSet_singleton t))]
    congr 1
    ext ω; simp
  have h3 : (P.map fun ω => (c (T ω) (m ω), T ω)) {(x, t)} =
      P (T ⁻¹' {t}) * P {ω | c t (m ω) = x} := by
    rw [Measure.map_apply h1 (measurableSet_singleton _)]
    have h4 := hind.measure_inter_preimage_eq_mul {t} (c t ⁻¹' {x}) (measurableSet_singleton t)
      (hc t (measurableSet_singleton x))
    have h5 : (fun ω => (c (T ω) (m ω), T ω)) ⁻¹' {(x, t)} =
        T ⁻¹' {t} ∩ m ⁻¹' (c t ⁻¹' {x}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff]
      constructor
      · rintro ⟨h6, h7⟩; exact ⟨h7, h7 ▸ h6⟩
      · rintro ⟨h6, h7⟩; exact ⟨h6 ▸ h7, h6⟩
    rw [h5, h4]
    rfl
  rw [choiceAt_of_timeLaw_ne_zero _ (by rwa [h2]), h2, h3, mul_comm,
    ENNReal.mul_div_cancel_right ht (measure_ne_top _ _)]

/-- For a choice `ζ` that depends only on the history at time `t`, the conditional expected utility
and the utility of the choice have the same expectation on every event known at time `t`. -/
theorem setIntegral_condUtility [Finite X] [MeasurableSingletonClass X]
    {P : Measure (S × (ℕ → M))} [IsProbabilityMeasure P] {v : X → S → ℝ}
    (hv : ∀ x, Integrable (fun ω : S × (ℕ → M) => v x ω.1) P) {t : ℕ}
    {ζ : S × (ℕ → M) → X} (hζ : Measurable[messageFiltration S M t] ζ)
    {A : Set (S × (ℕ → M))} (hA : MeasurableSet[messageFiltration S M t] A) :
    IntegrableOn (fun ω => condUtility P v t (ζ ω) ω) A P ∧
      IntegrableOn (fun ω => v (ζ ω) ω.1) A P ∧
      ∫ ω in A, condUtility P v t (ζ ω) ω ∂P = ∫ ω in A, v (ζ ω) ω.1 ∂P := by
  classical
  have := Fintype.ofFinite X
  have hle := (messageFiltration S M).le t
  have hB : ∀ x, MeasurableSet[messageFiltration S M t] (ζ ⁻¹' {x}) := fun x =>
    hζ (measurableSet_singleton x)
  have hsum : ∀ F : X → S × (ℕ → M) → ℝ, (fun ω => F (ζ ω) ω) =
      fun ω => ∑ x, (ζ ⁻¹' {x}).indicator (F x) ω := by
    intro F
    funext ω
    rw [Finset.sum_eq_single (ζ ω)]
    · rw [Set.indicator_of_mem]; rfl
    · intro x _ hx
      have hx' : ω ∉ ζ ⁻¹' {x} := fun h => hx (h : ζ ω = x).symm
      exact Set.indicator_of_notMem hx' (F x)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUi : ∀ x, Integrable (condUtility P v t x) P := fun x => integrable_condExp
  have hi1 : ∀ x, IntegrableOn ((ζ ⁻¹' {x}).indicator (condUtility P v t x)) A P := fun x =>
    ((hUi x).indicator (hle _ (hB x))).integrableOn
  have hi2 : ∀ x, IntegrableOn ((ζ ⁻¹' {x}).indicator fun ω : S × (ℕ → M) => v x ω.1) A P :=
    fun x => ((hv x).indicator (hle _ (hB x))).integrableOn
  have e1 := hsum (condUtility P v t)
  have e2 := hsum fun x ω => v x ω.1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact integrable_finsetSum _ fun x _ => hi1 x
  · rw [e2]; exact integrable_finsetSum _ fun x _ => hi2 x
  · rw [e1, e2, integral_finsetSum _ fun x _ => hi1 x, integral_finsetSum _ fun x _ => hi2 x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [setIntegral_indicator (hle _ (hB x)), setIntegral_indicator (hle _ (hB x))]
    exact setIntegral_condExp hle (hv x) (hA.inter (hB x))

/-- **Speed-accuracy trade-off with forced stopping** (Strzalecki, pp. 120-121). If the agent is
forced to choose at time `t`, the expected utility of the optimal choice is nondecreasing in `t`,
for any state space, any messages and any finite menu. If the utility is one for the correct choice
and zero otherwise, this is the probability of a correct choice. -/
theorem claim_9_1_forced_accuracy [Finite X] [MeasurableSingletonClass X]
    {P : Measure (S × (ℕ → M))} [IsProbabilityMeasure P] {v : X → S → ℝ}
    (hv : ∀ x, Integrable (fun ω : S × (ℕ → M) => v x ω.1) P) {χ : ℕ → S × (ℕ → M) → X}
    (hχ : IsChoiceRule P v χ) : Monotone fun t => ∫ ω, v (χ t ω) ω.1 ∂P := by
  intro s t hst
  have h1 := setIntegral_condUtility hv
    ((hχ s).1.mono ((messageFiltration S M).mono hst) le_rfl) MeasurableSet.univ
  have h2 := setIntegral_condUtility hv (hχ t).1 MeasurableSet.univ
  simp only [Measure.restrict_univ, integrableOn_univ] at h1 h2
  change ∫ ω, v (χ s ω) ω.1 ∂P ≤ ∫ ω, v (χ t ω) ω.1 ∂P
  rw [← h1.2.2, ← h2.2.2]
  refine integral_mono_ae h1.1 h2.1 ?_
  filter_upwards [(hχ t).2] with ω hω
  exact hω _

/-- **Accuracy in the Wald model** (Strzalecki, pp. 121 and 125). Under the rule
`min {t : |L_t| ≥ k}` the choices made at any time `t` are correct with probability at least
`e^k / (1 + e^k)`, for early and for late choices alike. (In discrete time the log odds can jump
over the boundary, so that the exact probability may depend on `t`.) -/
theorem claim_9_1_wald_accuracy (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {χ : ℕ → Bool × (ℕ → ℝ) → Bool} (hχ : IsChoiceRule (waldLaw η hσ p) matchUtility χ) (k : ℝ)
    (t : ℕ) :
    Real.exp k / (1 + Real.exp k) * (waldLaw η hσ p).real
        {ω | firstTime (fun t ω => k ≤ |waldLogOdds η σ p t ω|) ω = t} ≤
      (waldLaw η hσ p).real {ω | χ t ω = ω.1 ∧
        firstTime (fun t ω => k ≤ |waldLogOdds η σ p t ω|) ω = t} := by
  have : IsProbabilityMeasure (waldLaw η hσ p) :=
    isProbabilityMeasure_iidLaw (normalPair η hσ) h0.le h1.le
  set τ := firstTime fun (t : ℕ) (ω : Bool × (ℕ → ℝ)) => k ≤ |waldLogOdds η σ p t ω| with hτ
  have hst : IsStoppingTime (messageFiltration Bool ℝ) τ := by
    refine isStoppingTime_firstTime fun n => ?_
    have h2 : (fun ω => waldLogOdds η σ p n ω) = fun ω => Real.log
        (belief (normalPair η hσ) p n ω / (1 - belief (normalPair η hσ) p n ω)) :=
      funext fun ω => (logOdds_eq η hσ h0 h1 n ω).symm
    have h3 : Measurable fun q : ℝ => |Real.log (q / (1 - q))| := by fun_prop
    have h4 := (h3.comp (measurable_belief_filtration (normalPair η hσ) p n))
      (measurableSet_Ici (a := k))
    have h5 : {ω | k ≤ |waldLogOdds η σ p n ω|} =
        ((fun q : ℝ => |Real.log (q / (1 - q))|) ∘ belief (normalPair η hσ) p n) ⁻¹'
          Set.Ici k := by
      ext ω
      change k ≤ |waldLogOdds η σ p n ω| ↔ _
      rw [← logOdds_eq η hσ h0 h1]
      rfl
    rw [h5]
    exact h4
  have hA : MeasurableSet[messageFiltration Bool ℝ t] {ω | τ ω = (t : WithTop ℕ)} :=
    hst.measurableSet_eq t
  have hA' : MeasurableSet {ω | τ ω = (t : WithTop ℕ)} := (messageFiltration Bool ℝ).le t _ hA
  have hv : ∀ x, Integrable (fun ω : Bool × (ℕ → ℝ) => matchUtility x ω.1) (waldLaw η hσ p) :=
    fun x => integrable_of_bounded_iidLaw _ h0.le h1.le
      ((measurable_of_countable (matchUtility x)).comp measurable_fst) (C := 1) fun ω => by
        unfold matchUtility; split_ifs <;> simp
  obtain ⟨hi1, hi2, he⟩ := setIntegral_condUtility hv (hχ t).1 hA
  have hχm : Measurable (χ t) := (hχ t).1.mono ((messageFiltration Bool ℝ).le t) le_rfl
  have hC : MeasurableSet {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1} :=
    measurableSet_eq_fun hχm measurable_fst
  have e1 : ∫ ω in {ω | τ ω = (t : WithTop ℕ)}, matchUtility (χ t ω) ω.1 ∂(waldLaw η hσ p) =
      (waldLaw η hσ p).real {ω | χ t ω = ω.1 ∧ τ ω = t} := by
    have h2 : (fun ω : Bool × (ℕ → ℝ) => matchUtility (χ t ω) ω.1) =
        {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1}.indicator fun _ => (1 : ℝ) := by
      funext ω
      by_cases h : χ t ω = ω.1
      · rw [Set.indicator_of_mem (show ω ∈ {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1} from h)]
        simp only [matchUtility, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω : Bool × (ℕ → ℝ) | χ t ω = ω.1} from h)]
        have h' : ω.1 ≠ χ t ω := fun h2 => h h2.symm
        simp only [matchUtility, h', ↓reduceIte]
    rw [h2, setIntegral_indicator hC, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rfl
  have e2 : ∫ _ω in {ω | τ ω = (t : WithTop ℕ)}, Real.exp k / (1 + Real.exp k)
      ∂(waldLaw η hσ p) = Real.exp k / (1 + Real.exp k) *
        (waldLaw η hσ p).real {ω | τ ω = (t : WithTop ℕ)} := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← e1, ← he, ← e2]
  refine setIntegral_mono_on_ae (integrable_const _).integrableOn hi1 hA' ?_
  filter_upwards [condUtility_choice (normalPair η hσ) h0.le h1.le hχ] with ω h2 h3
  unfold waldLaw
  rw [h2 t]
  have hb := belief_pos (S := normalPair η hσ) (shiftDensity_pos _ _) (shiftDensity_pos _ _)
    h0 h1 t ω
  have hb2 := sub_pos.2 hb.2
  have h4 : k ≤ |waldLogOdds η σ p t ω| := ((firstTime_eq_iff _ ω t).1 h3).1
  rw [← logOdds_eq η hσ h0 h1] at h4
  have h5 := (abs_logOdds_ge_iff hb.1 hb.2 (Real.exp_pos (-k))).1 (by
    rw [Real.log_exp, neg_neg]; exact h4)
  have hk := Real.exp_pos k
  have h6 : ∀ q : ℝ, 1 - q ≤ Real.exp (-k) * q → Real.exp k / (1 + Real.exp k) ≤ q := by
    intro q hq
    rw [Real.exp_neg] at hq
    have h7 := mul_le_mul_of_nonneg_left hq hk.le
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at h7
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold stopValue
  rcases h5 with h5 | h5
  · exact (h6 _ h5).trans (le_max_left _ _)
  · refine (h6 _ ?_).trans (le_max_right _ _)
    rw [sub_sub_cancel]
    exact h5

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Race models

Strzalecki, *Stochastic Choice Theory*, Section 9.7.3 (pp. 132-133). Every option `x` of a finite
menu is associated with a random time `T x`, for example the time at which its evidence reaches a
boundary, and the agent chooses the option whose time comes first.

* `raceLaw`: the joint distribution of the choice and the response time;
* `raceLaw_apply`: its values for independent times;
* `raceLaw_choiceGiven`: the conditional choice probabilities for times with densities;
* `claim_9_7_static_aru`: the choices of a race are those of an additive random utility model whose
  shocks may depend on the utility;
* `claim_9_7_linear_vacuous`: linear accumulators without parametric assumptions generate every
  joint distribution of choice and response time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- The agent chooses an option whose time comes first (Strzalecki, p. 133). -/
def IsRaceChoice {A Ω : Type*} (T : A → Ω → ℝ) (χ : Ω → A) : Prop :=
  ∀ ω y, T (χ ω) ω ≤ T y ω

/-- The joint distribution of the choice and the response time in a race. -/
noncomputable def raceLaw (P : Measure Ω) (T : A → Ω → ℝ) (χ : Ω → A) : Measure (A × ℝ) :=
  P.map fun ω => (χ ω, T (χ ω) ω)

/-- There is a measurable choice of an option whose time comes first. -/
theorem exists_raceChoice [Finite A] [Nonempty A] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) :
    ∃ χ : Ω → A, Measurable χ ∧ IsRaceChoice T χ := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨a0⟩ := (inferInstance : Nonempty A)
  set e : ℕ → A := fun k => if h : k < Fintype.card A then (Fintype.equivFin A).symm ⟨k, h⟩ else a0
    with he
  have hsurj : ∀ x, ∃ k, e k = x := fun x => ⟨Fintype.equivFin A x, by
    simp only [he, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]⟩
  have hex : ∀ ω, ∃ k, ∀ y, T (e k) ω ≤ T y ω := fun ω => by
    obtain ⟨x, hx⟩ := Finite.exists_min fun x => T x ω
    obtain ⟨k, hk⟩ := hsurj x
    exact ⟨k, hk ▸ hx⟩
  refine ⟨fun ω => e (Nat.find (hex ω)), ?_, fun ω => Nat.find_spec (hex ω)⟩
  refine (measurable_from_top (f := e)).comp (measurable_find hex fun k => ?_)
  have : {ω | ∀ y, T (e k) ω ≤ T y ω} = ⋂ y, {ω | T (e k) ω ≤ T y ω} := by
    ext ω; simp only [Set.mem_iInter]; rfl
  rw [this]
  exact MeasurableSet.iInter fun y => measurableSet_le (hT _) (hT _)

theorem measurable_race [Countable A] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) {χ : Ω → A}
    [MeasurableSingletonClass A] (hχ : Measurable χ) :
    Measurable fun ω => (χ ω, T (χ ω) ω) := by
  have : Measurable (Function.uncurry T) := measurable_from_prod_countable_right hT
  exact hχ.prodMk (this.comp (hχ.prodMk measurable_id))

theorem isProbabilityMeasure_raceLaw (P : Measure Ω) [IsProbabilityMeasure P] (T : A → Ω → ℝ)
    (χ : Ω → A) : IsProbabilityMeasure (raceLaw P T χ) := by
  unfold raceLaw
  infer_instance

omit [MeasurableSpace A] in
/-- The probability that the time of `x` is in `B` and comes before all others. -/
theorem race_first [Fintype A] [DecidableEq A] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P) (x : A) {B : Set ℝ}
    (hB : MeasurableSet B) {R : ℝ → Set ℝ} (hR : MeasurableSet {q : ℝ × ℝ | q.2 ∈ R q.1}) :
    P {ω | T x ω ∈ B ∧ ∀ y ∈ Finset.univ.erase x, T y ω ∈ R (T x ω)} =
      ∫⁻ t in B, ∏ y ∈ Finset.univ.erase x, P.map (T y) (R t) ∂(P.map (T x)) := by
  set s : Finset A := Finset.univ.erase x
  set Y : Ω → s → ℝ := fun ω y => T y ω with hY
  have hYm : Measurable Y := measurable_pi_iff.2 fun y => hT y
  have hRt : ∀ t, MeasurableSet (R t) := fun t => measurable_prodMk_left (x := t) hR
  have hd : Disjoint ({x} : Finset A) s := by simp [s]
  have h1 : IndepFun (T x) Y P :=
    (hind.indepFun_finset {x} s hd hT).comp (φ := fun g : ({x} : Finset A) → ℝ =>
      g ⟨x, Finset.mem_singleton_self x⟩) (ψ := id) (measurable_pi_apply _) measurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hT x).aemeasurable hYm.aemeasurable).1 h1
  set E : Set (ℝ × (s → ℝ)) := {q | q.1 ∈ B ∧ ∀ y, q.2 y ∈ R q.1} with hE
  have hEm : MeasurableSet E := by
    have : E = (Prod.fst ⁻¹' B) ∩ ⋂ y : s, (fun q : ℝ × (s → ℝ) => (q.1, q.2 y)) ⁻¹'
        {q : ℝ × ℝ | q.2 ∈ R q.1} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [this]
    refine (measurable_fst hB).inter (MeasurableSet.iInter fun y => ?_)
    exact (measurable_fst.prodMk ((measurable_pi_apply y).comp measurable_snd)) hR
  have h3 : P {ω | T x ω ∈ B ∧ ∀ y ∈ s, T y ω ∈ R (T x ω)} =
      (P.map fun ω => (T x ω, Y ω)) E := by
    rw [Measure.map_apply ((hT x).prodMk hYm) hEm]
    congr 1
    ext ω
    simp only [Set.mem_preimage]
    exact and_congr Iff.rfl ⟨fun h y => h y y.2, fun h y hy => h ⟨y, hy⟩⟩
  rw [h3, h2, Measure.prod_apply hEm, ← lintegral_indicator hB]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ B
  · rw [Set.indicator_of_mem ht, Measure.map_apply hYm (measurable_prodMk_left hEm)]
    have h4 : Y ⁻¹' (Prod.mk t ⁻¹' E) = ⋂ y ∈ s, T y ⁻¹' R t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun h y hy => h.2 ⟨y, hy⟩, fun h => ⟨ht, fun y => h y y.2⟩⟩
    rw [h4, hind.measure_inter_preimage_eq_mul s fun y _ => hRt t]
    exact Finset.prod_congr rfl fun y _ => (Measure.map_apply (hT y) (hRt t)).symm
  · rw [Set.indicator_of_notMem ht]
    have : Prod.mk t ⁻¹' E = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h => ht h.1
    rw [this, measure_empty]

/-- **The law of a race** with independent times that have no atoms: the probability that `x` is
chosen at a time in `B` is the integral over `B` of the probability that all other times come later,
with respect to the law of the time of `x`. -/
theorem raceLaw_apply [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hna : ∀ x t, P.map (T x) {t} = 0) {χ : Ω → A} (hχ : Measurable χ) (hrace : IsRaceChoice T χ)
    (x : A) {B : Set ℝ} (hB : MeasurableSet B) :
    raceLaw P T χ ({x} ×ˢ B) =
      ∫⁻ t in B, ∏ y ∈ Finset.univ.erase x, P.map (T y) (Set.Ioi t) ∂(P.map (T x)) := by
  have hlo := race_first hT hind x hB (R := Set.Ioi)
    (measurableSet_lt measurable_fst measurable_snd)
  have hhi := race_first hT hind x hB (R := Set.Ici)
    (measurableSet_le measurable_fst measurable_snd)
  have heq : ∀ t, ∏ y ∈ Finset.univ.erase x, P.map (T y) (Set.Ici t) =
      ∏ y ∈ Finset.univ.erase x, P.map (T y) (Set.Ioi t) := fun t =>
    Finset.prod_congr rfl fun y _ => by
      have : NullSingletonClass (P.map (T y)) := ⟨hna y⟩
      exact measure_congr Ioi_ae_eq_Ici.symm
  simp only [heq] at hhi
  rw [raceLaw, Measure.map_apply (measurable_race hT hχ) ((measurableSet_singleton x).prod hB)]
  refine le_antisymm ?_ ?_
  · rw [← hhi]
    refine measure_mono fun ω hω => ?_
    obtain ⟨h1, h2⟩ : χ ω = x ∧ T (χ ω) ω ∈ B := hω
    subst h1
    exact ⟨h2, fun y _ => hrace ω y⟩
  · rw [← hlo]
    refine measure_mono fun ω hω => ?_
    obtain ⟨h1, h2⟩ := hω
    have h3 : χ ω = x := by
      by_contra hcon
      exact absurd (hrace ω x) (not_le.2 (h2 (χ ω) (Finset.mem_erase.2 ⟨hcon, Finset.mem_univ _⟩)))
    refine ⟨h3, ?_⟩
    change T (χ ω) ω ∈ B
    rw [h3]
    exact h1

/-- The weight of `x` at time `t` in a race: the density of the time of `x` times the probability
that the other times come later. -/
noncomputable def raceWeight [Fintype A] [DecidableEq A] (f G : A → ℝ → ℝ) (x : A) (t : ℝ) : ℝ :=
  f x t * ∏ y ∈ Finset.univ.erase x, G y t

/-- **A race with densities.** The times are independent with densities `f x` and survival functions
`G x`. The response time has the density `∑ raceWeight`, and any `κ` that is proportional to the
weights is a version of the conditional choice probabilities. -/
theorem raceLaw_choiceGiven [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x))
    (hind : iIndepFun T P) {f G : A → ℝ → ℝ} (hf : ∀ x, Measurable (f x))
    (hf0 : ∀ x t, 0 ≤ f x t) (hG : ∀ x, Measurable (G x)) (hG0 : ∀ x t, 0 ≤ G x t)
    (hlaw : ∀ x, P.map (T x) = volume.withDensity fun t => ENNReal.ofReal (f x t))
    (hsurv : ∀ x t, P.map (T x) (Set.Ioi t) = ENNReal.ofReal (G x t)) {χ : Ω → A}
    (hχ : Measurable χ) (hrace : IsRaceChoice T χ) :
    timeLaw (raceLaw P T χ) =
        volume.withDensity (fun t => ENNReal.ofReal (∑ x, raceWeight f G x t)) ∧
      ∀ κ : ℝ → A → ℝ, (∀ x, Measurable fun t => κ t x) → (∀ t x, 0 ≤ κ t x) →
        (∀ t x, (∑ z, raceWeight f G z t) * κ t x = raceWeight f G x t) →
        IsChoiceGiven (raceLaw P T χ) κ := by
  have hna : ∀ x t, P.map (T x) {t} = 0 := fun x t => by
    rw [hlaw, withDensity_apply _ (measurableSet_singleton t), Measure.restrict_singleton]
    simp
  have hw : ∀ x, Measurable (raceWeight f G x) := fun x =>
    (hf x).mul (Finset.measurable_prod _ fun y _ => hG y)
  have hw0 : ∀ x t, 0 ≤ raceWeight f G x t := fun x t =>
    mul_nonneg (hf0 x t) (Finset.prod_nonneg fun y _ => hG0 y t)
  have h1 : ∀ x {B : Set ℝ}, MeasurableSet B → raceLaw P T χ ({x} ×ˢ B) =
      ∫⁻ t in B, ENNReal.ofReal (raceWeight f G x t) := by
    intro x B hB
    have hGm : Measurable fun t => ∏ y ∈ Finset.univ.erase x, ENNReal.ofReal (G y t) :=
      Finset.measurable_prod _ fun y _ => (hG y).ennreal_ofReal
    rw [raceLaw_apply hT hind hna hχ hrace x hB]
    simp only [hsurv]
    rw [hlaw, setLIntegral_withDensity_eq_setLIntegral_mul _ (hf x).ennreal_ofReal hGm hB]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply, raceWeight]
    rw [ENNReal.ofReal_mul (hf0 x t), ENNReal.ofReal_prod_of_nonneg fun y _ => hG0 y t]
  have h2 : timeLaw (raceLaw P T χ) =
      volume.withDensity (fun t => ENNReal.ofReal (∑ x, raceWeight f G x t)) := by
    ext B hB
    rw [timeLaw_apply _ hB, withDensity_apply _ hB]
    have e : (Set.univ : Set A) ×ˢ B = ⋃ x : A, {x} ×ˢ B := by
      ext ⟨x, t⟩; simp
    rw [e, measure_iUnion (fun x y hxy => ?_) fun x => (measurableSet_singleton x).prod hB,
      tsum_fintype]
    · simp only [h1 _ hB]
      rw [← lintegral_finsetSum _ fun x _ => (hw x).ennreal_ofReal]
      exact lintegral_congr fun t => (ENNReal.ofReal_sum_of_nonneg fun x _ => hw0 x t).symm
    · rw [Function.onFun, Set.disjoint_left]
      rintro ⟨a, t⟩ ⟨h5, -⟩ ⟨h6, -⟩
      exact hxy (h5.symm.trans h6)
  refine ⟨h2, fun κ hκ hκ0 hκw => ⟨hκ, hκ0, fun x B hB => ?_⟩⟩
  rw [h1 x hB, h2, setLIntegral_withDensity_eq_setLIntegral_mul _
    (Finset.measurable_sum _ fun x _ => hw x).ennreal_ofReal (hκ x).ennreal_ofReal hB]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => hw0 x t), hκw]

omit [MeasurableSpace A] in
/-- **Races and additive random utility** (Strzalecki, p. 133). For any utility `v` the choices of a
race maximise `v x + ε x` for some random shocks `ε`, whose distribution in general depends
on `v`. -/
theorem claim_9_7_static_aru {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) {χ : Ω → A}
    (hrace : IsRaceChoice T χ) (v : A → ℝ) :
    ∃ ε : A → Ω → ℝ, (∀ x, Measurable (ε x)) ∧ (∀ x ω, v x + ε x ω = -T x ω) ∧
      ∀ ω y, v y + ε y ω ≤ v (χ ω) + ε (χ ω) ω := by
  refine ⟨fun x ω => -T x ω - v x, fun x => (hT x).neg.sub_const _, fun x ω => by ring,
    fun ω y => ?_⟩
  have := hrace ω y
  linarith

/-- **Linear accumulators have no predictive content without parametric assumptions** (Strzalecki,
p. 133). Every joint distribution of a choice and a positive response time comes from a race in
which the evidence for `x` is the linear path `t ↦ K x t` with a random slope `K x > 0`, and the
agent stops when the first path reaches the boundary one. The slopes may be correlated. -/
theorem claim_9_7_linear_vacuous [Countable A] [MeasurableSingletonClass A] (ρ : Measure (A × ℝ))
    (hρ : ∀ᵐ q ∂ρ, 0 < q.2) :
    ∃ (K : A → A × ℝ → ℝ) (χ : A × ℝ → A), (∀ x, Measurable (K x)) ∧ Measurable χ ∧
      (∀ x q, 0 < K x q) ∧ IsRaceChoice (fun x q => 1 / K x q) χ ∧
      (∀ x q, K x q * (1 / K x q) = 1) ∧ raceLaw ρ (fun x q => 1 / K x q) χ = ρ := by
  classical
  set s : ℝ → ℝ := fun t => if 0 < t then t else 1 with hs
  have hspos : ∀ t, 0 < s t := fun t => by simp only [hs]; split_ifs <;> linarith
  have hsm : Measurable s := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  set K : A → A × ℝ → ℝ := fun x q => if q.1 = x then 1 / s q.2 else 1 / (2 * s q.2) with hK
  have hKpos : ∀ x q, 0 < K x q := fun x q => by
    have := hspos q.2
    simp only [hK]; split_ifs <;> positivity
  refine ⟨K, Prod.fst, fun x => ?_, measurable_fst, hKpos, fun q y => ?_,
    fun x q => mul_one_div_cancel (hKpos x q).ne', ?_⟩
  · exact Measurable.ite (measurable_fst (measurableSet_singleton x))
      ((hsm.comp measurable_snd).const_div 1)
      (((hsm.comp measurable_snd).const_mul 2).const_div 1)
  · have := hspos q.2
    simp only [hK, ↓reduceIte, one_div_one_div]
    split_ifs
    · rw [one_div_one_div]
    · rw [one_div_one_div]; linarith
  · unfold raceLaw
    have h : (fun q : A × ℝ => (q.1, 1 / K q.1 q)) =ᵐ[ρ] id := by
      filter_upwards [hρ] with q hq
      simp only [hK, hs, hq, ↓reduceIte, one_div_one_div]
      rfl
    rw [Measure.map_congr h, Measure.map_id]

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Poisson race

Strzalecki, *Stochastic Choice Theory*, Example 9.14 (p. 132), Appendix A.9.1 (p. 174) and
footnote 17 (pp. 132-133). The evidence for every option `x` is a Poisson process with intensity
`w x`, the processes are independent, and the agent chooses the option whose process first reaches
the value `n + 1`.

* `erlangSum`: the partial sum of the exponential series, which gives the survival function of the
  time at which a Poisson process reaches `n + 1`;
* `hitTime_law`: this time has a gamma law, by the marginal laws of the process;
* `poissonRace`: the conditional choice probabilities for every boundary;
* `example_9_14`: with the boundary one, choice and time are independent, the choice is logit and
  the time is exponential;
* `calculation_A_9_1`, `calculation_A_9_1_sum`, `calculation_A_9_1_first`: Appendix A.9.1;
* `footnote_17`: with a boundary above one accuracy is strictly decreasing in time;
* `footnote_17_more_options`: with the boundary one more options reduce the expected time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Nat

/-- The partial sum `1 + u + ... + u^n / n!` of the exponential series. -/
noncomputable def erlangSum (n : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), u ^ j / (j ! : ℝ)

theorem erlangSum_zero (u : ℝ) : erlangSum 0 u = 1 := by simp [erlangSum]

theorem erlangSum_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < erlangSum n u := by
  unfold erlangSum
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1)! : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

theorem continuous_erlangSum (n : ℕ) : Continuous (erlangSum n) := by
  unfold erlangSum
  fun_prop

theorem hasDerivAt_erlangSum (n : ℕ) (u : ℝ) :
    HasDerivAt (erlangSum n) (erlangSum n u - u ^ n / (n ! : ℝ)) u := by
  induction n with
  | zero =>
    have h : erlangSum 0 = fun _ => (1 : ℝ) := funext erlangSum_zero
    rw [erlangSum_zero, h]
    simpa using hasDerivAt_const u (1 : ℝ)
  | succ n ih =>
    have h : erlangSum (n + 1) = fun u => erlangSum n u + u ^ (n + 1) / ((n + 1)! : ℝ) := by
      funext u; exact Finset.sum_range_succ _ _
    have h2 := ih.add ((hasDerivAt_pow (n + 1) u).div_const ((n + 1)! : ℝ))
    rw [h]
    refine h2.congr_deriv ?_
    have hf : ((n + 1)! : ℝ) = (n + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (n ! : ℝ) ≠ 0 := by positivity
    have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    rw [hf]
    push_cast
    field_simp
    ring

/-- The survival function of the time at which a Poisson process with intensity `w` reaches
`n + 1`: the probability of at most `n` jumps up to time `t`. -/
noncomputable def erlangSurvival (n : ℕ) (w t : ℝ) : ℝ :=
  Real.exp (-(w * max t 0)) * erlangSum n (w * max t 0)

theorem erlangSurvival_pos (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (t : ℝ) : 0 < erlangSurvival n w t :=
  mul_pos (Real.exp_pos _) (erlangSum_pos n (mul_nonneg hw (le_max_right _ _)))

theorem measurable_erlangSurvival (n : ℕ) (w : ℝ) : Measurable (erlangSurvival n w) := by
  have := (continuous_erlangSum n).measurable
  unfold erlangSurvival
  fun_prop

theorem gammaPDFReal_nat (n : ℕ) {w : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    gammaPDFReal ((n : ℝ) + 1) w t = w ^ (n + 1) / (n ! : ℝ) * t ^ n * Real.exp (-(w * t)) := by
  unfold gammaPDFReal
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
  have : w ^ ((n : ℝ) + 1) = w ^ (n + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  simp only [ht, ↓reduceIte, this]

/-- The upper tail of the gamma law with an integer shape parameter. -/
theorem gammaMeasure_Ioi (n : ℕ) {w : ℝ} (hw : 0 < w) (t : ℝ) :
    gammaMeasure ((n : ℝ) + 1) w (Set.Ioi t) = ENNReal.ofReal (erlangSurvival n w t) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprob := isProbabilityMeasure_gammaMeasure hn hw
  have key : ∀ s : ℝ, 0 ≤ s → gammaMeasure ((n : ℝ) + 1) w (Set.Ioi s) =
      ENNReal.ofReal (Real.exp (-(w * s)) * erlangSum n (w * s)) := by
    intro s hs
    set g : ℝ → ℝ := fun u => -(Real.exp (-(w * u)) * erlangSum n (w * u)) with hg
    have hd : ∀ u ∈ Set.Ici s, HasDerivAt g (gammaPDFReal ((n : ℝ) + 1) w u) u := by
      intro u hu
      have h1 : HasDerivAt (fun u => w * u) w u := by
        simpa using (hasDerivAt_id u).const_mul w
      have h2 := ((h1.fun_neg.exp).mul ((hasDerivAt_erlangSum n (w * u)).comp u h1)).neg
      refine h2.congr_deriv ?_
      rw [gammaPDFReal_nat n (hs.trans hu)]
      simp only [Function.comp_apply]
      rw [mul_pow]
      ring
    have hlim : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => w * u) atTop atTop := tendsto_id.const_mul_atTop hw
      have h2 : Tendsto (fun y : ℝ => Real.exp (-y) * erlangSum n y) atTop (𝓝 0) := by
        unfold erlangSum
        simp only [Finset.mul_sum]
        rw [← Finset.sum_const_zero (s := Finset.range (n + 1))]
        refine tendsto_finsetSum _ fun j _ => ?_
        have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j ! : ℝ)
        rw [zero_div] at h3
        exact h3.congr fun y => by ring
      have h4 := (h2.comp h1).neg
      rw [neg_zero] at h4
      exact h4
    have hnn : ∀ u ∈ Set.Ioi s, 0 ≤ gammaPDFReal ((n : ℝ) + 1) w u := fun u _ =>
      gammaPDFReal_nonneg hn hw u
    have h5 := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim
    have h6 := integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
    unfold gammaMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    unfold gammaPDF
    rw [← ofReal_integral_eq_lintegral_ofReal h6
      (ae_of_all _ fun u => gammaPDFReal_nonneg hn hw u), h5]
    congr 1
    simp only [hg]
    ring
  rcases le_or_gt 0 t with ht | ht
  · rw [key t ht, erlangSurvival, max_eq_left ht]
  · have h0 := key 0 le_rfl
    have e : Real.exp (-(w * 0)) * erlangSum n (w * 0) = 1 := by
      simp [erlangSum, Finset.sum_range_succ']
    rw [erlangSurvival, max_eq_right ht.le, e, ENNReal.ofReal_one]
    rw [e, ENNReal.ofReal_one] at h0
    exact le_antisymm prob_le_one (h0 ▸ measure_mono (Set.Ioi_subset_Ioi ht.le))

/-- The conditional probability of choosing `x` at time `t` in the race to `n + 1`. -/
noncomputable def erlangShare {A : Type*} [Fintype A] (n : ℕ) (w : A → ℝ) (t : ℝ) (x : A) : ℝ :=
  (w x ^ (n + 1) / erlangSum n (w x * max t 0)) /
    ∑ z, w z ^ (n + 1) / erlangSum n (w z * max t 0)

variable {A Ω : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace Ω]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem erlangWeight_eq [DecidableEq A] (n : ℕ) {w : A → ℝ} (hw : ∀ x, 0 < w x) (x : A) {t : ℝ}
    (ht : 0 ≤ t) :
    raceWeight (fun x => gammaPDFReal ((n : ℝ) + 1) (w x)) (fun x => erlangSurvival n (w x)) x t =
      t ^ n / (n ! : ℝ) * (∏ y, erlangSurvival n (w y) t) *
        (w x ^ (n + 1) / erlangSum n (w x * max t 0)) := by
  have hE := erlangSum_pos n (mul_nonneg (hw x).le ht)
  unfold raceWeight
  beta_reduce
  rw [← Finset.mul_prod_erase Finset.univ (fun y => erlangSurvival n (w y) t) (Finset.mem_univ x),
    gammaPDFReal_nat n ht]
  have : erlangSurvival n (w x) t = Real.exp (-(w x * t)) * erlangSum n (w x * t) := by
    rw [erlangSurvival, max_eq_left ht]
  rw [this, max_eq_left ht]
  field_simp

/-- **The race of gamma times**: independent times with the law of the time at which a Poisson
process with intensity `w x` reaches `n + 1`. -/
theorem erlangRace (n : ℕ) {P : Measure Ω} [IsProbabilityMeasure P] {w : A → ℝ}
    (hw : ∀ x, 0 < w x) {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hlaw : ∀ x, P.map (T x) = gammaMeasure ((n : ℝ) + 1) (w x)) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice T χ) : IsChoiceGiven (raceLaw P T χ) (erlangShare n w) := by
  classical
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨-, h⟩ := raceLaw_choiceGiven (f := fun x => gammaPDFReal ((n : ℝ) + 1) (w x))
    (G := fun x => erlangSurvival n (w x)) hT hind (fun x => measurable_gammaPDFReal _ _)
    (fun x t => gammaPDFReal_nonneg hn (hw x) t) (fun x => measurable_erlangSurvival n (w x))
    (fun x t => (erlangSurvival_pos n (hw x).le t).le) hlaw
    (fun x t => by rw [hlaw, gammaMeasure_Ioi n (hw x)]) hχ hrace
  have hpos : ∀ t z, 0 < w z ^ (n + 1) / erlangSum n (w z * max t 0) := fun t z =>
    div_pos (pow_pos (hw z) _) (erlangSum_pos n (mul_nonneg (hw z).le (le_max_right _ _)))
  refine h _ (fun x => ?_) (fun t x => ?_) (fun t x => ?_)
  · have hm : ∀ z, Measurable fun t : ℝ => w z ^ (n + 1) / erlangSum n (w z * max t 0) :=
      fun z => ((continuous_erlangSum n).measurable.comp
        ((measurable_id.max measurable_const).const_mul (w z))).const_div _
    exact (hm x).div (Finset.measurable_sum _ fun z _ => hm z)
  · exact div_nonneg (hpos t x).le (Finset.sum_nonneg fun z _ => (hpos t z).le)
  · rcases le_or_gt 0 t with ht | ht
    · simp only [erlangWeight_eq n hw _ ht, erlangShare]
      rw [← Finset.mul_sum, mul_assoc, mul_div_cancel₀]
      exact (Finset.sum_pos (fun z _ => hpos t z) ⟨x, Finset.mem_univ x⟩).ne'
    · have h0 : ∀ z, raceWeight (fun x => gammaPDFReal ((n : ℝ) + 1) (w x))
          (fun x => erlangSurvival n (w x)) z t = 0 := fun z => by
        unfold raceWeight gammaPDFReal
        simp only [not_le.2 ht, ↓reduceIte, zero_mul]
      simp only [h0, Finset.sum_const_zero, zero_mul]

/-- The law of the response time when the boundary is one: exponential with the sum of the
intensities. -/
theorem exponentialRace_time {P : Measure Ω} [IsProbabilityMeasure P] {w : A → ℝ}
    (hw : ∀ x, 0 < w x) {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hlaw : ∀ x, P.map (T x) = expMeasure (w x)) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice T χ) : timeLaw (raceLaw P T χ) = expMeasure (∑ x, w x) := by
  classical
  have hlaw' : ∀ x, P.map (T x) = gammaMeasure (((0 : ℕ) : ℝ) + 1) (w x) := fun x => by
    rw [hlaw, expMeasure, Nat.cast_zero, zero_add]
  have hn : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by positivity
  obtain ⟨h, -⟩ := raceLaw_choiceGiven (f := fun x => gammaPDFReal (((0 : ℕ) : ℝ) + 1) (w x))
    (G := fun x => erlangSurvival 0 (w x)) hT hind (fun x => measurable_gammaPDFReal _ _)
    (fun x t => gammaPDFReal_nonneg hn (hw x) t) (fun x => measurable_erlangSurvival 0 (w x))
    (fun x t => (erlangSurvival_pos 0 (hw x).le t).le) hlaw'
    (fun x t => by rw [hlaw', gammaMeasure_Ioi 0 (hw x)]) hχ hrace
  have e : expMeasure (∑ x, w x) = volume.withDensity
      fun t => ENNReal.ofReal (gammaPDFReal (((0 : ℕ) : ℝ) + 1) (∑ x, w x) t) := by
    rw [Nat.cast_zero, zero_add]
    rfl
  rw [h, e]
  congr 1
  funext t
  congr 1
  rcases le_or_gt 0 t with ht | ht
  · simp only [erlangWeight_eq 0 hw _ ht, erlangSum_zero]
    rw [← Finset.mul_sum, gammaPDFReal_nat 0 ht]
    simp only [erlangSurvival, erlangSum_zero, max_eq_left ht, mul_one]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one, zero_add,
      pow_one]
    ring
  · unfold raceWeight gammaPDFReal
    simp only [not_le.2 ht, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- **The exponential race** (Strzalecki, Appendix A.9.1, p. 174). If the times are independent and
exponential with parameters `w x > 0`, then the choice and the response time are independent, the
probability of `x` is of the Luce form `w x / ∑ w y`, and the response time is exponential with
parameter `∑ w y`. -/
theorem calculation_A_9_1 {P : Measure Ω} [IsProbabilityMeasure P] {w : A → ℝ}
    (hw : ∀ x, 0 < w x) {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hlaw : ∀ x, P.map (T x) = expMeasure (w x)) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice T χ) :
    raceLaw P T χ = (choiceLaw (raceLaw P T χ)).prod (timeLaw (raceLaw P T χ)) ∧
      (∀ x, (choiceLaw (raceLaw P T χ)).real {x} = w x / ∑ y, w y) ∧
      timeLaw (raceLaw P T χ) = expMeasure (∑ y, w y) ∧
      IsChoiceGiven (raceLaw P T χ) fun _ x => w x / ∑ y, w y := by
  have h := erlangRace 0 hw hT hind (fun x => by
    rw [hlaw, expMeasure, Nat.cast_zero, zero_add]) hχ hrace
  have e : erlangShare 0 w = fun _ x => w x / ∑ y, w y := by
    funext t x
    simp only [erlangShare, erlangSum_zero, zero_add, pow_one, div_one]
  rw [e] at h
  have := isProbabilityMeasure_raceLaw P T χ
  obtain ⟨h1, h2⟩ := isChoiceGiven_const h
  exact ⟨h1, h2, exponentialRace_time hw hT hind hlaw hχ hrace, h⟩

omit [Fintype A] [MeasurableSingletonClass A] in
/-- Exponential races exist: for all positive parameters there are independent exponential times and
a measurable choice of the first one. -/
theorem exists_erlangRace [Finite A] [Nonempty A] (n : ℕ) {w : A → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ (P : Measure (A → ℝ)) (T : A → (A → ℝ) → ℝ) (χ : (A → ℝ) → A), IsProbabilityMeasure P ∧
      (∀ x, Measurable (T x)) ∧ iIndepFun T P ∧
      (∀ x, P.map (T x) = gammaMeasure ((n : ℝ) + 1) (w x)) ∧ Measurable χ ∧
      IsRaceChoice T χ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp : ∀ x, IsProbabilityMeasure (gammaMeasure ((n : ℝ) + 1) (w x)) := fun x =>
    isProbabilityMeasure_gammaMeasure hn (hw x)
  have := Fintype.ofFinite A
  have hT : ∀ x, Measurable fun g : A → ℝ => g x := fun x => measurable_pi_apply x
  obtain ⟨χ, h1, h2⟩ := exists_raceChoice hT
  refine ⟨Measure.pi fun x => gammaMeasure ((n : ℝ) + 1) (w x), fun x g => g x, χ, inferInstance,
    hT, ?_, fun x => ?_, h1, h2⟩
  · exact iIndepFun_pi (X := fun _ y => y) fun _ => aemeasurable_id
  · exact (measurePreserving_eval _ x).map_eq

/-! ## From counting processes to hitting times -/

/-- The first time at which a path of a counting process reaches the value `b`. -/
noncomputable def poissonHitTime {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b : ℕ) (ω : Ω) : ℝ :=
  ((sInf {t : ℝ≥0 | b ≤ N t ω} : ℝ≥0) : ℝ)

/-- For a nondecreasing right-continuous path that reaches `b` at some time, the first time comes
after `t` exactly when the path is below `b` at time `t`, and the path is at least `b` at the first
time. -/
theorem lt_hitTime_iff {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hmono : Monotone fun t => N t ω)
    (hrc : ∀ t, ContinuousWithinAt (fun t => N t ω) (Set.Ici t) t) {b : ℕ} (hb : ∃ t, b ≤ N t ω) :
    (∀ t : ℝ≥0, (t : ℝ) < poissonHitTime N b ω ↔ N t ω < b) ∧
      b ≤ N (sInf {t : ℝ≥0 | b ≤ N t ω}) ω := by
  set s : ℝ≥0 := sInf {t : ℝ≥0 | b ≤ N t ω} with hs
  have hmem : b ≤ N s ω := by
    have h1 : ∀ᶠ t in 𝓝[≥] s, N t ω = N s ω :=
      (hrc s).eventually (isOpen_discrete {N s ω} |>.mem_nhds rfl)
    have h2 : ∃ t ∈ {t : ℝ≥0 | b ≤ N t ω}, N t ω = N s ω := by
      obtain ⟨u, hu, hu'⟩ := mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one s) |>.1 h1
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt (s := {t : ℝ≥0 | b ≤ N t ω}) hb hu
      exact ⟨t, ht, hu' ⟨csInf_le (OrderBot.bddBelow _) ht, htu⟩⟩
    obtain ⟨t, ht, hte⟩ := h2
    exact hte ▸ ht
  refine ⟨fun t => ?_, hmem⟩
  change (t : ℝ) < (s : ℝ) ↔ _
  rw [NNReal.coe_lt_coe]
  constructor
  · intro h
    by_contra hcon
    have h1 : t ∈ {t : ℝ≥0 | b ≤ N t ω} := not_lt.1 hcon
    exact not_lt.2 (csInf_le (OrderBot.bddBelow _) h1) h
  · intro h
    by_contra hcon
    exact absurd (hmem.trans (hmono (not_lt.1 hcon))) (not_le.2 h)

/-- The probability that a Poisson variable is at most `n`. -/
theorem poisson_survival {P : Measure Ω} {N : Ω → ℕ} (hN : Measurable N) (r : ℝ≥0)
    (hlaw : P.map N = poissonMeasure r) (n : ℕ) :
    P {ω | N ω < n + 1} = ENNReal.ofReal (Real.exp (-r) * erlangSum n r) := by
  have h1 : P {ω | N ω < n + 1} = P.map N (Finset.range (n + 1) : Finset ℕ) := by
    rw [Measure.map_apply hN (Finset.measurableSet _)]
    congr 1
    ext ω; simp
  rw [h1, hlaw, ← sum_measure_singleton, erlangSum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [poissonMeasure_singleton]
    congr 1
    ring
  · intro j _; positivity

/-- A counting process whose value at each time `t` has the Poisson law with mean `w t` reaches
every value with probability one. -/
theorem poisson_reaches {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ}
    (hN : ∀ t, Measurable (N t)) {w : ℝ≥0} (hw : 0 < w)
    (hlaw : ∀ t, P.map (N t) = poissonMeasure (w * t)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∃ t, n + 1 ≤ N t ω := by
  have h1 : ∀ k : ℕ, P {ω | ¬ ∃ t, n + 1 ≤ N t ω} ≤
      ENNReal.ofReal (erlangSurvival n (w : ℝ) k) := by
    intro k
    have h2 := poisson_survival (hN k) _ (hlaw k) n
    have h3 : Real.exp (-((w * (k : ℝ≥0) : ℝ≥0) : ℝ)) * erlangSum n ((w * (k : ℝ≥0) : ℝ≥0) : ℝ) =
        erlangSurvival n (w : ℝ) k := by
      rw [erlangSurvival, max_eq_left (Nat.cast_nonneg k)]
      push_cast
      rfl
    rw [h3] at h2
    rw [← h2]
    exact measure_mono fun ω hω => not_le.1 fun h => hω ⟨k, h⟩
  have h4 : Tendsto (fun k : ℕ => ENNReal.ofReal (erlangSurvival n (w : ℝ) k)) atTop (𝓝 0) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw' : (0 : ℝ) < w := hw
    have := isProbabilityMeasure_gammaMeasure hn hw'
    have h5 : Tendsto (fun k : ℕ => gammaMeasure ((n : ℝ) + 1) w (Set.Ioi (k : ℝ))) atTop
        (𝓝 (gammaMeasure ((n : ℝ) + 1) w (⋂ k : ℕ, Set.Ioi (k : ℝ)))) := by
      refine tendsto_measure_iInter_atTop (fun k => measurableSet_Ioi.nullMeasurableSet) ?_
        ⟨0, measure_ne_top _ _⟩
      intro a b hab
      exact Set.Ioi_subset_Ioi (by exact_mod_cast hab)
    have h6 : (⋂ k : ℕ, Set.Ioi (k : ℝ)) = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge y
    rw [h6, measure_empty] at h5
    exact h5.congr fun k => gammaMeasure_Ioi n hw' k
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h4 h1)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **The hitting times of independent Poisson processes** (Strzalecki, p. 132 and Appendix A.9.1).
Only these properties of the processes are used: nondecreasing right-continuous paths, a Poisson law
with mean `w x t` at each time `t`, and independence across options. Up to probability zero the
times at which the processes reach `n + 1` are independent, with gamma laws; for `n = 0` these are
the exponential laws. -/
theorem hitTime_law {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) {w : A → ℝ≥0}
    (hw : ∀ x, 0 < w x) (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) (n : ℕ) :
    (∀ x, Measurable (poissonHitTime (N x) (n + 1))) ∧
      iIndepFun (fun x => poissonHitTime (N x) (n + 1)) P ∧
      ∀ x, P.map (poissonHitTime (N x) (n + 1)) = gammaMeasure ((n : ℝ) + 1) (w x) := by
  have hpath : ∀ x, Measurable fun ω t => N x t ω := fun x => measurable_pi_iff.2 fun t => hN x t
  -- each time is measurable for the information in its own process
  have hcm : ∀ x, Measurable[MeasurableSpace.comap (fun ω t => N x t ω) inferInstance]
      (poissonHitTime (N x) (n + 1)) := by
    intro x
    have hNc : ∀ t, Measurable[MeasurableSpace.comap (fun ω t => N x t ω) inferInstance]
        (N x t) := fun t => (measurable_pi_apply t).comp (comap_measurable fun ω t => N x t ω)
    refine @measurable_of_Ioi ℝ Ω _ _ _
      (MeasurableSpace.comap (fun ω t => N x t ω) inferInstance) _ _ _ _ fun a => ?_
    have hE : MeasurableSet[MeasurableSpace.comap (fun ω t => N x t ω) inferInstance]
        {ω | ∃ t, n + 1 ≤ N x t ω} := by
      have : {ω | ∃ t, n + 1 ≤ N x t ω} = ⋃ k : ℕ, N x k ⁻¹' Set.Ici (n + 1) := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ici]
        refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨k, hk⟩ => ⟨k, hk⟩⟩
        obtain ⟨k, hk⟩ := exists_nat_ge t
        exact ⟨k, ht.trans (hmono x ω hk)⟩
      rw [this]
      exact MeasurableSet.iUnion fun k => hNc k measurableSet_Ici
    rcases lt_or_ge a 0 with ha | ha
    · have : poissonHitTime (N x) (n + 1) ⁻¹' Set.Ioi a = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact ha.trans_le (NNReal.coe_nonneg _)
      rw [this]
      exact MeasurableSet.univ
    · have : poissonHitTime (N x) (n + 1) ⁻¹' Set.Ioi a =
          {ω | ∃ t, n + 1 ≤ N x t ω} ∩ N x ⟨a, ha⟩ ⁻¹' Set.Iio (n + 1) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Iio]
        constructor
        · intro h
          have h1 : ∃ t, n + 1 ≤ N x t ω := by
            by_contra hcon
            have h2 : {t : ℝ≥0 | n + 1 ≤ N x t ω} = ∅ :=
              Set.eq_empty_of_forall_notMem fun t ht => hcon ⟨t, ht⟩
            rw [poissonHitTime, h2, NNReal.sInf_empty] at h
            exact absurd h (not_lt.2 ha)
          exact ⟨h1, ((lt_hitTime_iff (hmono x ω) (hrc x ω) h1).1 ⟨a, ha⟩).1 h⟩
        · rintro ⟨h1, h2⟩
          exact ((lt_hitTime_iff (hmono x ω) (hrc x ω) h1).1 ⟨a, ha⟩).2 h2
      rw [this]
      exact hE.inter (hNc _ measurableSet_Iio)
  have hm : ∀ x, Measurable (poissonHitTime (N x) (n + 1)) := fun x =>
    (hcm x).mono (hpath x).comap_le le_rfl
  refine ⟨hm, ?_, fun x => ?_⟩
  · rw [iIndepFun_iff_iIndep] at hind ⊢
    exact iIndep_of_iIndep_of_le hind fun x => (hcm x).comap_le
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw' : (0 : ℝ) < w x := hw x
    have hp := isProbabilityMeasure_gammaMeasure hn hw'
    have hp' : IsProbabilityMeasure (P.map (poissonHitTime (N x) (n + 1))) :=
      inferInstance
    have htail : ∀ a : ℝ, P.map (poissonHitTime (N x) (n + 1)) (Set.Ioi a) =
        gammaMeasure ((n : ℝ) + 1) (w x) (Set.Ioi a) := by
      intro a
      rw [gammaMeasure_Ioi n hw', Measure.map_apply (hm x) measurableSet_Ioi]
      rcases lt_or_ge a 0 with ha | ha
      · have h1 : poissonHitTime (N x) (n + 1) ⁻¹' Set.Ioi a = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
          exact ha.trans_le (NNReal.coe_nonneg _)
        have h2 : erlangSurvival n (w x : ℝ) a = 1 := by
          simp [erlangSurvival, max_eq_right ha.le, erlangSum, Finset.sum_range_succ']
        rw [h1, h2, measure_univ, ENNReal.ofReal_one]
      · have h3 := poisson_survival (hN x ⟨a, ha⟩) _ (hlaw x ⟨a, ha⟩) n
        have h4 : erlangSurvival n (w x : ℝ) a =
            Real.exp (-((w x * ⟨a, ha⟩ : ℝ≥0) : ℝ)) *
              erlangSum n ((w x * ⟨a, ha⟩ : ℝ≥0) : ℝ) := by
          rw [erlangSurvival, max_eq_left ha]
          rfl
        rw [h4, ← h3]
        refine measure_congr ?_
        filter_upwards [poisson_reaches (hN x) (hw x) (hlaw x) n] with ω hω
        exact propext ((lt_hitTime_iff (hmono x ω) (hrc x ω) hω).1 ⟨a, ha⟩)
    refine Measure.eq_of_cdf _ _ ?_
    ext a
    rw [cdf_eq_real, cdf_eq_real]
    have h5 : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ.real (Set.Iic a) =
        1 - μ.real (Set.Ioi a) := fun μ _ => by
      rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
    rw [h5 _ hp', h5 _ hp, Measure.real, htail a]
    rfl

/-- **The Poisson race with an arbitrary boundary.** The processes are independent and have Poisson
marginals with intensities `w x`, and the agent chooses the option whose process reaches `n + 1`
first. The conditional choice probabilities are `erlangShare n w`. -/
theorem poissonRace {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) {w : A → ℝ≥0}
    (hw : ∀ x, 0 < w x) (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) (n : ℕ) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice (fun x => poissonHitTime (N x) (n + 1)) χ) :
    IsChoiceGiven (raceLaw P (fun x => poissonHitTime (N x) (n + 1)) χ)
      (erlangShare n fun x => (w x : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := hitTime_law hN hmono hrc hw hlaw hind n
  exact erlangRace n (fun x => hw x) h1 h2 h3 hχ hrace

/-- **Example 9.14 (Eureka Moment)** (Strzalecki, p. 132). The evidence for `x` is a Poisson process
with intensity `e^(v x)`, independent across options, and the agent stops the first time one of the
processes reaches the value 1 and picks the corresponding option. Then the joint distribution of
choice and time is a product measure, the choice probabilities are logit at every time, and the
response time is exponential with parameter `∑ e^(v y)`. -/
theorem example_9_14 {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) (v : A → ℝ)
    (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (⟨Real.exp (v x), (Real.exp_pos _).le⟩ * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice (fun x => poissonHitTime (N x) 1) χ) :
    raceLaw P (fun x => poissonHitTime (N x) 1) χ =
        (choiceLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ)).prod
          (timeLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ)) ∧
      (∀ x, (choiceLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ)).real {x} =
        Real.exp (v x) / ∑ y, Real.exp (v y)) ∧
      timeLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ) = expMeasure (∑ y, Real.exp (v y)) ∧
      IsChoiceGiven (raceLaw P (fun x => poissonHitTime (N x) 1) χ)
        fun _ x => Real.exp (v x) / ∑ y, Real.exp (v y) := by
  obtain ⟨h1, h2, h3⟩ := hitTime_law hN hmono hrc (fun x => Real.exp_pos (v x)) hlaw hind 0
  refine calculation_A_9_1 (fun x => Real.exp_pos (v x)) h1 h2 (fun x => ?_) hχ hrace
  rw [h3, expMeasure, Nat.cast_zero, zero_add]
  rfl

/-! ## Footnote 17 -/

/-- The ratio of two partial sums of the exponential series is increasing in time. -/
theorem erlangSum_cross (n : ℕ) {a c t t' : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (ht : 0 ≤ t)
    (htt : t ≤ t') :
    erlangSum n (a * t) * erlangSum n (c * t') ≤ erlangSum n (a * t') * erlangSum n (c * t) ∧
      (c < a → t < t' → n ≠ 0 →
        erlangSum n (a * t) * erlangSum n (c * t') <
          erlangSum n (a * t') * erlangSum n (c * t)) := by
  have ha : 0 ≤ a := hc.trans hca
  have ht' : 0 ≤ t' := ht.trans htt
  set F : ℕ → ℕ → ℝ := fun i j => ((a * t') ^ i / (i ! : ℝ)) * ((c * t) ^ j / (j ! : ℝ)) -
    ((a * t) ^ i / (i ! : ℝ)) * ((c * t') ^ j / (j ! : ℝ)) with hF
  have hS : erlangSum n (a * t') * erlangSum n (c * t) -
      erlangSum n (a * t) * erlangSum n (c * t') =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F i j := by
    simp only [erlangSum, Finset.sum_mul_sum, hF, Finset.sum_sub_distrib]
  have hS2 : 2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F i j =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (F i j + F j i) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i), two_mul]
  have hFF : ∀ i j, F i j + F j i = (a ^ i * c ^ j - a ^ j * c ^ i) *
      (t' ^ i * t ^ j - t ^ i * t' ^ j) / ((i ! : ℝ) * (j ! : ℝ)) := by
    intro i j
    simp only [hF, mul_pow]
    field_simp
    ring
  -- the two differences have the same sign
  have hsign : ∀ {p q : ℝ}, 0 ≤ q → q ≤ p → ∀ {i j : ℕ}, j ≤ i →
      0 ≤ p ^ i * q ^ j - p ^ j * q ^ i := by
    intro p q hq hqp i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h1 : q ^ k ≤ p ^ k := pow_le_pow_left₀ hq hqp k
    have h2 : p ^ (j + k) * q ^ j - p ^ j * q ^ (j + k) = p ^ j * q ^ j * (p ^ k - q ^ k) := by
      ring
    rw [h2]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hq.trans hqp) _) (pow_nonneg hq _))
      (sub_nonneg.2 h1)
  have hFF0 : ∀ i j, 0 ≤ F i j + F j i := by
    intro i j
    rw [hFF]
    refine div_nonneg ?_ (by positivity)
    rcases le_total j i with h | h
    · have h1 := hsign hc hca h
      have h2 := hsign ht htt h
      refine mul_nonneg h1 ?_
      linarith [mul_comm (t' ^ j) (t ^ i)]
    · have h1 := hsign hc hca h
      have h2 := hsign ht htt h
      refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
      linarith [mul_comm (t' ^ j) (t ^ i), mul_comm (t' ^ i) (t ^ j)]
  constructor
  · have : 0 ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (F i j + F j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hFF0 i j
    linarith
  · intro hca' htt' hn
    have h10 : 0 < F 1 0 + F 0 1 := by
      rw [hFF]
      simp only [pow_one, pow_zero, mul_one, one_mul, Nat.factorial_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact mul_pos (sub_pos.2 hca') (sub_pos.2 htt')
    have h1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have : 0 < ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (F i j + F j i) :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hFF0 i j)
        ⟨1, h1, Finset.sum_pos' (fun j _ => hFF0 1 j) ⟨0, h0, h10⟩⟩
    linarith

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- In the race to `n + 1 > 1` the probability of choosing the option with the highest intensity is
strictly decreasing in time, if not all intensities are equal. -/
theorem erlangShare_strictAntiOn {n : ℕ} (hn : n ≠ 0) {w : A → ℝ} (hw : ∀ x, 0 < w x) {x : A}
    (hbest : ∀ y, w y ≤ w x) (hne : ∃ y, w y < w x) :
    StrictAntiOn (fun t => erlangShare n w t x) (Set.Ici 0) := by
  intro t ht t' ht' htt
  have ht0 : (0 : ℝ) ≤ t := ht
  have ht0' : (0 : ℝ) ≤ t' := ht'
  have hE : ∀ z {s : ℝ}, 0 ≤ s → 0 < erlangSum n (w z * s) := fun z s hs =>
    erlangSum_pos n (mul_nonneg (hw z).le hs)
  have hpos : ∀ {s : ℝ}, 0 ≤ s → ∀ z, 0 < w z ^ (n + 1) / erlangSum n (w z * s) := fun hs z =>
    div_pos (pow_pos (hw z) _) (hE z hs)
  have hsum : ∀ {s : ℝ}, 0 ≤ s → 0 < ∑ z, w z ^ (n + 1) / erlangSum n (w z * s) := fun hs =>
    Finset.sum_pos (fun z _ => hpos hs z) ⟨x, Finset.mem_univ x⟩
  simp only [erlangShare, max_eq_left ht0, max_eq_left ht0']
  rw [div_lt_div_iff₀ (hsum ht0') (hsum ht0), Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ z, (w x ^ (n + 1) / erlangSum n (w x * t') *
        (w z ^ (n + 1) / erlangSum n (w z * t)) ≤
      w x ^ (n + 1) / erlangSum n (w x * t) * (w z ^ (n + 1) / erlangSum n (w z * t'))) ∧
      (w z < w x → w x ^ (n + 1) / erlangSum n (w x * t') *
        (w z ^ (n + 1) / erlangSum n (w z * t)) <
      w x ^ (n + 1) / erlangSum n (w x * t) * (w z ^ (n + 1) / erlangSum n (w z * t'))) := by
    intro z
    have h1 := erlangSum_cross n (hw z).le (hbest z) ht0 htt.le
    have hnum : 0 < w x ^ (n + 1) * w z ^ (n + 1) := mul_pos (pow_pos (hw x) _) (pow_pos (hw z) _)
    have hd1 := mul_pos (hE x ht0') (hE z ht0)
    have hd2 := mul_pos (hE x ht0) (hE z ht0')
    rw [div_mul_div_comm, div_mul_div_comm]
    exact ⟨div_le_div_of_nonneg_left hnum.le hd2 h1.1,
      fun h => div_lt_div_of_pos_left hnum hd2 (h1.2 h htt hn)⟩
  obtain ⟨y, hy⟩ := hne
  exact Finset.sum_lt_sum (fun z _ => (hterm z).1) ⟨y, Finset.mem_univ y, (hterm y).2 hy⟩

omit [Fintype A] in
/-- **Footnote 17** (Strzalecki, p. 132): if the boundary in Example 9.14 is `n + 1 > 1` and not
all options have the same intensity, accuracy is strictly decreasing: there is a version `κ` of the
conditional choice probabilities for which the probability `κ t x` of the best option `x` is
strictly decreasing in the response time `t`. -/
theorem footnote_17 [Finite A] {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) (v : A → ℝ)
    (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (⟨Real.exp (v x), (Real.exp_pos _).le⟩ * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) {n : ℕ} (hn : n ≠ 0) {χ : Ω → A}
    (hχ : Measurable χ) (hrace : IsRaceChoice (fun x => poissonHitTime (N x) (n + 1)) χ) :
    ∃ κ : ℝ → A → ℝ, IsChoiceGiven (raceLaw P (fun x => poissonHitTime (N x) (n + 1)) χ) κ ∧
      ∀ x, (∀ y, v y ≤ v x) → (∃ y, v y < v x) →
        StrictAntiOn (fun t => κ t x) (Set.Ici 0) := by
  have := Fintype.ofFinite A
  exact ⟨_, poissonRace hN hmono hrc (fun x => Real.exp_pos (v x)) hlaw hind n hχ hrace,
    fun _ hx ⟨y, hy⟩ => erlangShare_strictAntiOn hn (fun z => Real.exp_pos (v z))
      (fun z => Real.exp_le_exp.2 (hx z)) ⟨y, Real.exp_lt_exp.2 hy⟩⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Appendix A.9.1**, first step (Strzalecki, p. 174): at each time the sum of the processes has a
Poisson law, with mean `(∑ w x) t`. -/
theorem calculation_A_9_1_sum {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) {w : A → ℝ≥0}
    (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) (t : ℝ≥0) :
    P.map (fun ω => ∑ x, N x t ω) = poissonMeasure ((∑ x, w x) * t) := by
  classical
  have hind' : iIndepFun (fun x => N x t) P :=
    hind.comp (fun _ g => g t) fun _ => measurable_pi_apply t
  have key : ∀ s : Finset A, HasLaw (∑ x ∈ s, N x t) (poissonMeasure ((∑ x ∈ s, w x) * t)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by fun_prop, ?_⟩
      have h0 : (∑ x ∈ (∅ : Finset A), N x t) = fun _ => 0 := by simp; rfl
      rw [h0, Measure.map_const, measure_univ, one_smul, Finset.sum_empty, zero_mul]
      refine Measure.ext_of_singleton fun k => ?_
      rw [poissonMeasure_singleton]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [hk.ne', hk.ne]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul]
      have h1 := (hind'.indepFun_finsetSum_of_notMem (fun x => hN x t) ha).symm
      exact h1.hasLaw_add_poissonMeasure ⟨(hN a t).aemeasurable, hlaw a t⟩ ih
  have h1 := (key Finset.univ).map_eq
  rw [← h1]
  congr 1
  funext ω
  exact (Finset.sum_apply ω _ _).symm

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Appendix A.9.1**, second step (Strzalecki, p. 174): the agent stops the first time that the
sum of the processes reaches the value 1. This holds for all paths on which every process reaches
the value 1. -/
theorem calculation_A_9_1_first {Ω : Type*} {N : A → ℝ≥0 → Ω → ℕ} {χ : Ω → A}
    (hrace : IsRaceChoice (fun x => poissonHitTime (N x) 1) χ) {ω : Ω}
    (hmono : ∀ x, Monotone fun t => N x t ω)
    (hrc : ∀ x t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t)
    (hreach : ∀ x, ∃ t, 1 ≤ N x t ω) :
    poissonHitTime (fun t ω => ∑ x, N x t ω) 1 ω = poissonHitTime (N (χ ω)) 1 ω := by
  have h1 := (lt_hitTime_iff (hmono (χ ω)) (hrc (χ ω)) (hreach (χ ω))).2
  have h2 : 1 ≤ ∑ x, N x (sInf {t : ℝ≥0 | 1 ≤ N (χ ω) t ω}) ω :=
    h1.trans (Finset.single_le_sum (f := fun x => N x (sInf {t : ℝ≥0 | 1 ≤ N (χ ω) t ω}) ω)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (χ ω)))
  refine le_antisymm (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h2)) ?_
  refine NNReal.coe_le_coe.2 (le_csInf ⟨_, h2⟩ fun t ht => ?_)
  have h3 : ∃ x, 1 ≤ N x t ω := by
    by_contra hcon
    have h4 : ∑ x, N x t ω = 0 := Finset.sum_eq_zero fun x _ => by
      by_contra h5
      exact hcon ⟨x, Nat.one_le_iff_ne_zero.2 h5⟩
    have h6 : 1 ≤ ∑ x, N x t ω := ht
    omega
  obtain ⟨x, hx⟩ := h3
  have h4 : poissonHitTime (N (χ ω)) 1 ω ≤ (t : ℝ) :=
    (hrace ω x).trans (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hx))
  exact NNReal.coe_le_coe.1 h4

/-- The mean of an exponential law. -/
theorem integral_expMeasure {r : ℝ} (hr : 0 < r) : ∫ t, t ∂(expMeasure r) = 1 / r := by
  have h0 : ∫ t, t ∂(expMeasure r) = ∫ t in Set.Ioi 0, t * (r * Real.exp (-(r * t))) := by
    unfold expMeasure gammaMeasure gammaPDF
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_gammaPDFReal 1 r).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with t ht
    have ht' : t ≠ 0 := ht
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr t), smul_eq_mul]
    rcases lt_or_gt_of_ne ht' with h | h
    · rw [Set.indicator_of_notMem (fun h1 : t ∈ Set.Ioi 0 => absurd h1 (not_lt.2 h.le))]
      simp only [gammaPDFReal, not_le.2 h, ↓reduceIte, zero_mul]
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from h)]
      have := gammaPDFReal_nat 0 (w := r) h.le
      rw [Nat.cast_zero, zero_add] at this
      rw [this]
      simp
      ring
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t => -((t + 1 / r) * Real.exp (-(r * t))))
      (t * (r * Real.exp (-(r * t)))) t := by
    intro t _
    have h1 : HasDerivAt (fun u => r * u) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have h2 := (((hasDerivAt_id t).add_const (1 / r)).mul h1.fun_neg.exp).neg
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hlim : Tendsto (fun t => -((t + 1 / r) * Real.exp (-(r * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => r * u) atTop atTop := tendsto_id.const_mul_atTop hr
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).comp h1
    have h3 := (h2.mul_const (1 / r)).neg
    simp only [add_zero, zero_mul, neg_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
    field_simp
  rw [h0, integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t ht => ?_) hlim]
  · simp
  · have : (0 : ℝ) < t := ht
    positivity

/-- **Footnote 17**, second claim (Strzalecki, pp. 132-133): in Example 9.14 adding options reduces
the expected response time, which is `1 / ∑ e^(v y)`. -/
theorem footnote_17_more_options {X : Type*} (v : X → ℝ) {B C : Finset X}
    (hB : B.Nonempty) (hBC : B ⊂ C) :
    ∫ t, t ∂(expMeasure (∑ y ∈ C, Real.exp (v y))) <
      ∫ t, t ∂(expMeasure (∑ y ∈ B, Real.exp (v y))) := by
  classical
  have h1 : 0 < ∑ y ∈ B, Real.exp (v y) := Finset.sum_pos (fun y _ => Real.exp_pos _) hB
  obtain ⟨z, hz, hz'⟩ := Finset.exists_of_ssubset hBC
  have h2 : ∑ y ∈ B, Real.exp (v y) < ∑ y ∈ C, Real.exp (v y) :=
    Finset.sum_lt_sum_of_subset hBC.1 hz hz' (Real.exp_pos _) fun y _ _ => (Real.exp_pos _).le
  rw [integral_expMeasure h1, integral_expMeasure (h1.trans h2)]
  exact one_div_lt_one_div_of_lt h1 h2

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Processes with Poisson marginals exist

Example 9.14 of Strzalecki, *Stochastic Choice Theory* (p. 132) and footnote 17 are stated for
independent counting processes with nondecreasing right-continuous paths and Poisson marginal laws.
This module shows that such processes exist for all positive intensities, so that the hypotheses of
`poissonRace` and `example_9_14` can be satisfied. The process is built from one uniform random
number `u` for each option: its value at time `t` is the `u`-quantile of the Poisson law with mean
`w t`. (Independent increments are not needed for the race, and are not claimed.)
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The probability that a Poisson variable with mean `r` is at most `k`. -/
noncomputable def poissonCdf (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real (Set.Iic k)

theorem poissonCdf_eq (r : ℝ≥0) (k : ℕ) : poissonCdf r k = erlangSurvival k 1 r := by
  have h := poisson_survival (P := poissonMeasure r) (N := id) measurable_id r Measure.map_id k
  have h1 : {j : ℕ | id j < k + 1} = Set.Iic k := by
    ext j
    exact Nat.lt_succ_iff
  rw [h1] at h
  rw [poissonCdf, Measure.real, h, erlangSurvival, one_mul, max_eq_left r.coe_nonneg,
    ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.exp_pos _).le (erlangSum_pos k r.coe_nonneg).le

theorem poissonCdf_antitone (k : ℕ) : Antitone fun r => poissonCdf r k := by
  intro r r' h
  have h1 := measure_mono (μ := gammaMeasure ((k : ℝ) + 1) 1)
    (Set.Ioi_subset_Ioi (NNReal.coe_le_coe.2 h))
  rw [gammaMeasure_Ioi k one_pos, gammaMeasure_Ioi k one_pos,
    ENNReal.ofReal_le_ofReal_iff (erlangSurvival_pos k zero_le_one _).le] at h1
  change poissonCdf r' k ≤ poissonCdf r k
  rw [poissonCdf_eq, poissonCdf_eq]
  exact h1

theorem continuous_poissonCdf (k : ℕ) : Continuous fun r => poissonCdf r k := by
  have h := continuous_erlangSum k
  simp only [poissonCdf_eq]
  unfold erlangSurvival
  fun_prop

/-- The quantile path: the least `k` with `u < P(Poisson (w t) ≤ k)`. -/
noncomputable def quantilePath (w : ℝ≥0) (u : ℝ) (t : ℝ≥0) : ℕ :=
  sInf {k | u < poissonCdf (w * t) k}

theorem exists_lt_poissonCdf {u : ℝ} (hu : u < 1) (r : ℝ≥0) : ∃ k, u < poissonCdf r k := by
  have h := tendsto_measure_Iic_atTop (poissonMeasure r)
  rw [measure_univ] at h
  have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at h1
  exact (h1.eventually (lt_mem_nhds hu)).exists

theorem quantilePath_le_iff {u : ℝ} (hu : u < 1) (w t : ℝ≥0) (k : ℕ) :
    quantilePath w u t ≤ k ↔ u < poissonCdf (w * t) k := by
  have h := exists_lt_poissonCdf hu (w * t)
  refine ⟨fun h1 => ?_, fun h1 => Nat.sInf_le h1⟩
  have h2 : u < poissonCdf (w * t) (quantilePath w u t) := Nat.sInf_mem h
  exact h2.trans_le (measureReal_mono (Set.Iic_subset_Iic.2 h1))

theorem quantilePath_of_ge {u : ℝ} (hu : 1 ≤ u) (w t : ℝ≥0) : quantilePath w u t = 0 := by
  have : {k | u < poissonCdf (w * t) k} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun k hk => ?_
    have h1 : poissonCdf (w * t) k ≤ 1 := measureReal_le_one
    exact absurd (hu.trans_lt hk) (not_lt.2 h1)
  rw [quantilePath, this, Nat.sInf_empty]

theorem quantilePath_mono (w : ℝ≥0) (u : ℝ) : Monotone (quantilePath w u) := by
  intro s t hst
  rcases lt_or_ge u 1 with hu | hu
  · rw [quantilePath_le_iff hu]
    exact ((quantilePath_le_iff hu w t _).1 le_rfl).trans_le
      (poissonCdf_antitone _ (mul_le_mul_right hst w))
  · rw [quantilePath_of_ge hu, quantilePath_of_ge hu]

theorem quantilePath_rightContinuous (w : ℝ≥0) (u : ℝ) (t : ℝ≥0) :
    ContinuousWithinAt (quantilePath w u) (Set.Ici t) t := by
  rcases lt_or_ge u 1 with hu | hu
  · have h1 := (quantilePath_le_iff hu w t _).1 le_rfl
    have h2 : Continuous fun s : ℝ≥0 => poissonCdf (w * s) (quantilePath w u t) :=
      (continuous_poissonCdf _).comp (continuous_const.mul continuous_id)
    have h3 : ∀ᶠ s in 𝓝[≥] t, quantilePath w u t = quantilePath w u s := by
      filter_upwards [(h2.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h1),
        self_mem_nhdsWithin] with s hs hts
      exact le_antisymm (quantilePath_mono w u hts) ((quantilePath_le_iff hu w s _).2 hs)
    exact tendsto_const_nhds.congr' h3
  · have : quantilePath w u = fun _ => 0 := funext fun s => quantilePath_of_ge hu w s
    rw [this]
    exact continuousWithinAt_const

theorem measurable_quantilePath (w t : ℝ≥0) : Measurable fun u => quantilePath w u t := by
  refine measurable_of_Iic fun k => ?_
  have : (fun u => quantilePath w u t) ⁻¹' Set.Iic k =
      Set.Iio (poissonCdf (w * t) k) ∪ Set.Ici 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Ici]
    rcases lt_or_ge u 1 with hu | hu
    · rw [quantilePath_le_iff hu]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.2 hu)⟩
    · rw [quantilePath_of_ge hu]
      exact ⟨fun _ => Or.inr hu, fun _ => Nat.zero_le _⟩
  rw [this]
  exact measurableSet_Iio.union measurableSet_Ici

/-- The uniform law on the unit interval. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw := by
  constructor
  rw [unitLaw, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- The value of the quantile path at time `t` has the Poisson law with mean `w t`. -/
theorem quantilePath_law (w t : ℝ≥0) :
    unitLaw.map (fun u => quantilePath w u t) = poissonMeasure (w * t) := by
  have := isProbabilityMeasure_unitLaw
  refine Measure.ext_of_Iic _ _ fun k => ?_
  rw [Measure.map_apply (measurable_quantilePath w t) measurableSet_Iic, unitLaw,
    Measure.restrict_apply ((measurable_quantilePath w t) measurableSet_Iic)]
  have h1 : (fun u => quantilePath w u t) ⁻¹' Set.Iic k ∩ Set.Ico 0 1 =
      Set.Ico 0 (poissonCdf (w * t) k) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ico]
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h3, (quantilePath_le_iff h4 w t k).1 h2⟩
    · rintro ⟨h2, h3⟩
      have h4 : u < 1 := h3.trans_le measureReal_le_one
      exact ⟨(quantilePath_le_iff h4 w t k).2 h3, h2, h4⟩
  rw [h1, Real.volume_Ico, sub_zero, poissonCdf, ofReal_measureReal]

/-- **Independent processes with Poisson marginals exist**, for all positive intensities. All
hypotheses of `poissonRace` and of `example_9_14` hold for them, and there is a measurable choice of
the option whose process first reaches a given value. -/
theorem exists_poissonProcesses {A : Type*} [Finite A] [Nonempty A] [MeasurableSpace A]
    (w : A → ℝ≥0) (hw : ∀ x, 0 < w x) (n : ℕ) :
    ∃ (P : Measure (A → ℝ)) (N : A → ℝ≥0 → (A → ℝ) → ℕ) (χ : (A → ℝ) → A),
      IsProbabilityMeasure P ∧ (∀ x t, Measurable (N x t)) ∧
      (∀ x ω, Monotone fun t => N x t ω) ∧
      (∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) ∧
      (∀ x t, P.map (N x t) = poissonMeasure (w x * t)) ∧
      iIndepFun (fun x ω t => N x t ω) P ∧ Measurable χ ∧
      IsRaceChoice (fun x => poissonHitTime (N x) (n + 1)) χ := by
  have := Fintype.ofFinite A
  have hU := isProbabilityMeasure_unitLaw
  set P : Measure (A → ℝ) := Measure.pi fun _ => unitLaw with hP
  set N : A → ℝ≥0 → (A → ℝ) → ℕ := fun x t ω => quantilePath (w x) (ω x) t with hNdef
  have hN : ∀ x t, Measurable (N x t) := fun x t =>
    (measurable_quantilePath (w x) t).comp (measurable_pi_apply x)
  have hmono : ∀ x ω, Monotone fun t => N x t ω := fun x ω => quantilePath_mono (w x) (ω x)
  have hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t := fun x ω =>
    quantilePath_rightContinuous (w x) (ω x)
  have hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t) := by
    intro x t
    have h1 := (measurePreserving_eval (fun _ : A => unitLaw) x).map_eq
    have h2 : N x t = (fun u => quantilePath (w x) u t) ∘ Function.eval x := rfl
    rw [h2, ← Measure.map_map (measurable_quantilePath (w x) t) (measurable_pi_apply x)]
    change Measure.map _ (Measure.map (Function.eval x) (Measure.pi fun _ => unitLaw)) = _
    rw [h1, quantilePath_law]
  have hind : iIndepFun (fun x ω t => N x t ω) P :=
    iIndepFun_pi (X := fun x u t => quantilePath (w x) u t) fun x =>
      (measurable_pi_iff.2 fun t => measurable_quantilePath (w x) t).aemeasurable
  obtain ⟨χ, h1, h2⟩ := exists_raceChoice (hitTime_law hN hmono hrc hw hlaw hind n).1
  exact ⟨P, N, χ, inferInstance, hN, hmono, hrc, hlaw, hind, h1, h2⟩

end Strzalecki.ResponseTimes

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Further claims of Chapter 9

Strzalecki, *Stochastic Choice Theory*: the effect of a third state on the reading of a running sum
near zero (Section 9.3, p. 126) and Example 9.13 on advertisements (p. 132).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The posterior probability of the state with drift zero when the running sum of `t` Normal
messages is `y`. The drifts `η`, `-η` and `0` have the prior probabilities `(1-q)/2`, `(1-q)/2`
and `q`. -/
noncomputable def noDriftPosterior (η σ q : ℝ) (t : ℕ) (y : ℝ) : ℝ :=
  q * gaussianPDFReal 0 (t * varOf σ) y /
    (q * gaussianPDFReal 0 (t * varOf σ) y +
      ((1 - q) / 2 * gaussianPDFReal (t * η) (t * varOf σ) y +
        (1 - q) / 2 * gaussianPDFReal (t * -η) (t * varOf σ) y))

theorem noDriftPosterior_zero {η σ q : ℝ} (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1) {t : ℕ}
    (ht : t ≠ 0) : noDriftPosterior η σ q t 0 =
      q / (q + (1 - q) * Real.exp (-(t * (η ^ 2 / (2 * σ ^ 2))))) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hv : (t : ℝ≥0) * varOf σ ≠ 0 := mul_ne_zero (by exact_mod_cast ht) (varOf_ne_zero hσ)
  have hc := gaussianPDFReal_pos 0 _ 0 hv
  have hcast : (((t : ℝ≥0) * varOf σ : ℝ≥0) : ℝ) = t * σ ^ 2 := rfl
  have h : ∀ d : ℝ, d ^ 2 = η ^ 2 → gaussianPDFReal (t * d) (t * varOf σ) 0 =
      gaussianPDFReal 0 (t * varOf σ) 0 * Real.exp (-(t * (η ^ 2 / (2 * σ ^ 2)))) := by
    intro d hd
    unfold gaussianPDFReal
    rw [hcast, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    have : (0 - (t : ℝ) * d) ^ 2 = t ^ 2 * η ^ 2 := by rw [← hd]; ring
    rw [this]
    field_simp
    ring
  have hE := Real.exp_pos (-(t * (η ^ 2 / (2 * σ ^ 2))))
  have hq : 0 < 1 - q := sub_pos.2 hq1
  rw [noDriftPosterior, h η rfl, h (-η) (neg_sq η)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **More than two states** (Strzalecki, p. 126). Suppose that a drift of zero is also possible,
for example because the task may be difficult. Then a running sum equal to zero carries information:
the posterior probability of the zero drift is strictly increasing in the time `t` and tends to one.
(With two states the belief is back at the prior, `claim_9_3_zero_signal`.) -/
theorem claim_9_3_three_states {η σ q : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    StrictMonoOn (fun t : ℕ => noDriftPosterior η σ q t 0) (Set.Ici 1) ∧
      Tendsto (fun t : ℕ => noDriftPosterior η σ q t 0) atTop (𝓝 1) := by
  have hq : 0 < 1 - q := sub_pos.2 hq1
  have ha : 0 < η ^ 2 / (2 * σ ^ 2) := by positivity
  constructor
  · intro s hs t ht hst
    have hs' : s ≠ 0 := Nat.one_le_iff_ne_zero.1 hs
    have ht' : t ≠ 0 := Nat.one_le_iff_ne_zero.1 ht
    change noDriftPosterior η σ q s 0 < noDriftPosterior η σ q t 0
    rw [noDriftPosterior_zero hσ hq0 hq1 hs', noDriftPosterior_zero hσ hq0 hq1 ht']
    have h1 : Real.exp (-(t * (η ^ 2 / (2 * σ ^ 2)))) <
        Real.exp (-(s * (η ^ 2 / (2 * σ ^ 2)))) := by
      rw [Real.exp_lt_exp, neg_lt_neg_iff]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hst) ha
    refine div_lt_div_of_pos_left hq0 (by positivity) ?_
    have := mul_lt_mul_of_pos_left h1 hq
    linarith
  · have h1 : Tendsto (fun t : ℕ => Real.exp (-(t * (η ^ 2 / (2 * σ ^ 2))))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
    have h2 : Tendsto (fun t : ℕ => q / (q + (1 - q) *
        Real.exp (-(t * (η ^ 2 / (2 * σ ^ 2)))))) atTop (𝓝 (q / (q + (1 - q) * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul h1))
        (by rw [mul_zero, add_zero]; exact hq0.ne')
    rw [mul_zero, add_zero, div_self hq0.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (noDriftPosterior_zero hσ hq0 hq1 (Nat.one_le_iff_ne_zero.1 ht)).symm

/-- **Example 9.13 (Ads)** (Strzalecki, p. 132). During an advertisement of length `T₀` the agent
observes a signal with drift `κ (v ℓ - v r)` and noise `σ = 1`. The signal at the end of the
advertisement, the starting point `M₀` of the decision phase, is Normal with mean
`T₀ κ (v ℓ - v r)` and variance `T₀`. -/
theorem example_9_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (κ vl vr : ℝ) (T₀ : ℝ≥0) :
    HasLaw (fun ω => T₀ * (κ * (vl - vr)) + B T₀ ω)
      (gaussianReal (T₀ * (κ * (vl - vr))) T₀) P := by
  have h := gaussianReal_const_add (hB.hasLaw_eval T₀) (T₀ * (κ * (vl - vr)))
  rwa [zero_add] at h

/-- **Example 9.13**, last sentence (Strzalecki, p. 132): in this model the distribution of the
starting point depends on the length of the advertisement. Different lengths give different
distributions, whatever the drift. -/
theorem example_9_13_depends (κ vl vr : ℝ) :
    Function.Injective fun T₀ : ℝ≥0 => gaussianReal (T₀ * (κ * (vl - vr))) T₀ := fun _ _ h =>
  (gaussianReal_ext_iff.1 h).2

end Strzalecki.ResponseTimes

set_option linter.style.longLine false
#print axioms Strzalecki.ResponseTimes.lcTent
#print axioms Strzalecki.ResponseTimes.lcTent_nonneg
#print axioms Strzalecki.ResponseTimes.lcTent_le
#print axioms Strzalecki.ResponseTimes.lcTent_of_le
#print axioms Strzalecki.ResponseTimes.lcTent_of_ge
#print axioms Strzalecki.ResponseTimes.lcTent_of_left
#print axioms Strzalecki.ResponseTimes.lcTent_of_right
#print axioms Strzalecki.ResponseTimes.lcTent_mem_of_ne_zero
#print axioms Strzalecki.ResponseTimes.continuous_lcTent
#print axioms Strzalecki.ResponseTimes.lcBridgeTerm
#print axioms Strzalecki.ResponseTimes.lcBridgeTerm_nonneg
#print axioms Strzalecki.ResponseTimes.lcBridgeTerm_split
#print axioms Strzalecki.ResponseTimes.lc_sum_le_of_atMostOne
#print axioms Strzalecki.ResponseTimes.lc_sum_range_two_mul
#print axioms Strzalecki.ResponseTimes.lc_dyadic_unique
#print axioms Strzalecki.ResponseTimes.schauderLevel
#print axioms Strzalecki.ResponseTimes.schauder
#print axioms Strzalecki.ResponseTimes.schauder_zero_apply
#print axioms Strzalecki.ResponseTimes.schauder_two_pow_add
#print axioms Strzalecki.ResponseTimes.schauderLevel_nonneg
#print axioms Strzalecki.ResponseTimes.continuous_schauder
#print axioms Strzalecki.ResponseTimes.lcBridge
#print axioms Strzalecki.ResponseTimes.lcTent_mul_comm_minmax
#print axioms Strzalecki.ResponseTimes.schauderLevel_sum_mul
#print axioms Strzalecki.ResponseTimes.schauder_sum_mul
#print axioms Strzalecki.ResponseTimes.lcBridgeTerm_le
#print axioms Strzalecki.ResponseTimes.lcBridgeTerm_mem_of_ne_zero
#print axioms Strzalecki.ResponseTimes.lcBridge_nonneg
#print axioms Strzalecki.ResponseTimes.lcBridge_le
#print axioms Strzalecki.ResponseTimes.tendsto_schauder_sum_mul
#print axioms Strzalecki.ResponseTimes.gaussSeq
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_gaussSeq
#print axioms Strzalecki.ResponseTimes.hasLaw_gaussSeq_coord
#print axioms Strzalecki.ResponseTimes.iIndepFun_gaussSeq_mul
#print axioms Strzalecki.ResponseTimes.gaussSeq_map_sum
#print axioms Strzalecki.ResponseTimes.map_eq_gaussianReal_of_tendsto
#print axioms Strzalecki.ResponseTimes.schauderC
#print axioms Strzalecki.ResponseTimes.lcPartial
#print axioms Strzalecki.ResponseTimes.lcPartial_apply
#print axioms Strzalecki.ResponseTimes.continuous_lcPartial
#print axioms Strzalecki.ResponseTimes.lcWeight
#print axioms Strzalecki.ResponseTimes.lcWeight_nonneg
#print axioms Strzalecki.ResponseTimes.measurable_lcWeight
#print axioms Strzalecki.ResponseTimes.lc_abs_le_add_pow_four
#print axioms Strzalecki.ResponseTimes.lc_sqrt_div_le
#print axioms Strzalecki.ResponseTimes.lcPartial_succ_sub
#print axioms Strzalecki.ResponseTimes.norm_lcPartial_succ_sub_le
#print axioms Strzalecki.ResponseTimes.gaussFourth
#print axioms Strzalecki.ResponseTimes.integrable_pow_four_gaussianReal
#print axioms Strzalecki.ResponseTimes.integrable_gaussSeq_coord_pow
#print axioms Strzalecki.ResponseTimes.integral_gaussSeq_coord_pow
#print axioms Strzalecki.ResponseTimes.integrable_lcWeight
#print axioms Strzalecki.ResponseTimes.integral_lcWeight
#print axioms Strzalecki.ResponseTimes.summable_integral_lcWeight
#print axioms Strzalecki.ResponseTimes.lcGood
#print axioms Strzalecki.ResponseTimes.measurable_lcWeight_tsum
#print axioms Strzalecki.ResponseTimes.measurableSet_lcGood
#print axioms Strzalecki.ResponseTimes.ae_mem_lcGood
#print axioms Strzalecki.ResponseTimes.summable_lcWeight_of_mem
#print axioms Strzalecki.ResponseTimes.cauchySeq_lcPartial
#print axioms Strzalecki.ResponseTimes.levyPath
#print axioms Strzalecki.ResponseTimes.tendsto_lcPartial_levyPath
#print axioms Strzalecki.ResponseTimes.tendsto_lcPartial_apply
#print axioms Strzalecki.ResponseTimes.schauder_apply_zero
#print axioms Strzalecki.ResponseTimes.levyPath_zero
#print axioms Strzalecki.ResponseTimes.brownian
#print axioms Strzalecki.ResponseTimes.continuous_brownian
#print axioms Strzalecki.ResponseTimes.brownian_zero
#print axioms Strzalecki.ResponseTimes.tendsto_lcPartial_ite
#print axioms Strzalecki.ResponseTimes.measurable_levyPath
#print axioms Strzalecki.ResponseTimes.measurable_brownian
#print axioms Strzalecki.ResponseTimes.bmVar
#print axioms Strzalecki.ResponseTimes.bmCoeff
#print axioms Strzalecki.ResponseTimes.tendsto_sum_bmCoeff_sq
#print axioms Strzalecki.ResponseTimes.gaussSeq_map_sum_brownian
#print axioms Strzalecki.ResponseTimes.hasGaussianLaw_brownian_vec
#print axioms Strzalecki.ResponseTimes.isGaussianProcess_brownian
#print axioms Strzalecki.ResponseTimes.memLp_brownian
#print axioms Strzalecki.ResponseTimes.variance_of_map_eq_gaussianReal
#print axioms Strzalecki.ResponseTimes.gaussSeq_map_brownian
#print axioms Strzalecki.ResponseTimes.covariance_brownian
#print axioms Strzalecki.ResponseTimes.bmTime
#print axioms Strzalecki.ResponseTimes.coe_bmTime
#print axioms Strzalecki.ResponseTimes.continuous_bmTime
#print axioms Strzalecki.ResponseTimes.bmTime_zero
#print axioms Strzalecki.ResponseTimes.coe_bmTime_mono
#print axioms Strzalecki.ResponseTimes.bmPath
#print axioms Strzalecki.ResponseTimes.continuous_bmPath
#print axioms Strzalecki.ResponseTimes.bmPath_zero
#print axioms Strzalecki.ResponseTimes.measurable_bmPath
#print axioms Strzalecki.ResponseTimes.isGaussianProcess_bmPath
#print axioms Strzalecki.ResponseTimes.integral_brownian
#print axioms Strzalecki.ResponseTimes.integral_bmPath
#print axioms Strzalecki.ResponseTimes.covariance_bmPath
#print axioms Strzalecki.ResponseTimes.isPreBrownianReal_bmPath
#print axioms Strzalecki.ResponseTimes.isBrownianReal_bmPath
#print axioms Strzalecki.ResponseTimes.exists_isBrownianReal
#print axioms Strzalecki.ResponseTimes.exists_isBrownianReal_measurable_continuous
#print axioms Strzalecki.ResponseTimes.integral_sq_gaussianReal
#print axioms Strzalecki.ResponseTimes.coe_nndist_val
#print axioms Strzalecki.ResponseTimes.integral_increment_sq
#print axioms Strzalecki.ResponseTimes.bmFiltration
#print axioms Strzalecki.ResponseTimes.stronglyAdapted_bmFiltration
#print axioms Strzalecki.ResponseTimes.bmFiltration_eq_comap
#print axioms Strzalecki.ResponseTimes.indepFun_increment_past
#print axioms Strzalecki.ResponseTimes.indep_increment_bmFiltration
#print axioms Strzalecki.ResponseTimes.condExp_fun_increment
#print axioms Strzalecki.ResponseTimes.condExp_increment
#print axioms Strzalecki.ResponseTimes.condExp_increment_sq
#print axioms Strzalecki.ResponseTimes.martingale_bm
#print axioms Strzalecki.ResponseTimes.martingale_bm_sq_sub
#print axioms Strzalecki.ResponseTimes.integral_exp_increment
#print axioms Strzalecki.ResponseTimes.condExp_exp_increment
#print axioms Strzalecki.ResponseTimes.memLp_two_of_lintegral
#print axioms Strzalecki.ResponseTimes.lintegral_sq_ne_top
#print axioms Strzalecki.ResponseTimes.tendsto_integral_of_sq_le
#print axioms Strzalecki.ResponseTimes.lintegral_sq_condExp_le
#print axioms Strzalecki.ResponseTimes.dyadicUp
#print axioms Strzalecki.ResponseTimes.le_dyadicUp
#print axioms Strzalecki.ResponseTimes.dyadicUp_le
#print axioms Strzalecki.ResponseTimes.tendsto_dyadicUp
#print axioms Strzalecki.ResponseTimes.measurableSet_of_forall_inter_le
#print axioms Strzalecki.ResponseTimes.measurableSet_ceil_eq
#print axioms Strzalecki.ResponseTimes.optional_sampling
#print axioms Strzalecki.ResponseTimes.optional_sampling_upto
#print axioms Strzalecki.ResponseTimes.lintegral_indep_step
#print axioms Strzalecki.ResponseTimes.PathSpace
#print axioms Strzalecki.ResponseTimes.pathOf
#print axioms Strzalecki.ResponseTimes.measurable_pathOf
#print axioms Strzalecki.ResponseTimes.measurable_coordinate
#print axioms Strzalecki.ResponseTimes.pathFiltration
#print axioms Strzalecki.ResponseTimes.exists_restrict_of_pathFiltration
#print axioms Strzalecki.ResponseTimes.measurableSet_pathOf_preimage
#print axioms Strzalecki.ResponseTimes.brownian_path_law_unique
#print axioms Strzalecki.ResponseTimes.integral_exp_of_gaussian
#print axioms Strzalecki.ResponseTimes.integrable_exp_of_gaussian
#print axioms Strzalecki.ResponseTimes.gaussian_tilt_law
#print axioms Strzalecki.ResponseTimes.brownian_functional
#print axioms Strzalecki.ResponseTimes.drift_law_eq_tilt
#print axioms Strzalecki.ResponseTimes.Hits
#print axioms Strzalecki.ResponseTimes.hitTime
#print axioms Strzalecki.ResponseTimes.lt_boundary_of_lt_hitTime
#print axioms Strzalecki.ResponseTimes.hitTime_le
#print axioms Strzalecki.ResponseTimes.boundary_le_hitTime
#print axioms Strzalecki.ResponseTimes.isClosed_hitSet
#print axioms Strzalecki.ResponseTimes.hits_and_hitTime_le_iff
#print axioms Strzalecki.ResponseTimes.abs_eq_boundary
#print axioms Strzalecki.ResponseTimes.cappedHit
#print axioms Strzalecki.ResponseTimes.cappedHit_le
#print axioms Strzalecki.ResponseTimes.cappedHit_le_hitTime
#print axioms Strzalecki.ResponseTimes.cappedHit_eq
#print axioms Strzalecki.ResponseTimes.cappedHit_of_not_hits
#print axioms Strzalecki.ResponseTimes.abs_cappedHit_le
#print axioms Strzalecki.ResponseTimes.measurableSet_exists_nonneg
#print axioms Strzalecki.ResponseTimes.measurableSet_exists_hit
#print axioms Strzalecki.ResponseTimes.measurableSet_hit_event
#print axioms Strzalecki.ResponseTimes.measurableSet_cappedHit_le
#print axioms Strzalecki.ResponseTimes.martingale_exp
#print axioms Strzalecki.ResponseTimes.memLp_exp_martingale
#print axioms Strzalecki.ResponseTimes.wienerMeasure
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_wienerMeasure
#print axioms Strzalecki.ResponseTimes.isPreBrownianReal_coordinate
#print axioms Strzalecki.ResponseTimes.map_pathOf_eq_wienerMeasure
#print axioms Strzalecki.ResponseTimes.negPath
#print axioms Strzalecki.ResponseTimes.driftPath
#print axioms Strzalecki.ResponseTimes.measurable_negPath
#print axioms Strzalecki.ResponseTimes.measurable_driftPath
#print axioms Strzalecki.ResponseTimes.map_negPath_wienerMeasure
#print axioms Strzalecki.ResponseTimes.upperHit
#print axioms Strzalecki.ResponseTimes.lowerHit
#print axioms Strzalecki.ResponseTimes.hits_neg
#print axioms Strzalecki.ResponseTimes.hitTime_neg
#print axioms Strzalecki.ResponseTimes.negPath_mem_upperHit
#print axioms Strzalecki.ResponseTimes.measurableSet_path_hit_event
#print axioms Strzalecki.ResponseTimes.measurableSet_path_hit
#print axioms Strzalecki.ResponseTimes.measurableSet_hits
#print axioms Strzalecki.ResponseTimes.measurable_hitTime
#print axioms Strzalecki.ResponseTimes.measurableSet_upperHit_event
#print axioms Strzalecki.ResponseTimes.measurableSet_upperHit
#print axioms Strzalecki.ResponseTimes.measurableSet_lowerHit
#print axioms Strzalecki.ResponseTimes.measurableSet_upperHit_self
#print axioms Strzalecki.ResponseTimes.measurableSet_lowerHit_self
#print axioms Strzalecki.ResponseTimes.hitMeasure
#print axioms Strzalecki.ResponseTimes.isFiniteMeasure_hitMeasure
#print axioms Strzalecki.ResponseTimes.hitDensity
#print axioms Strzalecki.ResponseTimes.measurable_hitDensity
#print axioms Strzalecki.ResponseTimes.drift_upper_law
#print axioms Strzalecki.ResponseTimes.drift_lower_law
#print axioms Strzalecki.ResponseTimes.timeLaw
#print axioms Strzalecki.ResponseTimes.choiceLaw
#print axioms Strzalecki.ResponseTimes.choiceAt
#print axioms Strzalecki.ResponseTimes.IsChoiceGiven
#print axioms Strzalecki.ResponseTimes.isFiniteMeasure_timeLaw
#print axioms Strzalecki.ResponseTimes.timeLaw_apply
#print axioms Strzalecki.ResponseTimes.choiceLaw_apply
#print axioms Strzalecki.ResponseTimes.measure_prod_eq_lintegral_choiceAt
#print axioms Strzalecki.ResponseTimes.isChoiceGiven_choiceAt
#print axioms Strzalecki.ResponseTimes.isChoiceGiven_iff
#print axioms Strzalecki.ResponseTimes.choiceAt_of_timeLaw_ne_zero
#print axioms Strzalecki.ResponseTimes.accuracy
#print axioms Strzalecki.ResponseTimes.isChoiceGiven_const
#print axioms Strzalecki.ResponseTimes.logitShare
#print axioms Strzalecki.ResponseTimes.logitShare_pos
#print axioms Strzalecki.ResponseTimes.logitShare_add_neg
#print axioms Strzalecki.ResponseTimes.logitShare_lt_one
#print axioms Strzalecki.ResponseTimes.logitShare_zero
#print axioms Strzalecki.ResponseTimes.logitShare_eq
#print axioms Strzalecki.ResponseTimes.strictMono_logitShare
#print axioms Strzalecki.ResponseTimes.continuous_logitShare
#print axioms Strzalecki.ResponseTimes.logitShare_sub_neg
#print axioms Strzalecki.ResponseTimes.measurable_driftPath_apply
#print axioms Strzalecki.ResponseTimes.measurableSet_drift_cappedHit
#print axioms Strzalecki.ResponseTimes.measurable_drift_cappedHit
#print axioms Strzalecki.ResponseTimes.memLp_sq_sub
#print axioms Strzalecki.ResponseTimes.integral_stopped_coordinate
#print axioms Strzalecki.ResponseTimes.integral_stopped_coordinate_sq
#print axioms Strzalecki.ResponseTimes.integrable_drift_cappedHit
#print axioms Strzalecki.ResponseTimes.ae_driftPath_zero
#print axioms Strzalecki.ResponseTimes.drift_mul_integral_cappedHit
#print axioms Strzalecki.ResponseTimes.exists_bound_cappedHit
#print axioms Strzalecki.ResponseTimes.ae_hits_const
#print axioms Strzalecki.ResponseTimes.ae_upper_or_lower
#print axioms Strzalecki.ResponseTimes.upper_const
#print axioms Strzalecki.ResponseTimes.meanHit
#print axioms Strzalecki.ResponseTimes.integral_hitTime_const
#print axioms Strzalecki.ResponseTimes.ddmSignal
#print axioms Strzalecki.ResponseTimes.claim_9_4_signal_law
#print axioms Strzalecki.ResponseTimes.InducedBy
#print axioms Strzalecki.ResponseTimes.IsDDMPlus
#print axioms Strzalecki.ResponseTimes.exists_continuous_modification
#print axioms Strzalecki.ResponseTimes.hits_scale
#print axioms Strzalecki.ResponseTimes.hitTime_scale
#print axioms Strzalecki.ResponseTimes.ae_boundary_pos
#print axioms Strzalecki.ResponseTimes.isDDMPlus_path_law
#print axioms Strzalecki.ResponseTimes.timeLaw_bool
#print axioms Strzalecki.ResponseTimes.measure_bool_ext
#print axioms Strzalecki.ResponseTimes.isDDMPlus_timeLaw
#print axioms Strzalecki.ResponseTimes.isDDMPlus_scale
#print axioms Strzalecki.ResponseTimes.isDDMPlus_swap
#print axioms Strzalecki.ResponseTimes.ddmChoice
#print axioms Strzalecki.ResponseTimes.theorem_9_9
#print axioms Strzalecki.ResponseTimes.theorem_9_9_conditional
#print axioms Strzalecki.ResponseTimes.isDDMPlus_unique
#print axioms Strzalecki.ResponseTimes.ae_hits_of_bounded
#print axioms Strzalecki.ResponseTimes.isDDMPlus_exists_of_hits
#print axioms Strzalecki.ResponseTimes.isDDMPlus_exists
#print axioms Strzalecki.ResponseTimes.corollary_9_9_decreasing_accuracy
#print axioms Strzalecki.ResponseTimes.IsDDM
#print axioms Strzalecki.ResponseTimes.tanhRatio
#print axioms Strzalecki.ResponseTimes.tanhRatio_pos
#print axioms Strzalecki.ResponseTimes.tanhRatio_abs
#print axioms Strzalecki.ResponseTimes.hasDerivAt_tanh
#print axioms Strzalecki.ResponseTimes.tendsto_tanh_div
#print axioms Strzalecki.ResponseTimes.continuousAt_tanhRatio_zero
#print axioms Strzalecki.ResponseTimes.strictAntiOn_tanhRatio
#print axioms Strzalecki.ResponseTimes.tanhRatio_lt
#print axioms Strzalecki.ResponseTimes.meanHit_eq
#print axioms Strzalecki.ResponseTimes.ddmMeanTime
#print axioms Strzalecki.ResponseTimes.ddmMeanTime_eq
#print axioms Strzalecki.ResponseTimes.theorem_9_7_choice
#print axioms Strzalecki.ResponseTimes.theorem_9_7_product
#print axioms Strzalecki.ResponseTimes.theorem_9_7_mean
#print axioms Strzalecki.ResponseTimes.theorem_9_7_unique
#print axioms Strzalecki.ResponseTimes.theorem_9_7
#print axioms Strzalecki.ResponseTimes.isDDM_exists
#print axioms Strzalecki.ResponseTimes.claim_9_4_mean_time_limit
#print axioms Strzalecki.ResponseTimes.claim_9_4_wald_link
#print axioms Strzalecki.ResponseTimes.claim_9_4_constant_accuracy
#print axioms Strzalecki.ResponseTimes.claim_9_4_chronometric
#print axioms Strzalecki.ResponseTimes.claim_9_4_large_drift
#print axioms Strzalecki.ResponseTimes.claim_9_4_vacuous
#print axioms Strzalecki.ResponseTimes.claim_9_4_choice_tasks
#print axioms Strzalecki.ResponseTimes.jumpBoundary
#print axioms Strzalecki.ResponseTimes.isBrownianReal_coordinate
#print axioms Strzalecki.ResponseTimes.hitTime_jumpBoundary
#print axioms Strzalecki.ResponseTimes.exists_level_small
#print axioms Strzalecki.ResponseTimes.theorem_9_9_printed_false
#print axioms Strzalecki.ResponseTimes.theorem_9_9_undefined_choice
#print axioms Strzalecki.ResponseTimes.definition_9_8_no_distribution
#print axioms Strzalecki.ResponseTimes.cosh_ratio
#print axioms Strzalecki.ResponseTimes.lintegral_mul_comparison
#print axioms Strzalecki.ResponseTimes.coshWeight
#print axioms Strzalecki.ResponseTimes.coshWeight_pos
#print axioms Strzalecki.ResponseTimes.measurable_coshWeight
#print axioms Strzalecki.ResponseTimes.lintegral_gaussian_shift
#print axioms Strzalecki.ResponseTimes.lintegral_coshWeight
#print axioms Strzalecki.ResponseTimes.gridStep
#print axioms Strzalecki.ResponseTimes.lintegral_coshWeight_ne
#print axioms Strzalecki.ResponseTimes.lintegral_mul_coshWeight_le
#print axioms Strzalecki.ResponseTimes.gridStep_mem
#print axioms Strzalecki.ResponseTimes.measurable_gridStep
#print axioms Strzalecki.ResponseTimes.gridStep_le
#print axioms Strzalecki.ResponseTimes.lintegral_gridStep
#print axioms Strzalecki.ResponseTimes.gridSurvival
#print axioms Strzalecki.ResponseTimes.gridSurvival_mem
#print axioms Strzalecki.ResponseTimes.gridSurvival_le
#print axioms Strzalecki.ResponseTimes.gridEvent
#print axioms Strzalecki.ResponseTimes.mem_gridEvent
#print axioms Strzalecki.ResponseTimes.measurableSet_gridEvent
#print axioms Strzalecki.ResponseTimes.lintegral_gridEvent
#print axioms Strzalecki.ResponseTimes.negPath_mem_gridEvent
#print axioms Strzalecki.ResponseTimes.measure_gridEvent
#print axioms Strzalecki.ResponseTimes.stayBelow
#print axioms Strzalecki.ResponseTimes.dyadicLevels
#print axioms Strzalecki.ResponseTimes.mem_gridEvent_dyadic
#print axioms Strzalecki.ResponseTimes.stayBelow_eq_iInter
#print axioms Strzalecki.ResponseTimes.measure_stayBelow_le
#print axioms Strzalecki.ResponseTimes.measure_no_hit_le
#print axioms Strzalecki.ResponseTimes.claim_9_5_time_dominance
#print axioms Strzalecki.ResponseTimes.claim_9_5_chronometric
#print axioms Strzalecki.ResponseTimes.NiceFn
#print axioms Strzalecki.ResponseTimes.niceFn_abs
#print axioms Strzalecki.ResponseTimes.NiceFn.continuous
#print axioms Strzalecki.ResponseTimes.NiceFn.excess_antitone
#print axioms Strzalecki.ResponseTimes.gaussAvg
#print axioms Strzalecki.ResponseTimes.NiceFn.integrable
#print axioms Strzalecki.ResponseTimes.integral_gaussian_neg
#print axioms Strzalecki.ResponseTimes.gaussAvg_mono
#print axioms Strzalecki.ResponseTimes.niceFn_gaussAvg
#print axioms Strzalecki.ResponseTimes.le_gaussAvg
#print axioms Strzalecki.ResponseTimes.gaussAvg_gaussAvg
#print axioms Strzalecki.ResponseTimes.gaussAvg_le_of_le
#print axioms Strzalecki.ResponseTimes.gridValue
#print axioms Strzalecki.ResponseTimes.niceFn_gridValue
#print axioms Strzalecki.ResponseTimes.abs_le_gridValue
#print axioms Strzalecki.ResponseTimes.continue_le_gridValue
#print axioms Strzalecki.ResponseTimes.gridValue_eq_continue
#print axioms Strzalecki.ResponseTimes.gridValue_le_succ
#print axioms Strzalecki.ResponseTimes.gridValue_mono
#print axioms Strzalecki.ResponseTimes.gridValue_antitone
#print axioms Strzalecki.ResponseTimes.gridValue_refine
#print axioms Strzalecki.ResponseTimes.parabola
#print axioms Strzalecki.ResponseTimes.abs_le_parabola
#print axioms Strzalecki.ResponseTimes.integral_parabola
#print axioms Strzalecki.ResponseTimes.gridValue_le_parabola
#print axioms Strzalecki.ResponseTimes.gridValue_eq_of_large
#print axioms Strzalecki.ResponseTimes.gridValue_excess_le
#print axioms Strzalecki.ResponseTimes.IsGaussWalk
#print axioms Strzalecki.ResponseTimes.IsGaussWalk.measurable
#print axioms Strzalecki.ResponseTimes.IsGaussWalk.integrable
#print axioms Strzalecki.ResponseTimes.NiceFn.integrable_comp
#print axioms Strzalecki.ResponseTimes.IsGaussWalk.setIntegral_succ
#print axioms Strzalecki.ResponseTimes.netValue
#print axioms Strzalecki.ResponseTimes.setIntegral_netValue_succ
#print axioms Strzalecki.ResponseTimes.integral_netValue_min
#print axioms Strzalecki.ResponseTimes.integral_stopped_le
#print axioms Strzalecki.ResponseTimes.integral_stopped_eq
#print axioms Strzalecki.ResponseTimes.IsLearningCurve
#print axioms Strzalecki.ResponseTimes.gridVar
#print axioms Strzalecki.ResponseTimes.levelValue
#print axioms Strzalecki.ResponseTimes.antitone_gridVar
#print axioms Strzalecki.ResponseTimes.gridVar_le
#print axioms Strzalecki.ResponseTimes.gridVar_split
#print axioms Strzalecki.ResponseTimes.levelValue_refine
#print axioms Strzalecki.ResponseTimes.Waiting
#print axioms Strzalecki.ResponseTimes.stopLevel
#print axioms Strzalecki.ResponseTimes.Waiting.mono
#print axioms Strzalecki.ResponseTimes.isOpen_waiting
#print axioms Strzalecki.ResponseTimes.Waiting.lt
#print axioms Strzalecki.ResponseTimes.levelValue_excess_le
#print axioms Strzalecki.ResponseTimes.waiting_iff
#print axioms Strzalecki.ResponseTimes.stopLevel_nonneg
#print axioms Strzalecki.ResponseTimes.stopLevel_le
#print axioms Strzalecki.ResponseTimes.antitone_stopLevel
#print axioms Strzalecki.ResponseTimes.isClosed_stopLevel_hit
#print axioms Strzalecki.ResponseTimes.measurableSet_exists_stopLevel_hit
#print axioms Strzalecki.ResponseTimes.IsLearningProcess
#print axioms Strzalecki.ResponseTimes.gridTime
#print axioms Strzalecki.ResponseTimes.gridTime_mono
#print axioms Strzalecki.ResponseTimes.gridFiltration
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.isGaussWalk
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.lintegral_sq_le
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.measurable_comp
#print axioms Strzalecki.ResponseTimes.measurable_gridIndex
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.tendsto_reward
#print axioms Strzalecki.ResponseTimes.gridProblem
#print axioms Strzalecki.ResponseTimes.roundUp
#print axioms Strzalecki.ResponseTimes.measurableSet_roundUp
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.payoff_le
#print axioms Strzalecki.ResponseTimes.exists_gridStop
#print axioms Strzalecki.ResponseTimes.gridStop
#print axioms Strzalecki.ResponseTimes.gridRule
#print axioms Strzalecki.ResponseTimes.gridStop_spec
#print axioms Strzalecki.ResponseTimes.gridRule_le
#print axioms Strzalecki.ResponseTimes.lt_of_lt_gridStop
#print axioms Strzalecki.ResponseTimes.eventually_lt_gridStop
#print axioms Strzalecki.ResponseTimes.excess_le_overshoot
#print axioms Strzalecki.ResponseTimes.ruleLoss
#print axioms Strzalecki.ResponseTimes.lt_next_gridTime
#print axioms Strzalecki.ResponseTimes.tendsto_next_gridTime
#print axioms Strzalecki.ResponseTimes.netValue_gridRule_le
#print axioms Strzalecki.ResponseTimes.tendsto_ruleLoss
#print axioms Strzalecki.ResponseTimes.tendsto_gridRule
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.measurableSet_stop
#print axioms Strzalecki.ResponseTimes.IsLearningProcess.measurableSet_gridRule
#print axioms Strzalecki.ResponseTimes.stopLevel_optimal
#print axioms Strzalecki.ResponseTimes.IsChernoffModel
#print axioms Strzalecki.ResponseTimes.signal
#print axioms Strzalecki.ResponseTimes.postVar
#print axioms Strzalecki.ResponseTimes.postMean
#print axioms Strzalecki.ResponseTimes.postVar_inv
#print axioms Strzalecki.ResponseTimes.postVar_mul
#print axioms Strzalecki.ResponseTimes.primitives
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.isProbabilityMeasure
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.isGaussianProcess
#print axioms Strzalecki.ResponseTimes.exists_of_mem_span
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.map_of_mem_span
#print axioms Strzalecki.ResponseTimes.linComb
#print axioms Strzalecki.ResponseTimes.linComb_mem_span
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.memLp_linComb
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.covariance_linComb
#print axioms Strzalecki.ResponseTimes.signal_eq_linComb
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.measurable_signal
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.stronglyMeasurable_signals
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.info
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.measurable_signal_info
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.indep_info
#print axioms Strzalecki.ResponseTimes.postError
#print axioms Strzalecki.ResponseTimes.sub_postMean_eq
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.measurable_postError
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.covariance_postError_signal
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.covariance_postError
#print axioms Strzalecki.ResponseTimes.postError_mem_span
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.memLp_postError
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.memLp_utility
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.integral_postError
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.map_error
#print axioms Strzalecki.ResponseTimes.measurable_family
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.measurable_postMean
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.measurable_postMean_info
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.indep_errors
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.indepFun_errors
#print axioms Strzalecki.ResponseTimes.formula_9_6
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.condExp_utility
#print axioms Strzalecki.ResponseTimes.postDiff
#print axioms Strzalecki.ResponseTimes.diffVar
#print axioms Strzalecki.ResponseTimes.postVar_antitone
#print axioms Strzalecki.ResponseTimes.coe_diffVar
#print axioms Strzalecki.ResponseTimes.isLearningCurve_diffVar
#print axioms Strzalecki.ResponseTimes.postDiff_sub_eq
#print axioms Strzalecki.ResponseTimes.isLearningProcess_postDiff
#print axioms Strzalecki.ResponseTimes.isPreBrownianReal_comp
#print axioms Strzalecki.ResponseTimes.indepFun_comp_measurePreserving
#print axioms Strzalecki.ResponseTimes.exists_chernoffModel
#print axioms Strzalecki.ResponseTimes.IsPolicy
#print axioms Strzalecki.ResponseTimes.policyValue
#print axioms Strzalecki.ResponseTimes.crossingTime
#print axioms Strzalecki.ResponseTimes.crossingTime_eq
#print axioms Strzalecki.ResponseTimes.crossingTime_of_not_hits
#print axioms Strzalecki.ResponseTimes.policyValue_of_ne_top
#print axioms Strzalecki.ResponseTimes.IsChernoffModel.integral_choice
#print axioms Strzalecki.ResponseTimes.chernoffBoundary
#print axioms Strzalecki.ResponseTimes.bestChoice
#print axioms Strzalecki.ResponseTimes.chernoff_optimal
#print axioms Strzalecki.ResponseTimes.netSignal
#print axioms Strzalecki.ResponseTimes.proposition_9_10
#print axioms Strzalecki.ResponseTimes.policyRegret
#print axioms Strzalecki.ResponseTimes.claim_9_6_regret
#print axioms Strzalecki.ResponseTimes.SignalPair
#print axioms Strzalecki.ResponseTimes.SignalPair.mk
#print axioms Strzalecki.ResponseTimes.SignalPair.ref
#print axioms Strzalecki.ResponseTimes.SignalPair.prob
#print axioms Strzalecki.ResponseTimes.SignalPair.dl
#print axioms Strzalecki.ResponseTimes.SignalPair.dr
#print axioms Strzalecki.ResponseTimes.SignalPair.dl_meas
#print axioms Strzalecki.ResponseTimes.SignalPair.dr_meas
#print axioms Strzalecki.ResponseTimes.SignalPair.dl_nonneg
#print axioms Strzalecki.ResponseTimes.SignalPair.dr_nonneg
#print axioms Strzalecki.ResponseTimes.SignalPair.dl_int
#print axioms Strzalecki.ResponseTimes.SignalPair.dr_int
#print axioms Strzalecki.ResponseTimes.SignalPair.dl_one
#print axioms Strzalecki.ResponseTimes.SignalPair.dr_one
#print axioms Strzalecki.ResponseTimes.contOp
#print axioms Strzalecki.ResponseTimes.valueIter
#print axioms Strzalecki.ResponseTimes.valueFn
#print axioms Strzalecki.ResponseTimes.IsConeValue
#print axioms Strzalecki.ResponseTimes.IsConeValue.mk
#print axioms Strzalecki.ResponseTimes.IsConeValue.meas
#print axioms Strzalecki.ResponseTimes.IsConeValue.lower
#print axioms Strzalecki.ResponseTimes.IsConeValue.upper
#print axioms Strzalecki.ResponseTimes.IsConeValue.sub
#print axioms Strzalecki.ResponseTimes.IsConeValue.homog
#print axioms Strzalecki.ResponseTimes.isConeValue_max
#print axioms Strzalecki.ResponseTimes.cone_nonneg
#print axioms Strzalecki.ResponseTimes.cone_left
#print axioms Strzalecki.ResponseTimes.cone_right
#print axioms Strzalecki.ResponseTimes.cone_measurable_comp
#print axioms Strzalecki.ResponseTimes.cone_dom_integrable
#print axioms Strzalecki.ResponseTimes.cone_dom_integral
#print axioms Strzalecki.ResponseTimes.cone_integrable
#print axioms Strzalecki.ResponseTimes.contOp_isConeValue
#print axioms Strzalecki.ResponseTimes.contOp_mono
#print axioms Strzalecki.ResponseTimes.valueIter_isConeValue
#print axioms Strzalecki.ResponseTimes.valueIter_le_succ
#print axioms Strzalecki.ResponseTimes.valueIter_monotone
#print axioms Strzalecki.ResponseTimes.valueIter_bddAbove
#print axioms Strzalecki.ResponseTimes.valueIter_tendsto
#print axioms Strzalecki.ResponseTimes.valueFn_isConeValue
#print axioms Strzalecki.ResponseTimes.valueFn_bellman
#print axioms Strzalecki.ResponseTimes.waitLoss
#print axioms Strzalecki.ResponseTimes.waitLoss_nonneg
#print axioms Strzalecki.ResponseTimes.waitLoss_eq_zero
#print axioms Strzalecki.ResponseTimes.SignalPair.swap
#print axioms Strzalecki.ResponseTimes.valueIter_swap
#print axioms Strzalecki.ResponseTimes.valueFn_swap
#print axioms Strzalecki.ResponseTimes.valueFn_threshold_one_sided
#print axioms Strzalecki.ResponseTimes.contOp_swap
#print axioms Strzalecki.ResponseTimes.waitLoss_swap
#print axioms Strzalecki.ResponseTimes.valueFn_threshold
#print axioms Strzalecki.ResponseTimes.valueFn_one_one_large
#print axioms Strzalecki.ResponseTimes.valueFn_one_one_small
#print axioms Strzalecki.ResponseTimes.prefixOf
#print axioms Strzalecki.ResponseTimes.history
#print axioms Strzalecki.ResponseTimes.shorten
#print axioms Strzalecki.ResponseTimes.shorten_prefixOf
#print axioms Strzalecki.ResponseTimes.prefixOf_extends
#print axioms Strzalecki.ResponseTimes.measurable_prefixOf
#print axioms Strzalecki.ResponseTimes.measurable_history
#print axioms Strzalecki.ResponseTimes.measurable_shorten
#print axioms Strzalecki.ResponseTimes.messageFiltration
#print axioms Strzalecki.ResponseTimes.measurableSet_messageFiltration
#print axioms Strzalecki.ResponseTimes.measurable_history_filtration
#print axioms Strzalecki.ResponseTimes.IsStoppingMap
#print axioms Strzalecki.ResponseTimes.definition_9_3
#print axioms Strzalecki.ResponseTimes.stoppedBy
#print axioms Strzalecki.ResponseTimes.footnote_6
#print axioms Strzalecki.ResponseTimes.footnote_6_finite
#print axioms Strzalecki.ResponseTimes.footnote_6_printed_false
#print axioms Strzalecki.ResponseTimes.condUtility
#print axioms Strzalecki.ResponseTimes.IsChoiceRule
#print axioms Strzalecki.ResponseTimes.IsAdmissible
#print axioms Strzalecki.ResponseTimes.expectedCost
#print axioms Strzalecki.ResponseTimes.stoppingObjective
#print axioms Strzalecki.ResponseTimes.IsOptimalStopping
#print axioms Strzalecki.ResponseTimes.infinitePi_map_prefixOf
#print axioms Strzalecki.ResponseTimes.pi_withDensity
#print axioms Strzalecki.ResponseTimes.messageLaw
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_messageLaw
#print axioms Strzalecki.ResponseTimes.iidExperiment
#print axioms Strzalecki.ResponseTimes.binaryPrior
#print axioms Strzalecki.ResponseTimes.iidLaw
#print axioms Strzalecki.ResponseTimes.isMarkovKernel_iidExperiment
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_binaryPrior
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_iidLaw
#print axioms Strzalecki.ResponseTimes.integral_iidLaw
#print axioms Strzalecki.ResponseTimes.weightL
#print axioms Strzalecki.ResponseTimes.weightR
#print axioms Strzalecki.ResponseTimes.posterior
#print axioms Strzalecki.ResponseTimes.weightL_nonneg
#print axioms Strzalecki.ResponseTimes.weightR_nonneg
#print axioms Strzalecki.ResponseTimes.measurable_weightL
#print axioms Strzalecki.ResponseTimes.measurable_weightR
#print axioms Strzalecki.ResponseTimes.measurable_posterior
#print axioms Strzalecki.ResponseTimes.posterior_mem
#print axioms Strzalecki.ResponseTimes.posterior_zero
#print axioms Strzalecki.ResponseTimes.integrable_weightL
#print axioms Strzalecki.ResponseTimes.integrable_weightR
#print axioms Strzalecki.ResponseTimes.likelihood
#print axioms Strzalecki.ResponseTimes.integral_iidExperiment
#print axioms Strzalecki.ResponseTimes.integrable_of_bounded_iidLaw
#print axioms Strzalecki.ResponseTimes.integrable_mul_weight
#print axioms Strzalecki.ResponseTimes.integral_state_history
#print axioms Strzalecki.ResponseTimes.integral_history
#print axioms Strzalecki.ResponseTimes.condExp_state_true
#print axioms Strzalecki.ResponseTimes.homog_posterior
#print axioms Strzalecki.ResponseTimes.weightL_succ
#print axioms Strzalecki.ResponseTimes.weightR_succ
#print axioms Strzalecki.ResponseTimes.integral_posterior_succ
#print axioms Strzalecki.ResponseTimes.matchUtility
#print axioms Strzalecki.ResponseTimes.belief
#print axioms Strzalecki.ResponseTimes.belief_mem
#print axioms Strzalecki.ResponseTimes.belief_zero
#print axioms Strzalecki.ResponseTimes.measurable_belief_filtration
#print axioms Strzalecki.ResponseTimes.measurable_belief
#print axioms Strzalecki.ResponseTimes.condUtility_true
#print axioms Strzalecki.ResponseTimes.condUtility_false
#print axioms Strzalecki.ResponseTimes.stopValue
#print axioms Strzalecki.ResponseTimes.condUtility_choice
#print axioms Strzalecki.ResponseTimes.exists_choiceRule
#print axioms Strzalecki.ResponseTimes.clock
#print axioms Strzalecki.ResponseTimes.clock_of_le
#print axioms Strzalecki.ResponseTimes.clock_of_ge
#print axioms Strzalecki.ResponseTimes.clock_mono
#print axioms Strzalecki.ResponseTimes.clock_le
#print axioms Strzalecki.ResponseTimes.measurable_clock
#print axioms Strzalecki.ResponseTimes.measurable_at_time
#print axioms Strzalecki.ResponseTimes.beliefValue
#print axioms Strzalecki.ResponseTimes.beliefLoss
#print axioms Strzalecki.ResponseTimes.measurable_beliefValue
#print axioms Strzalecki.ResponseTimes.beliefValue_mem
#print axioms Strzalecki.ResponseTimes.measurable_beliefCont
#print axioms Strzalecki.ResponseTimes.beliefCont_mem
#print axioms Strzalecki.ResponseTimes.beliefLoss_eq
#print axioms Strzalecki.ResponseTimes.measurable_beliefLoss
#print axioms Strzalecki.ResponseTimes.beliefLoss_mem
#print axioms Strzalecki.ResponseTimes.waldNetValue
#print axioms Strzalecki.ResponseTimes.netValue_zero
#print axioms Strzalecki.ResponseTimes.integrable_stoppedBelief
#print axioms Strzalecki.ResponseTimes.integrable_clock
#print axioms Strzalecki.ResponseTimes.measurable_clockCost
#print axioms Strzalecki.ResponseTimes.netValue_step
#print axioms Strzalecki.ResponseTimes.loss_nonneg
#print axioms Strzalecki.ResponseTimes.netValue_antitone
#print axioms Strzalecki.ResponseTimes.netValue_eq
#print axioms Strzalecki.ResponseTimes.clock_tendsto
#print axioms Strzalecki.ResponseTimes.timeCost
#print axioms Strzalecki.ResponseTimes.expectedCost_linear
#print axioms Strzalecki.ResponseTimes.clockCost_tendsto
#print axioms Strzalecki.ResponseTimes.clockCost_eq
#print axioms Strzalecki.ResponseTimes.measurable_untopA
#print axioms Strzalecki.ResponseTimes.stoppedBelief_tendsto
#print axioms Strzalecki.ResponseTimes.netValue_tendsto
#print axioms Strzalecki.ResponseTimes.objective_eq
#print axioms Strzalecki.ResponseTimes.integrable_stopValue
#print axioms Strzalecki.ResponseTimes.firstTime
#print axioms Strzalecki.ResponseTimes.firstTime_eq_iff
#print axioms Strzalecki.ResponseTimes.lt_firstTime_iff
#print axioms Strzalecki.ResponseTimes.isStoppingTime_firstTime
#print axioms Strzalecki.ResponseTimes.StopRegion
#print axioms Strzalecki.ResponseTimes.measurableSet_stopRegion
#print axioms Strzalecki.ResponseTimes.objective_le
#print axioms Strzalecki.ResponseTimes.optimalTime
#print axioms Strzalecki.ResponseTimes.isStoppingTime_optimalTime
#print axioms Strzalecki.ResponseTimes.netValue_optimalTime
#print axioms Strzalecki.ResponseTimes.optimalTime_admissible
#print axioms Strzalecki.ResponseTimes.optimalTime_mem
#print axioms Strzalecki.ResponseTimes.objective_optimalTime
#print axioms Strzalecki.ResponseTimes.wald_optimal
#print axioms Strzalecki.ResponseTimes.wald_optimal_unique
#print axioms Strzalecki.ResponseTimes.claim_9_3_constant_boundary
#print axioms Strzalecki.ResponseTimes.IsSymmetricPair
#print axioms Strzalecki.ResponseTimes.valueIter_symm
#print axioms Strzalecki.ResponseTimes.valueFn_symm
#print axioms Strzalecki.ResponseTimes.logOdds
#print axioms Strzalecki.ResponseTimes.belief_pos
#print axioms Strzalecki.ResponseTimes.logOdds_ge_iff
#print axioms Strzalecki.ResponseTimes.logOdds_neg
#print axioms Strzalecki.ResponseTimes.abs_logOdds_ge_iff
#print axioms Strzalecki.ResponseTimes.claim_9_3_symmetric_boundary
#print axioms Strzalecki.ResponseTimes.varOf
#print axioms Strzalecki.ResponseTimes.varOf_ne_zero
#print axioms Strzalecki.ResponseTimes.shiftDensity
#print axioms Strzalecki.ResponseTimes.shiftDensity_pos
#print axioms Strzalecki.ResponseTimes.measurable_shiftDensity
#print axioms Strzalecki.ResponseTimes.gaussianReal_eq_withDensity
#print axioms Strzalecki.ResponseTimes.lintegral_shiftDensity
#print axioms Strzalecki.ResponseTimes.integrable_shiftDensity
#print axioms Strzalecki.ResponseTimes.integral_shiftDensity
#print axioms Strzalecki.ResponseTimes.normalPair
#print axioms Strzalecki.ResponseTimes.driftOf
#print axioms Strzalecki.ResponseTimes.messageLaw_normalPair
#print axioms Strzalecki.ResponseTimes.isSymmetricPair_normalPair
#print axioms Strzalecki.ResponseTimes.map_sum_gaussian
#print axioms Strzalecki.ResponseTimes.normalCdf
#print axioms Strzalecki.ResponseTimes.normalCdf_strictMono
#print axioms Strzalecki.ResponseTimes.normalCdf_neg
#print axioms Strzalecki.ResponseTimes.normalCdf_zero
#print axioms Strzalecki.ResponseTimes.normalCdf_tendsto_atTop
#print axioms Strzalecki.ResponseTimes.gaussianReal_Ioi
#print axioms Strzalecki.ResponseTimes.integral_max_density
#print axioms Strzalecki.ResponseTimes.cumSignal
#print axioms Strzalecki.ResponseTimes.measurable_cumSignal
#print axioms Strzalecki.ResponseTimes.waldLaw
#print axioms Strzalecki.ResponseTimes.waldLogOdds
#print axioms Strzalecki.ResponseTimes.prod_shiftDensity
#print axioms Strzalecki.ResponseTimes.belief_odds
#print axioms Strzalecki.ResponseTimes.logOdds_eq
#print axioms Strzalecki.ResponseTimes.formula_9_2
#print axioms Strzalecki.ResponseTimes.belief_eq_sum
#print axioms Strzalecki.ResponseTimes.claim_9_3_sufficient
#print axioms Strzalecki.ResponseTimes.formula_9_2_sum
#print axioms Strzalecki.ResponseTimes.claim_9_3_zero_signal
#print axioms Strzalecki.ResponseTimes.cumSignal_law
#print axioms Strzalecki.ResponseTimes.cumSignal_ne
#print axioms Strzalecki.ResponseTimes.ae_iidLaw
#print axioms Strzalecki.ResponseTimes.ae_iidExperiment
#print axioms Strzalecki.ResponseTimes.claim_9_2_no_ties
#print axioms Strzalecki.ResponseTimes.half_lt_belief_iff
#print axioms Strzalecki.ResponseTimes.forcedAccuracy
#print axioms Strzalecki.ResponseTimes.cumSignal_tail
#print axioms Strzalecki.ResponseTimes.claim_9_3_forced_choice
#print axioms Strzalecki.ResponseTimes.claim_9_3_forced_choice_printed_false
#print axioms Strzalecki.ResponseTimes.forcedAccuracy_eq
#print axioms Strzalecki.ResponseTimes.forcedAccuracy_lt_iff
#print axioms Strzalecki.ResponseTimes.claim_9_3_accuracy_symmetric
#print axioms Strzalecki.ResponseTimes.footnote_9
#print axioms Strzalecki.ResponseTimes.footnote_9_time_zero
#print axioms Strzalecki.ResponseTimes.claim_9_2_modal_choice
#print axioms Strzalecki.ResponseTimes.theorem_9_5
#print axioms Strzalecki.ResponseTimes.waldLogOdds_half
#print axioms Strzalecki.ResponseTimes.theorem_9_5_symmetric
#print axioms Strzalecki.ResponseTimes.theorem_9_5_small_cost
#print axioms Strzalecki.ResponseTimes.theorem_9_5_unique
#print axioms Strzalecki.ResponseTimes.theorem_9_5_printed_false
#print axioms Strzalecki.ResponseTimes.observedLaw
#print axioms Strzalecki.ResponseTimes.IsCorrect
#print axioms Strzalecki.ResponseTimes.isCorrect_matchUtility
#print axioms Strzalecki.ResponseTimes.measurable_choice_at
#print axioms Strzalecki.ResponseTimes.observedLaw_singleton
#print axioms Strzalecki.ResponseTimes.observedLaw_accuracy
#print axioms Strzalecki.ResponseTimes.claim_9_2_exogenous
#print axioms Strzalecki.ResponseTimes.setIntegral_condUtility
#print axioms Strzalecki.ResponseTimes.claim_9_1_forced_accuracy
#print axioms Strzalecki.ResponseTimes.claim_9_1_wald_accuracy
#print axioms Strzalecki.ResponseTimes.IsRaceChoice
#print axioms Strzalecki.ResponseTimes.raceLaw
#print axioms Strzalecki.ResponseTimes.exists_raceChoice
#print axioms Strzalecki.ResponseTimes.measurable_race
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_raceLaw
#print axioms Strzalecki.ResponseTimes.race_first
#print axioms Strzalecki.ResponseTimes.raceLaw_apply
#print axioms Strzalecki.ResponseTimes.raceWeight
#print axioms Strzalecki.ResponseTimes.raceLaw_choiceGiven
#print axioms Strzalecki.ResponseTimes.claim_9_7_static_aru
#print axioms Strzalecki.ResponseTimes.claim_9_7_linear_vacuous
#print axioms Strzalecki.ResponseTimes.erlangSum
#print axioms Strzalecki.ResponseTimes.erlangSum_zero
#print axioms Strzalecki.ResponseTimes.erlangSum_pos
#print axioms Strzalecki.ResponseTimes.continuous_erlangSum
#print axioms Strzalecki.ResponseTimes.hasDerivAt_erlangSum
#print axioms Strzalecki.ResponseTimes.erlangSurvival
#print axioms Strzalecki.ResponseTimes.erlangSurvival_pos
#print axioms Strzalecki.ResponseTimes.measurable_erlangSurvival
#print axioms Strzalecki.ResponseTimes.gammaPDFReal_nat
#print axioms Strzalecki.ResponseTimes.gammaMeasure_Ioi
#print axioms Strzalecki.ResponseTimes.erlangShare
#print axioms Strzalecki.ResponseTimes.erlangWeight_eq
#print axioms Strzalecki.ResponseTimes.erlangRace
#print axioms Strzalecki.ResponseTimes.exponentialRace_time
#print axioms Strzalecki.ResponseTimes.calculation_A_9_1
#print axioms Strzalecki.ResponseTimes.exists_erlangRace
#print axioms Strzalecki.ResponseTimes.poissonHitTime
#print axioms Strzalecki.ResponseTimes.lt_hitTime_iff
#print axioms Strzalecki.ResponseTimes.poisson_survival
#print axioms Strzalecki.ResponseTimes.poisson_reaches
#print axioms Strzalecki.ResponseTimes.hitTime_law
#print axioms Strzalecki.ResponseTimes.poissonRace
#print axioms Strzalecki.ResponseTimes.example_9_14
#print axioms Strzalecki.ResponseTimes.erlangSum_cross
#print axioms Strzalecki.ResponseTimes.erlangShare_strictAntiOn
#print axioms Strzalecki.ResponseTimes.footnote_17
#print axioms Strzalecki.ResponseTimes.calculation_A_9_1_sum
#print axioms Strzalecki.ResponseTimes.calculation_A_9_1_first
#print axioms Strzalecki.ResponseTimes.integral_expMeasure
#print axioms Strzalecki.ResponseTimes.footnote_17_more_options
#print axioms Strzalecki.ResponseTimes.poissonCdf
#print axioms Strzalecki.ResponseTimes.poissonCdf_eq
#print axioms Strzalecki.ResponseTimes.poissonCdf_antitone
#print axioms Strzalecki.ResponseTimes.continuous_poissonCdf
#print axioms Strzalecki.ResponseTimes.quantilePath
#print axioms Strzalecki.ResponseTimes.exists_lt_poissonCdf
#print axioms Strzalecki.ResponseTimes.quantilePath_le_iff
#print axioms Strzalecki.ResponseTimes.quantilePath_of_ge
#print axioms Strzalecki.ResponseTimes.quantilePath_mono
#print axioms Strzalecki.ResponseTimes.quantilePath_rightContinuous
#print axioms Strzalecki.ResponseTimes.measurable_quantilePath
#print axioms Strzalecki.ResponseTimes.unitLaw
#print axioms Strzalecki.ResponseTimes.isProbabilityMeasure_unitLaw
#print axioms Strzalecki.ResponseTimes.quantilePath_law
#print axioms Strzalecki.ResponseTimes.exists_poissonProcesses
#print axioms Strzalecki.ResponseTimes.noDriftPosterior
#print axioms Strzalecki.ResponseTimes.noDriftPosterior_zero
#print axioms Strzalecki.ResponseTimes.claim_9_3_three_states
#print axioms Strzalecki.ResponseTimes.example_9_13
#print axioms Strzalecki.ResponseTimes.example_9_13_depends
