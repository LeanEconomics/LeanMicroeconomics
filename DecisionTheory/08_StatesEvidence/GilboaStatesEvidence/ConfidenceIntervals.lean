/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.Indifference
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Confidence is not probability

Gilboa, Section 6.3.4 (pp. 66-67). For one observation of a normal variable with variance one:

* the interval `[X - 1, X + 1]` covers the mean with the same probability for every mean, and this
  probability is between .6824 and .6828;
* once the interval is a fixed set, the event that it contains the mean has probability zero or one
  for every value of the mean;
* a Bayesian who sees `X = 3` may give `[2, 4]` any posterior probability in `[0, 1]`.

The last theorems prove that the laws of the `t` and `F` statistics do not depend on the unknown
parameters.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory ProbabilityTheory

/-- **Coverage does not depend on the mean** (Gilboa, (7), p. 66). -/
theorem claim_6_3_4_uniform_coverage (m : ℝ) :
    (gaussianReal m 1).real {x | m ∈ Set.Icc (x - 1) (x + 1)} =
      (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  have h := gaussianReal_map_add_const (μ := 0) (v := 1) m
  rw [zero_add] at h
  have hs : ({x | m ∈ Set.Icc (x - 1) (x + 1)} : Set ℝ) = Set.Icc (m - 1) (m + 1) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hs, ← h, map_measureReal_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem normal_primitive (c x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 +
      c * (x ^ 11 / 35200))
      (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 + (x ^ 2 / 2) ^ 4 / 24 +
        c * ((x ^ 2 / 2) ^ 5 / 100)) x := by
  have h := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
    ((hasDerivAt_pow 9 x).div_const 3456)).add (((hasDerivAt_pow 11 x).div_const 35200).const_mul c)
  convert! h using 1
  norm_num
  ring

theorem normal_exp_bounds {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 +
      (x ^ 2 / 2) ^ 4 / 24)| ≤ (x ^ 2 / 2) ^ 5 / 100 := by
  have h0 : 0 ≤ x ^ 2 / 2 := by positivity
  have h1 : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have h := Real.exp_bound (x := -(x ^ 2 / 2)) (by rwa [abs_neg, abs_of_nonneg h0])
    (n := 5) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2 <;> ring

theorem normal_integral_eq (c : ℝ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 +
      (x ^ 2 / 2) ^ 4 / 24 + c * ((x ^ 2 / 2) ^ 5 / 100)) =
        2 * (1 - 1 / 6 + 1 / 40 - 1 / 336 + 1 / 3456 + c / 35200) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ normal_primitive c x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **The confidence level** (Gilboa, (7), p. 66). The printed 68% is a rounded value: the
probability is between .6824 and .6828. -/
theorem claim_6_3_4_confidence_level :
    0.6824 < (gaussianReal 0 1).real (Set.Icc (-1) 1) ∧
      (gaussianReal 0 1).real (Set.Icc (-1) 1) < 0.6828 := by
  have h1 : (gaussianReal 0 1).real (Set.Icc (-1) 1) =
      (√(2 * Real.pi))⁻¹ * ∫ x in (-1 : ℝ)..1, Real.exp (-(x ^ 2 / 2)) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg _ _ _), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
  have hc : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ 1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 -
      (x ^ 2 / 2) ^ 3 / 6 + (x ^ 2 / 2) ^ 4 / 24 + c * ((x ^ 2 / 2) ^ 5 / 100)) volume (-1) 1 :=
    fun c ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have he : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hlow := intervalIntegral.integral_mono_on (by norm_num) (hc (-1)) he fun x hx ↦ by
    have := (abs_le.1 (normal_exp_bounds hx)).1
    linarith
  have hhigh := intervalIntegral.integral_mono_on (by norm_num) he (hc 1) fun x hx ↦ by
    have := (abs_le.1 (normal_exp_bounds hx)).2
    linarith
  rw [normal_integral_eq] at hlow hhigh
  set I := ∫ x in (-1 : ℝ)..1, Real.exp (-(x ^ 2 / 2))
  have hs1 : 2.50658 < √(2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d4])
  have hs2 : √(2 * Real.pi) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hs0 : 0 < √(2 * Real.pi) := by linarith
  rw [h1, inv_mul_eq_div, lt_div_iff₀ hs0, div_lt_iff₀ hs0]
  constructor <;> linarith

/-- **After the sample there is nothing random left** (Gilboa, (8), pp. 66-67). In the classical
model the statement `m ∈ [2, 4]` does not depend on the state, so for every mean `m` its
probability is one or zero, and not the confidence level. -/
theorem claim_6_3_4_realized_interval (m : ℝ) :
    (gaussianReal m 1).real {_x | m ∈ Set.Icc (2 : ℝ) 4} =
        (if m ∈ Set.Icc (2 : ℝ) 4 then 1 else 0) ∧
      (gaussianReal m 1).real {_x | m ∈ Set.Icc (2 : ℝ) 4} ≠
        (gaussianReal m 1).real {x | m ∈ Set.Icc (x - 1) (x + 1)} := by
  have h : (gaussianReal m 1).real {_x | m ∈ Set.Icc (2 : ℝ) 4} =
      (if m ∈ Set.Icc (2 : ℝ) 4 then 1 else 0) := by
    by_cases hm : m ∈ Set.Icc (2 : ℝ) 4
    · simp only [hm, ite_true, Set.ofPred_true, probReal_univ]
    · simp only [hm, ite_false, Set.ofPred_false, measureReal_empty]
  refine ⟨h, ?_⟩
  rw [h, claim_6_3_4_uniform_coverage]
  have h2 := claim_6_3_4_confidence_level
  split_ifs
  · linarith [h2.2]
  · linarith [h2.1]

/-- **The roll of a die** (Gilboa, (9), p. 67). The event `Y = 3` has probability 1/6, but putting
an observed value in the place of `Y` gives `3 = 3`, of probability one, or `2 = 3`, of
probability zero. The die shows `s + 1` in state `s`. -/
theorem claim_6_3_4_die :
    (uniformPrior (Fin 6)).prob (fun s ↦ (s : ℕ) + 1 = 3) = 1 / 6 ∧
      (uniformPrior (Fin 6)).prob (fun _ ↦ 3 = 3) = 1 ∧
      (uniformPrior (Fin 6)).prob (fun _ ↦ 2 = 3) = 0 := by
  rw [uniformPrior_prob, uniformPrior_prob, uniformPrior_prob,
    show (Finset.univ.filter fun s : Fin 6 ↦ (s : ℕ) + 1 = 3).card = 1 by decide]
  simp

/-- The posterior probability that the mean is in `A`, after the observation `x`, for a prior on
finitely many values `m i` of the mean (Bayes' rule with normal densities). -/
noncomputable def normalPosterior {ι : Type*} [Fintype ι] (P : Prior ι) (m : ι → ℝ) (x : ℝ)
    (A : Set ℝ) [DecidablePred (· ∈ A)] : ℝ :=
  (∑ i, if m i ∈ A then P.weight i * gaussianPDFReal (m i) 1 x else 0) /
    ∑ i, P.weight i * gaussianPDFReal (m i) 1 x

/-- **The posterior depends on the prior** (Gilboa, pp. 66-67). After `X = 3`, the posterior
probability of the interval `[2, 4]` can be any number `r` in `[0, 1]`, depending on the prior. -/
theorem claim_6_3_4_any_posterior [DecidablePred (· ∈ Set.Icc (2 : ℝ) 4)] {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ P : Prior Bool, normalPosterior P (fun b ↦ cond b 3 5) 3 (Set.Icc 2 4) = r := by
  set f := gaussianPDFReal 3 1 3
  set g := gaussianPDFReal 5 1 3
  have hf : 0 < f := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hg : 0 < g := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hd : 0 < r * g + (1 - r) * f := by
    rcases h0.eq_or_lt with rfl | h
    · simpa using hf
    · have : 0 ≤ (1 - r) * f := mul_nonneg (by linarith) hf.le
      have : 0 < r * g := mul_pos h hg
      linarith
  refine ⟨⟨fun b ↦ cond b (r * g / (r * g + (1 - r) * f)) ((1 - r) * f / (r * g + (1 - r) * f)),
    fun b ↦ ?_, ?_⟩, ?_⟩
  · cases b
    · exact div_nonneg (mul_nonneg (by linarith) hf.le) hd.le
    · exact div_nonneg (mul_nonneg h0 hg.le) hd.le
  · simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [← add_div, div_self hd.ne']
  · have h3 : (3 : ℝ) ∈ Set.Icc (2 : ℝ) 4 := by norm_num
    have h5 : (5 : ℝ) ∉ Set.Icc (2 : ℝ) 4 := by norm_num
    simp only [normalPosterior, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, h3, h5, ite_true,
      ite_false, add_zero]
    change _ * f / (_ * f + _ * g) = r
    have hfg : f * g ≠ 0 := (mul_pos hf hg).ne'
    field_simp
    ring

/-- The law of `n` independent normal variables with mean `m` and standard deviation `s`. -/
noncomputable def normalSample (n : ℕ) (m : ℝ) (s : NNReal) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal m (s ^ 2)

/-- The average of a sample. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The sample variance, with divisor `n - 1`. -/
noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - sampleMean x) ^ 2) / (n - 1)

/-- The `t` statistic for the mean `m`. -/
noncomputable def tStatistic {n : ℕ} (m : ℝ) (x : Fin n → ℝ) : ℝ :=
  (sampleMean x - m) / (√(sampleVariance x) / √n)

theorem normalSample_eq_map (n : ℕ) (m : ℝ) (s : NNReal) :
    normalSample n m s = (normalSample n 0 1).map fun z i ↦ m + s * z i := by
  have h : ∀ _ : Fin n, (gaussianReal 0 (1 ^ 2)).map (fun z ↦ m + s * z) =
      gaussianReal m (s ^ 2) := by
    intro _
    have h1 : (fun z : ℝ ↦ m + s * z) = (fun y ↦ m + y) ∘ fun z ↦ (s : ℝ) * z := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext
      simp
  have hprob : ∀ _ : Fin n, IsProbabilityMeasure
      ((gaussianReal 0 (1 ^ 2)).map fun z ↦ m + s * z) := fun i ↦ by
    rw [h i]
    infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 (1 ^ 2))
    (f := fun _ z ↦ m + s * z) fun _ ↦ by fun_prop
  rw [normalSample, normalSample, h2]
  exact congrArg Measure.pi (funext fun i ↦ (h i).symm)

theorem sampleMean_affine {n : ℕ} (hn : 0 < n) (m s : ℝ) (z : Fin n → ℝ) :
    sampleMean (fun i ↦ m + s * z i) = m + s * sampleMean z := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sampleVariance_affine {n : ℕ} (hn : 0 < n) (m s : ℝ) (z : Fin n → ℝ) :
    sampleVariance (fun i ↦ m + s * z i) = s ^ 2 * sampleVariance z := by
  simp only [sampleVariance, sampleMean_affine hn, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem measurable_sampleMean {n : ℕ} : Measurable (sampleMean (n := n)) := by
  unfold sampleMean
  fun_prop

theorem measurable_sampleVariance {n : ℕ} : Measurable (sampleVariance (n := n)) := by
  have h := measurable_sampleMean (n := n)
  unfold sampleVariance
  fun_prop

/-- **The `t` distribution is free of the unknown parameters** (Gilboa, p. 67). For a normal sample
with any mean `m` and any standard deviation `s > 0`, the `t` statistic has the law that it has for
standard normal variables. -/
theorem claim_6_3_4_t_statistic {n : ℕ} (hn : 0 < n) (m : ℝ) {s : NNReal} (hs : 0 < s) :
    (normalSample n m s).map (tStatistic m) = (normalSample n 0 1).map (tStatistic 0) := by
  have hmeas : ∀ m : ℝ, Measurable (tStatistic (n := n) m) := fun m ↦ by
    have h1 := measurable_sampleMean (n := n)
    have h2 := measurable_sampleVariance (n := n)
    unfold tStatistic
    fun_prop
  rw [normalSample_eq_map, Measure.map_map (hmeas m) (by fun_prop)]
  congr 1
  funext z
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [Function.comp_apply, tStatistic, sampleMean_affine hn, sampleVariance_affine hn,
    Real.sqrt_mul (sq_nonneg (s : ℝ)), Real.sqrt_sq hs'.le]
  rw [add_sub_cancel_left, sub_zero, mul_div_assoc (s : ℝ) (√_), mul_div_mul_left _ _ hs'.ne']

/-- **The `F` distribution is free of the unknown parameters** (Gilboa, p. 67). For two independent
normal samples with any means and a common standard deviation `s > 0`, the ratio of the sample
variances has the law that it has for standard normal variables. -/
theorem claim_6_3_4_F_statistic {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (m m' : ℝ) {s : NNReal}
    (hs : 0 < s) :
    ((normalSample n m s).prod (normalSample k m' s)).map
        (fun x ↦ sampleVariance x.1 / sampleVariance x.2) =
      ((normalSample n 0 1).prod (normalSample k 0 1)).map
        fun x ↦ sampleVariance x.1 / sampleVariance x.2 := by
  have hP : ∀ (n : ℕ) (m : ℝ) (s : NNReal), IsProbabilityMeasure (normalSample n m s) :=
    fun n m s ↦ by
      unfold normalSample
      infer_instance
  have h1 := measurable_sampleVariance (n := n)
  have h2 := measurable_sampleVariance (n := k)
  rw [normalSample_eq_map n m s, normalSample_eq_map k m' s,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have hs' : (s : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sampleVariance_affine hn,
    sampleVariance_affine hk]
  exact mul_div_mul_left _ _ hs'

end Gilboa.StatesEvidence
