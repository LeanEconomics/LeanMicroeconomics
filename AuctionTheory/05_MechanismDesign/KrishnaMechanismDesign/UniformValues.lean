/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.OptimalDiscussion

/-!
# Two buyers with uniform values: tools for the problems

Computations for the Problems 5.2-5.5 of Krishna, *Auction Theory* (pp. 80-82).

* `integral_uniform`: expectations with respect to the uniform distribution on `[0, w]`.
* `secondPriceDirect_q`: the probability `q_i(z) = ∏_{j ≠ i} F_j(z)` of winning a second-price
  auction with a reserve price `r ≤ z`; `secondPriceDirect_expectedPayment`: the expected payment as
  `E[ψ_i(X_i) q_i(X_i)]`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- An expectation with respect to the uniform distribution on `[0, w]`. -/
theorem integral_uniform {w : ℝ} (hw : 0 < w) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ValueDist.uniformDist w hw).law = (∫ x in (0 : ℝ)..w, g x) / w := by
  rw [ValueDist.integral_law_openSupport, ValueDist.uniformDist_ω, openSupport_coe,
    intervalIntegral.integral_of_le hw.le, integral_Ioc_eq_integral_Ioo, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  change g x * (ValueDist.uniformDist w hw).f x = g x / w
  rw [ValueDist.uniformDist_f hw hx]
  ring

/-- The integral of a quadratic polynomial. -/
theorem integral_quadratic (a b c s t : ℝ) : ∫ z in s..t, (a * z ^ 2 + b * z + c) =
    a * (t ^ 3 - s ^ 3) / 3 + b * (t ^ 2 - s ^ 2) / 2 + c * (t - s) := by
  have h : ∀ z ∈ Set.uIcc s t, HasDerivAt (fun z => a * z ^ 3 / 3 + b * z ^ 2 / 2 + c * z)
      (a * z ^ 2 + b * z + c) z := fun z _ => by
    have h1 := (((hasDerivAt_pow 3 z).const_mul a).div_const 3).add
      (((hasDerivAt_pow 2 z).const_mul b).div_const 2)
    refine (h1.add ((hasDerivAt_id z).const_mul c)).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Cutting off the values below a reserve price `r`. -/
theorem integral_cutoff {r w : ℝ} (hr : 0 ≤ r) (hrw : r ≤ w) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ z in (0 : ℝ)..w, (if r ≤ z then h z else 0) = ∫ z in r..w, h z := by
  have h1 : ∫ z in (0 : ℝ)..r, (if r ≤ z then h z else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      simp only [not_le.2 hz.2, ↓reduceIte]
  have h2 : Set.EqOn (fun z => if r ≤ z then h z else 0) h (Set.uIcc r w) := fun z hz => by
    rw [Set.uIcc_of_le hrw] at hz
    simp only [hz.1, ↓reduceIte]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun z => if r ≤ z then h z else 0) volume a b :=
    fun a b => by
      have h3 : (fun z => if r ≤ z then h z else 0) = (Set.Ici r).indicator h := by
        funext z; by_cases hz : r ≤ z <;> simp [hz]
      rw [h3, intervalIntegrable_iff]
      exact ((hh.intervalIntegrable a b).def').indicator measurableSet_Ici
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r w), h1, zero_add,
    intervalIntegral.integral_congr h2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the second-price auction with reserve price `r` a buyer with the value `z` gets the object
with probability `∏_{j ≠ i} F_j(z)` if `z ≥ r`, and with probability `0` if `z < r`. -/
theorem secondPriceDirect_q (D : ι → ValueDist) (r : ℝ) (i : ι) (z : ℝ) :
    (secondPriceDirect ι r).q (Env.ofDists D) i z =
      if r ≤ z then ∏ j ∈ Finset.univ.erase i, (D j).F z else 0 := by
  have := (Env.ofDists D).prob
  change winChance r (Env.ofDists D).μ (fun _ x => x) i z = _
  split_ifs with h
  · rw [winChance_eq_prod (β := fun _ x => x) (fun _ => aemeasurable_id') h fun j _ => ?_]
    · exact Finset.prod_congr rfl fun j _ => (D j).law_real_Iio z
    · have := (D j).noAtoms_law
      exact (measure_singleton z : (D j).law {z} = 0)
  · exact winChance_of_lt_reserve _ _ _ (not_le.1 h)

/-- In the second-price auction with a reserve price a buyer with the value `0` pays nothing. -/
theorem secondPriceDirect_m_zero (E : Env ι) {r : ℝ} (hr : 0 ≤ r) (i : ι) :
    (secondPriceDirect ι r).m E i 0 = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have h := secondPriceDirect_M_mem hr (Function.update y i 0) i
  rw [Function.update_self, mul_zero] at h
  exact le_antisymm h.2 h.1

/-- The expected revenue of the second-price auction with a reserve price, in terms of the virtual
valuations. -/
theorem secondPriceDirect_expectedPayment {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {r : ℝ} (hr : 0 ≤ r) :
    (secondPriceDirect ι r).revenue (Env.ofDists D) = ∑ i, ∫ z, virtualValue (D i) z *
      (if r ≤ z then ∏ j ∈ Finset.univ.erase i, (D j).F z else 0) ∂(D i).law := by
  have hadm := secondPriceDirect_admissible D hr
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (claim_5_expectedPayment hadm.regular hadm.feasible hadm.ic i (hD i)).2.2.trans ?_
  rw [secondPriceDirect_m_zero _ hr, zero_add]
  simp only [secondPriceDirect_q]

end Krishna.MechanismDesign
