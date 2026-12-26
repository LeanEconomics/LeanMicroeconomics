/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.WaldModel
import Mathlib.Probability.BrownianMotion.Basic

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
