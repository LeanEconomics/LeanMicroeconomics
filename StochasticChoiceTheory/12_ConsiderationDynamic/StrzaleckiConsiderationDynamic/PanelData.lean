/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import StrzaleckiRandomUtility.StochasticChoice

/-!
# Panel data with permanent unobserved heterogeneity

Strzalecki, *Stochastic Choice Theory*, Section 12.1 (p. 157): the shocks are `α(x) + η_t(x)`, where
`α` is permanent and the `η_t` are independent over time and of `α`.

* `claim_12_1_spurious_dependence`: past choices seem to influence future choices, although they
  only carry information about `α`.
* `claim_12_1_conditional_logit`: the core of the argument of Chamberlain (1984) for two periods and
  two alternatives. The full identification results of Chamberlain (1984, 2010) and Manski (1987)
  are only cited in the book.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-- The probability that a type with the permanent utilities `a` chooses `x` from `A` in a period
with the deterministic utilities `v`, if `κ` is the distribution of the transitory shocks. -/
noncomputable def typeChoice (κ : Measure (X → ℝ)) (v : X → ℝ) (A : Finset X) (x : X)
    (a : X → ℝ) : ℝ := κ.real (argmaxEvent (fun e y => v y + (a y + e y)) A x)

/-- The event that `x` is chosen is measurable in the type and the transitory shocks. -/
theorem measurableSet_typeEvent (v : X → ℝ) (A : Finset X) (x : X) :
    MeasurableSet {q : (X → ℝ) × (X → ℝ) | ∀ y ∈ A, v y + (q.1 y + q.2 y) ≤
      v x + (q.1 x + q.2 x)} := by
  have h1 : Measurable fun q : (X → ℝ) × (X → ℝ) => fun y => v y + (q.1 y + q.2 y) := by fun_prop
  exact h1 (measurableSet_utilityEvent A x)

theorem measurable_typeChoice (κ : Measure (X → ℝ)) [IsProbabilityMeasure κ] (v : X → ℝ)
    (A : Finset X) (x : X) : Measurable (typeChoice κ v A x) :=
  (measurable_measure_prodMk_left (measurableSet_typeEvent v A x)).ennreal_toReal

/-- **Past choices seem to influence future choices** (Strzalecki, p. 157): let the shocks be
`α(x) + η_t(x)`, where `α` has the distribution `μ`, and `η₁`, `η₂` have the distribution `κ` and
`α, η₁, η₂` are independent. The probability that `x` is chosen from `A` in both periods is the
average of the squared choice probabilities of the types, so it is at least as large as the square
of the probability of `x` in one period, with equality iff all types choose `x` with the same
probability. -/
theorem claim_12_1_spurious_dependence (μ κ : Measure (X → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure κ] (v : X → ℝ) (A : Finset X) (x : X) :
    let U : Fin 2 → (X → ℝ) × (X → ℝ) × (X → ℝ) → X → ℝ := fun t ω y =>
      v y + (ω.1 y + if t = 0 then ω.2.1 y else ω.2.2 y)
    let P := μ.prod (κ.prod κ)
    let p := typeChoice κ v A x
    (∀ t, P.real (argmaxEvent (U t) A x) = ∫ a, p a ∂μ) ∧
      P.real (argmaxEvent (U 0) A x ∩ argmaxEvent (U 1) A x) = ∫ a, p a ^ 2 ∂μ ∧
      (∫ a, p a ∂μ) ^ 2 ≤ ∫ a, p a ^ 2 ∂μ ∧
      ((∫ a, p a ∂μ) ^ 2 = ∫ a, p a ^ 2 ∂μ ↔ ∀ᵐ a ∂μ, p a = ∫ b, p b ∂μ) := by
  intro U P p
  have hpm : Measurable p := measurable_typeChoice κ v A x
  have hp0 : ∀ a, 0 ≤ p a := fun a => measureReal_nonneg
  have hp1 : ∀ a, p a ≤ 1 := fun a => measureReal_le_one
  have hpi : Integrable p μ := Integrable.mono' (integrable_const 1) hpm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 a)]
      exact hp1 a)
  have hpi2 : Integrable (fun a => p a ^ 2) μ :=
    Integrable.mono' (integrable_const 1) (hpm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hp0 a) (hp1 a))
  have hU : ∀ t, Measurable (U t) := by
    intro t
    refine measurable_pi_iff.2 fun y => ?_
    refine measurable_const.add (Measurable.add (by fun_prop) ?_)
    split_ifs
    · fun_prop
    · fun_prop
  have hE : ∀ t, MeasurableSet (argmaxEvent (U t) A x) := fun t =>
    measurableSet_argmaxEvent (hU t) A x
  let S : (X → ℝ) → Set (X → ℝ) := fun a => argmaxEvent (fun e y => v y + (a y + e y)) A x
  have hS : ∀ a, κ (S a) = ENNReal.ofReal (p a) := fun a => (ofReal_measureReal).symm
  have hs0 : ∀ a, Prod.mk a ⁻¹' argmaxEvent (U 0) A x = S a ×ˢ Set.univ := by
    intro a
    ext q
    simp [argmaxEvent, U, S]
  have hs1 : ∀ a, Prod.mk a ⁻¹' argmaxEvent (U 1) A x = Set.univ ×ˢ S a := by
    intro a
    ext q
    simp [argmaxEvent, U, S]
  have hlin : ∀ f : (X → ℝ) → ℝ, Integrable f μ → (∀ a, 0 ≤ f a) →
      (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal = ∫ a, f a ∂μ := fun f hf h0 =>
    (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hf.aestronglyMeasurable).symm
  have hvar : ∫ a, (p a - ∫ b, p b ∂μ) ^ 2 ∂μ = ∫ a, p a ^ 2 ∂μ - (∫ a, p a ∂μ) ^ 2 := by
    have h1 : ∀ a, (p a - ∫ b, p b ∂μ) ^ 2 =
        p a ^ 2 - (2 * (∫ b, p b ∂μ) * p a - (∫ b, p b ∂μ) ^ 2) := fun a => by ring
    have h2 : Integrable (fun a => 2 * (∫ b, p b ∂μ) * p a - (∫ b, p b ∂μ) ^ 2) μ :=
      (hpi.const_mul _).sub (integrable_const _)
    simp only [h1]
    rw [integral_sub hpi2 h2,
      integral_sub (hpi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have hvi : Integrable (fun a => (p a - ∫ b, p b ∂μ) ^ 2) μ := by
    have h1 : ∀ a, (p a - ∫ b, p b ∂μ) ^ 2 =
        p a ^ 2 - (2 * (∫ b, p b ∂μ) * p a - (∫ b, p b ∂μ) ^ 2) := fun a => by ring
    simp only [h1]
    exact hpi2.sub ((hpi.const_mul _).sub (integrable_const _))
  refine ⟨fun t => ?_, ?_, ?_, ?_⟩
  · rw [measureReal_def, Measure.prod_apply (hE t), ← hlin p hpi hp0]
    congr 1
    refine lintegral_congr fun a => ?_
    rcases Fin.exists_fin_two.1 ⟨t, rfl⟩ with h | h
    · rw [h, hs0, Measure.prod_prod, measure_univ, mul_one, hS]
    · rw [h, hs1, Measure.prod_prod, measure_univ, one_mul, hS]
  · rw [measureReal_def, Measure.prod_apply ((hE 0).inter (hE 1)),
      ← hlin _ hpi2 fun a => sq_nonneg _]
    congr 1
    refine lintegral_congr fun a => ?_
    rw [Set.preimage_inter, hs0, hs1, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
      Measure.prod_prod, hS, ← ENNReal.ofReal_mul (hp0 a), sq]
  · have h1 : 0 ≤ ∫ a, (p a - ∫ b, p b ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [hvar] at h1
    exact sub_nonneg.1 h1
  · have h2 := integral_eq_zero_iff_of_nonneg (μ := μ)
      (f := fun a => (p a - ∫ b, p b ∂μ) ^ 2) (fun _ => sq_nonneg _) hvi
    rw [hvar, sub_eq_zero] at h2
    rw [eq_comm, h2]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun a => ?_)
    simp only [Pi.zero_apply]
    rw [sq_eq_zero_iff, sub_eq_zero]

/-- **The conditional logit argument** (Strzalecki, p. 157; Chamberlain, 1984) for two periods and
two alternatives: with TIEV shocks a type `a` chooses the second alternative in period `t` with
probability `σ(a + u_t)`, where `u_t` is the part of the utility difference that depends on the
attributes. For every distribution `μ` of the types, the probabilities of the two sequences with
exactly one choice of the second alternative determine the difference `u₁ - u₂`; so the linear
coefficients of the attributes are identified without a restriction on `μ`. -/
theorem claim_12_1_conditional_logit (μ : Measure ℝ) [IsProbabilityMeasure μ] (u₁ u₂ : ℝ) :
    let q₁₀ := ∫ a, Real.sigmoid (a + u₁) * (1 - Real.sigmoid (a + u₂)) ∂μ
    let q₀₁ := ∫ a, (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂) ∂μ
    0 < q₁₀ ∧ 0 < q₀₁ ∧ q₁₀ / (q₁₀ + q₀₁) = Real.sigmoid (u₁ - u₂) ∧
      u₁ - u₂ = Real.log (q₁₀ / q₀₁) := by
  intro q₁₀ q₀₁
  have hodds : ∀ s, Real.sigmoid s = Real.exp s * (1 - Real.sigmoid s) := by
    intro s
    have h1 : 0 < 1 + Real.exp (-s) := by positivity
    rw [Real.sigmoid_def, Real.exp_neg]
    have h2 := Real.exp_pos s
    field_simp
    ring
  have h1 : ∀ a, Real.sigmoid (a + u₁) * (1 - Real.sigmoid (a + u₂)) =
      Real.exp (u₁ - u₂) * ((1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂)) := by
    intro a
    have h2 : Real.exp (a + u₁) = Real.exp (u₁ - u₂) * Real.exp (a + u₂) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.sigmoid (a + u₁) * (1 - Real.sigmoid (a + u₂))
        = Real.exp (a + u₁) * (1 - Real.sigmoid (a + u₁)) * (1 - Real.sigmoid (a + u₂)) := by
          rw [← hodds]
      _ = Real.exp (u₁ - u₂) * ((1 - Real.sigmoid (a + u₁)) *
            (Real.exp (a + u₂) * (1 - Real.sigmoid (a + u₂)))) := by
          rw [h2]
          ring
      _ = _ := by rw [← hodds]
  have hpos : ∀ a, 0 < (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂) := fun a =>
    mul_pos (sub_pos.2 (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _)
  have hc : Continuous fun a => (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂) := by
    have := continuous_sigmoid
    fun_prop
  have hi : Integrable (fun a => (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂)) μ := by
    refine Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos a)]
    exact (mul_le_of_le_one_left (Real.sigmoid_pos _).le
      (sub_le_self _ (Real.sigmoid_pos _).le)).trans (Real.sigmoid_lt_one _).le
  have h01 : 0 < q₀₁ := by
    refine (integral_pos_iff_support_of_nonneg (fun a => (hpos a).le) hi).2 ?_
    have h2 : Function.support (fun a => (1 - Real.sigmoid (a + u₁)) * Real.sigmoid (a + u₂)) =
        Set.univ := Set.eq_univ_of_forall fun a => (hpos a).ne'
    rw [h2, measure_univ]
    exact one_pos
  have h10 : q₁₀ = Real.exp (u₁ - u₂) * q₀₁ := by
    simp only [q₁₀, q₀₁, h1]
    exact integral_const_mul _ _
  have hE := Real.exp_pos (u₁ - u₂)
  refine ⟨h10 ▸ mul_pos hE h01, h01, ?_, ?_⟩
  · have h2 := hodds (u₁ - u₂)
    have h3 : Real.sigmoid (u₁ - u₂) * (1 + Real.exp (u₁ - u₂)) = Real.exp (u₁ - u₂) := by
      linear_combination h2
    rw [h10, div_eq_iff (by positivity)]
    linear_combination (-q₀₁) * h3
  · rw [h10, mul_div_assoc, div_self h01.ne', mul_one, Real.log_exp]

end Strzalecki.ConsiderationDynamic
