/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDiscreteChoice.PerturbedDemand
import StrzaleckiLogitMixtures.EntropyCost

/-!
# Perturbed utility without gross substitutes, and heterogeneous costs

Strzalecki, *Stochastic Choice Theory*, Sections 10.5.3 (p. 145) and 10.8 (p. 150).

* Simple perturbed utility need not satisfy gross substitutes and alternating signs
  (`claim_10_8_not_grossSubstitutes`): for three goods take the gradient of
  `log (e^{v₀} + e^{v₁} + e^{v₂} + 4 e^{(v₁ + v₂)/2})`. So it is strictly weaker than simple IARU.
* The model of Allen and Rehbeck: if every individual maximises `v · p - c(p, ω)`, then average
  demand maximises `v · p - c̄(p)` for one cost function `c̄`, and it is a subgradient of the
  average indirect utility.
* With menu variation the general form of perturbed utility has no content (p. 149).
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

/-! ### A perturbed utility with complements -/

/-- The sum `e^{v₀} + e^{v₁} + e^{v₂} + 4 e^{(v₁ + v₂)/2}`. -/
noncomputable def pairSum (v : Fin 3 → ℝ) : ℝ :=
  Real.exp (v 0) + Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)

/-- The sum is positive. -/
theorem pairSum_pos (v : Fin 3 → ℝ) : 0 < pairSum v := by
  unfold pairSum
  positivity

/-- **Logit with a bundle**: besides the goods `0, 1, 2` there is a bundle that counts half as good
`1` and half as good `2`, and its utility is the average of theirs. -/
noncomputable def pairDemand : DemandSystem (Fin 3) where
  P v := ![Real.exp (v 0) / pairSum v,
    (Real.exp (v 1) + 2 * Real.exp ((v 1 + v 2) / 2)) / pairSum v,
    (Real.exp (v 2) + 2 * Real.exp ((v 1 + v 2) / 2)) / pairSum v]
  nonneg v x := by
    have h := pairSum_pos v
    fin_cases x
    · exact div_nonneg (Real.exp_pos _).le h.le
    · exact div_nonneg (by positivity) h.le
    · exact div_nonneg (by positivity) h.le
  sum_eq_one v := by
    have h := (pairSum_pos v).ne'
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    unfold pairSum
    ring

/-- The sum is smooth. -/
theorem contDiff_pairSum {n : WithTop ℕ∞} : ContDiff ℝ n pairSum := by
  unfold pairSum
  exact (((contDiff_apply ℝ ℝ 0).exp.add (contDiff_apply ℝ ℝ 1).exp).add
    (contDiff_apply ℝ ℝ 2).exp).add (contDiff_const.mul
      (((contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 2)).div_const 2).exp)

/-- The demand system is smooth. -/
theorem contDiff_pairDemand {n : WithTop ℕ∞} : ContDiff ℝ n pairDemand.P := by
  have h1 : ContDiff ℝ n fun v : Fin 3 → ℝ => 2 * Real.exp ((v 1 + v 2) / 2) :=
    contDiff_const.mul (((contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 2)).div_const 2).exp
  refine contDiff_pi.2 fun x => ?_
  fin_cases x
  · exact (contDiff_apply ℝ ℝ 0).exp.div contDiff_pairSum fun v => (pairSum_pos v).ne'
  · exact ((contDiff_apply ℝ ℝ 1).exp.add h1).div contDiff_pairSum fun v => (pairSum_pos v).ne'
  · exact ((contDiff_apply ℝ ℝ 2).exp.add h1).div contDiff_pairSum fun v => (pairSum_pos v).ne'

/-- The demand system is the gradient of the logarithm of the sum. -/
theorem isGradient_pairDemand : IsGradient (fun v => Real.log (pairSum v)) pairDemand := by
  intro v
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) v
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) v
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) v
  have h3 : HasFDerivAt pairSum _ v :=
    ((h0.exp.add h1.exp).add h2.exp).add (((h1.add h2).mul_const (2 : ℝ)⁻¹).exp.const_mul 4)
  refine (h3.log (pairSum_pos v).ne').congr_fderiv ?_
  have h4 := (pairSum_pos v).ne'
  ext w
  simp only [pairing_apply, dotProduct, Fin.sum_univ_three, pairDemand, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.add_apply]
  rw [← div_eq_mul_inv]
  field_simp
  ring

/-- The Jacobian of the demand system is positive definite on the vectors with sum zero. -/
theorem posDef_pairDemand : PosDefJacobian pairDemand := by
  intro v w hw hne
  have h1 := hasDerivAt_share_line (contDiff_pairDemand.differentiable one_ne_zero) v w 0
  rw [zero_smul, add_zero] at h1
  let A := Real.exp (v 0)
  let B := Real.exp (v 1)
  let C := Real.exp (v 2)
  let D := 4 * Real.exp ((v 1 + v 2) / 2)
  let m := (w 1 + w 2) / 2
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hC : 0 < C := Real.exp_pos _
  have hD : 0 < D := by positivity
  have he : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a * Real.exp (s * b)) (a * b) 0 := fun a b => by
    have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const b).exp).const_mul a
    simpa using h2
  have hS := ((((he A (w 0)).add (he B (w 1))).add (he C (w 2))).add (he D m))
  have hN := ((((he (A * w 0) (w 0)).add (he (B * w 1) (w 1))).add (he (C * w 2) (w 2))).add
    (he (D * m) m))
  have hq := hN.div hS (by
    simp only [Pi.add_apply, zero_mul, Real.exp_zero, mul_one, ne_eq]
    positivity)
  have e : ∀ s : ℝ, pairDemand.P (v + s • w) ⬝ᵥ w = (((fun s : ℝ => A * w 0 * Real.exp (s * w 0)) +
      (fun s => B * w 1 * Real.exp (s * w 1)) + (fun s => C * w 2 * Real.exp (s * w 2)) +
      fun s => D * m * Real.exp (s * m)) / ((fun s : ℝ => A * Real.exp (s * w 0)) +
      (fun s => B * Real.exp (s * w 1)) + (fun s => C * Real.exp (s * w 2)) +
      fun s => D * Real.exp (s * m))) s := by
    intro s
    have h3 := (pairSum_pos (v + s • w)).ne'
    have h4 : pairSum (v + s • w) = A * Real.exp (s * w 0) + B * Real.exp (s * w 1) +
        C * Real.exp (s * w 2) + D * Real.exp (s * m) := by
      simp only [pairSum, A, B, C, D, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Real.exp_add]
      congr 3
      ring
    have h5 : Real.exp (((v + s • w) 1 + (v + s • w) 2) / 2) = D / 4 * Real.exp (s * m) := by
      simp only [D, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← Real.exp_add]
      congr 1
      ring
    have h6 : ∀ i, Real.exp ((v + s • w) i) = Real.exp (v i) * Real.exp (s * w i) := fun i => by
      rw [← Real.exp_add]
      rfl
    simp only [dotProduct, Fin.sum_univ_three, pairDemand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h5, h6, h4]
    simp only [Pi.div_apply, Pi.add_apply, m, A, B, C]
    ring
  rw [h1.unique (hq.congr_of_eventuallyEq (Eventually.of_forall e))]
  simp only [Pi.add_apply, zero_mul, Real.exp_zero, mul_one]
  refine div_pos ?_ (by positivity)
  have hne' : w 0 - w 1 ≠ 0 ∨ w 0 - w 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Fin.sum_univ_three] at hw
    refine hne (funext fun i => ?_)
    fin_cases i <;> simp <;> linarith [hcon.1, hcon.2]
  have h7 : 0 < A * B * (w 0 - w 1) ^ 2 + A * C * (w 0 - w 2) ^ 2 := by
    rcases hne' with h8 | h8
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have h8 : 0 ≤ A * D * (w 0 - m) ^ 2 + B * C * (w 1 - w 2) ^ 2 + B * D * (w 1 - m) ^ 2 +
      C * D * (w 2 - m) ^ 2 := by positivity
  linarith [h7, h8]

/-- A function of `t` that is dominated by `a e^{-t} + b e^{-t/2}` goes to zero. -/
theorem tendsto_exp_neg_half (a b : ℝ) :
    Tendsto (fun t : ℝ => a * Real.exp (-t) + b * Real.exp (-(t / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := h1.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa using (h1.const_mul a).add (h2.const_mul b)

/-- The demand system satisfies full limit demand. -/
theorem fullLimit_pairDemand : FullLimitDemand pairDemand := by
  intro v x
  -- the remaining share is at most `(a + b e^{t/2}) / e^t`
  have key : ∀ (f : ℝ → ℝ) (a b : ℝ), (∀ t, 1 - f t ≤ (a + b * Real.exp (t / 2)) / Real.exp t) →
      (∀ t, f t ≤ 1) → Tendsto f atTop (𝓝 1) := fun f a b h1 h2 => by
    have h3 : Tendsto (fun t => 1 - (a * Real.exp (-t) + b * Real.exp (-(t / 2)))) atTop (𝓝 1) := by
      simpa using (tendsto_exp_neg_half a b).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun t => ?_) h2
    have h4 : (a + b * Real.exp (t / 2)) / Real.exp t =
        a * Real.exp (-t) + b * Real.exp (-(t / 2)) := by
      have h5 : Real.exp (-(t / 2)) = Real.exp (t / 2) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h5, Real.exp_neg]
      field_simp
    have h5 := h1 t
    rw [h4] at h5
    beta_reduce
    linarith
  have hhalf : ∀ s t : ℝ, Real.exp ((s + t) / 2) = Real.exp (s / 2) * Real.exp (t / 2) :=
    fun s t => by rw [add_div, Real.exp_add]
  have hbound : ∀ (r n : ℝ) (S : ℝ), 0 < n → n ≤ S → 0 ≤ r → r / S ≤ r / n :=
    fun r n S hn hS hr => div_le_div_of_nonneg_left hr hn hS
  fin_cases x
  · refine key _ (Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)) 0
      (fun t => ?_) fun t => pairDemand.le_one _ _
    have h1 := pairSum_pos (Function.update v 0 t)
    have h2 : pairSum (Function.update v 0 t) = Real.exp t +
        (Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)) := by
      simp [pairSum]
      ring
    have h3 : 1 - pairDemand.P (Function.update v 0 t) 0 =
        (Real.exp (v 1) + Real.exp (v 2) + 4 * Real.exp ((v 1 + v 2) / 2)) /
          pairSum (Function.update v 0 t) := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul]
      simp only [pairDemand, Matrix.cons_val_zero, Function.update_self]
      rw [div_mul_cancel₀ _ h1.ne', h2]
      ring
    change 1 - pairDemand.P (Function.update v 0 t) 0 ≤ _
    rw [h3, zero_mul, add_zero]
    refine hbound _ _ _ (Real.exp_pos t) ?_ (by positivity)
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)
  · refine key _ (Real.exp (v 0) + Real.exp (v 2)) (2 * Real.exp (v 2 / 2))
      (fun t => ?_) fun t => pairDemand.le_one _ _
    have h1 := pairSum_pos (Function.update v 1 t)
    have h2 : pairSum (Function.update v 1 t) = Real.exp t + (Real.exp (v 0) + Real.exp (v 2) +
        4 * (Real.exp (v 2 / 2) * Real.exp (t / 2))) := by
      simp [pairSum, hhalf]
      ring
    have h3 : 1 - pairDemand.P (Function.update v 1 t) 1 = (Real.exp (v 0) + Real.exp (v 2) +
        2 * Real.exp (v 2 / 2) * Real.exp (t / 2)) / pairSum (Function.update v 1 t) := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul]
      simp only [pairDemand, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), hhalf]
      rw [div_mul_cancel₀ _ h1.ne', h2]
      ring
    change 1 - pairDemand.P (Function.update v 1 t) 1 ≤ _
    rw [h3]
    refine hbound _ _ _ (Real.exp_pos t) ?_ (by positivity)
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)
  · refine key _ (Real.exp (v 0) + Real.exp (v 1)) (2 * Real.exp (v 1 / 2))
      (fun t => ?_) fun t => pairDemand.le_one _ _
    have h1 := pairSum_pos (Function.update v 2 t)
    have h2 : pairSum (Function.update v 2 t) = Real.exp t + (Real.exp (v 0) + Real.exp (v 1) +
        4 * (Real.exp (v 1 / 2) * Real.exp (t / 2))) := by
      simp [pairSum, hhalf]
      ring
    have h3 : 1 - pairDemand.P (Function.update v 2 t) 2 = (Real.exp (v 0) + Real.exp (v 1) +
        2 * Real.exp (v 1 / 2) * Real.exp (t / 2)) / pairSum (Function.update v 2 t) := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul]
      simp only [pairDemand, Matrix.cons_val, Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), hhalf]
      rw [div_mul_cancel₀ _ h1.ne', h2]
      ring
    change 1 - pairDemand.P (Function.update v 2 t) 2 ≤ _
    rw [h3]
    refine hbound _ _ _ (Real.exp_pos t) ?_ (by positivity)
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)

/-- The derivative of the sum in the utility of good `2`. -/
theorem hasDerivAt_pairSum (v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => pairSum (Function.update v 2 s))
      (Real.exp t + 2 * Real.exp ((v 1 + t) / 2)) t := by
  have h1 : (fun s => pairSum (Function.update v 2 s)) = fun s => Real.exp (v 0) + Real.exp (v 1) +
      Real.exp s + 4 * Real.exp ((v 1 + s) / 2) := funext fun s => by simp [pairSum]
  rw [h1]
  have h2 := (((hasDerivAt_id t).const_add (v 1)).div_const 2).exp.const_mul 4
  refine (((Real.hasDerivAt_exp t).const_add _).add h2).congr_deriv ?_
  simp only [id]
  ring

/-- The partial derivative of the share of good `0` in the utility of good `2`. -/
theorem pairDemand_partial (v : Fin 3 → ℝ) : sharePartial pairDemand 0 2 v =
    -(Real.exp (v 0) * (Real.exp (v 2) + 2 * Real.exp ((v 1 + v 2) / 2))) / pairSum v ^ 2 := by
  have h1 := (hasDerivAt_const (v 2) (Real.exp (v 0))).div (hasDerivAt_pairSum v (v 2)) (by
    rw [Function.update_eq_self]
    exact (pairSum_pos v).ne')
  rw [Function.update_eq_self, zero_mul, zero_sub] at h1
  rw [← h1.deriv]
  refine congrArg (fun f => deriv f (v 2)) (funext fun s => ?_)
  simp [pairDemand]

/-- **Simple perturbed utility need not satisfy conditions (iv) and (v)** (Strzalecki, pp. 145 and
149): `pairDemand` is a simple perturbed utility, but goods `1` and `2` are complements at some `v`,
and `∂²ρ₀/∂v₁∂v₂ < 0` there. In particular it is not a simple IARU, so that simple perturbed
utility is strictly more general. -/
theorem claim_10_8_not_grossSubstitutes : HasSimplePU pairDemand ∧
    (∃ v, 0 < sharePartial pairDemand 1 2 v) ∧
    (∃ v, mixedPartial (fun w => pairDemand.P w 0) [1, 2] v < 0) ∧ ¬ HasSimpleIARU pairDemand := by
  have hC := contDiff_pairDemand (n := ⊤)
  have hd : Differentiable ℝ pairDemand.P := hC.differentiable (by simp)
  let v : Fin 3 → ℝ := ![Real.log 13, 0, 0]
  have hv : Real.exp (v 0) = 13 := Real.exp_log (by norm_num)
  have hv1 : v 1 = 0 := rfl
  have hv2 : v 2 = 0 := rfl
  have hS : pairSum v = 19 := by
    rw [pairSum, hv, hv1, hv2]
    norm_num
  have h1 : 0 < sharePartial pairDemand 1 2 v := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).div_const 2).exp.const_mul 2).const_add (1 : ℝ)
    have h3 := hasDerivAt_pairSum v 0
    have h5 : Function.update v 2 (0 : ℝ) = v := Function.update_eq_self 2 v
    have h4 := h2.div h3 (by rw [h5, hS]; norm_num)
    have h6 : sharePartial pairDemand 1 2 v = deriv ((fun x : ℝ => 1 + 2 * Real.exp (id x / 2)) /
        fun s => pairSum (Function.update v 2 s)) 0 := by
      refine congrArg (fun f => deriv f 0) (funext fun s => ?_)
      simp [pairDemand, hv1]
    rw [h6, h4.deriv, h5, hS, hv1]
    norm_num
  refine ⟨hasSimplePU_of_conditions (hC.of_le le_top) fullLimit_pairDemand
    (isGradient_pairDemand.symmetricPartials hd) posDef_pairDemand, ⟨v, h1⟩, ⟨v, ?_⟩, fun h => ?_⟩
  · have h2 : ∀ a, mixedPartial (fun w => pairDemand.P w 0) [2] (Function.update v 1 a) =
        -(13 * (1 + 2 * Real.exp (a / 2))) / (14 + Real.exp a + 4 * Real.exp (a / 2)) ^ 2 :=
      fun a => by
        rw [mixedPartial_singleton, pairDemand_partial]
        have h3 : Function.update v 1 a 0 = v 0 := rfl
        have h4 : Function.update v 1 a 2 = 0 := rfl
        rw [pairSum, h3, h4, hv, Function.update_self, add_zero, Real.exp_zero]
        ring
    rw [mixedPartial]
    simp only [h2, hv1]
    have he := ((hasDerivAt_id (0 : ℝ)).div_const 2).exp
    have h3 := (((he.const_mul 2).const_add (1 : ℝ)).const_mul 13).neg
    have h4 := (((Real.hasDerivAt_exp 0).const_add (14 : ℝ)).add (he.const_mul 4)).pow 2
    have h5 := h3.div h4 (by simp; norm_num)
    have h6 := h5.deriv
    refine lt_of_eq_of_lt (Eq.trans ?_ h6) ?_
    · rfl
    · simp
      norm_num
  · have h2 := ((theorem_10_5 (hC.of_le le_top)).1 h).2.2.2.1 v 1 2 (by decide)
    linarith

/-! ### Heterogeneous costs: the model of Allen and Rehbeck -/

variable {X : Type*} [Fintype X] {Ω : Type*} [MeasurableSpace Ω]

/-- The probability distributions on `X`. -/
def closedSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {q | (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1}

/-- **The model of Allen and Rehbeck** (Strzalecki, p. 150): the individual `ω` maximises
`v · q - c(q, ω)` over the probability distributions `q` on `X`, and `p v ω` is a solution. -/
structure HeterogeneousPU (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (p : (X → ℝ) → Ω → X → ℝ) where
  /-- The individuals form a probability space. -/
  isProb : IsProbabilityMeasure P
  /-- Individual demand is measurable. -/
  measurable : ∀ v, Measurable (p v)
  /-- Individual demand is a probability distribution. -/
  mem : ∀ v ω, p v ω ∈ closedSimplex X
  /-- Individual demand is optimal. -/
  isMax : ∀ v ω, ∀ q ∈ closedSimplex X, v ⬝ᵥ q - c q ω ≤ v ⬝ᵥ p v ω - c (p v ω) ω
  /-- The cost of individual demand is integrable. -/
  integrable : ∀ v, Integrable (fun ω => c (p v ω) ω) P

/-- An assignment of probability distributions to individuals with the average `q` and an integrable
cost. -/
structure IsAssignment (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (q : X → ℝ) (r : Ω → X → ℝ) where
  /-- The assignment is measurable. -/
  measurable : Measurable r
  /-- Everybody gets a probability distribution. -/
  mem : ∀ ω, r ω ∈ closedSimplex X
  /-- The average of the assignment is `q`. -/
  average : ∀ x, ∫ ω, r ω x ∂P = q x
  /-- The cost of the assignment is integrable. -/
  integrable : Integrable (fun ω => c (r ω) ω) P

/-- **The cost of the representative agent** (Strzalecki, p. 150): the least average cost of an
assignment with the average `q`. -/
noncomputable def averageCost (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (q : X → ℝ) : ℝ :=
  sInf {y | ∃ r, IsAssignment P c q r ∧ y = ∫ ω, c (r ω) ω ∂P}

variable {P : Measure Ω} {c : (X → ℝ) → Ω → ℝ} {p : (X → ℝ) → Ω → X → ℝ}

/-- Bounded measurable demand is integrable. -/
theorem integrable_simplex [IsFiniteMeasure P] {r : Ω → X → ℝ} (hr : Measurable r)
    (hm : ∀ ω, r ω ∈ closedSimplex X) (x : X) : Integrable (fun ω => r ω x) P := by
  refine Integrable.of_bound (measurable_pi_iff.1 hr x).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((hm ω).1 x), ← (hm ω).2]
  exact Finset.single_le_sum (fun y _ => (hm ω).1 y) (Finset.mem_univ x)

/-- The average of `v · r` is `v` times the average of `r`. -/
theorem integral_dotProduct [IsFiniteMeasure P] {r : Ω → X → ℝ} (hr : Measurable r)
    (hm : ∀ ω, r ω ∈ closedSimplex X) (v : X → ℝ) : Integrable (fun ω => v ⬝ᵥ r ω) P ∧
      ∫ ω, v ⬝ᵥ r ω ∂P = v ⬝ᵥ fun x => ∫ ω, r ω x ∂P := by
  have h1 : ∀ x ∈ Finset.univ, Integrable (fun ω => v x * r ω x) P := fun x _ =>
    (integrable_simplex hr hm x).const_mul (v x)
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  simp only [dotProduct]
  rw [integral_finsetSum _ h1]
  exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

/-- Average demand is a demand system. -/
noncomputable def averageDemand (h : HeterogeneousPU P c p) : DemandSystem X where
  P v x := ∫ ω, p v ω x ∂P
  nonneg v x := integral_nonneg fun ω => (h.mem v ω).1 x
  sum_eq_one v := by
    have := h.isProb
    rw [← integral_finsetSum _ fun x _ => integrable_simplex (h.measurable v) (h.mem v) x]
    simp [(h.mem v _).2]

/-- The average indirect utility. -/
noncomputable def averageSurplus (P : Measure Ω) (c : (X → ℝ) → Ω → ℝ) (p : (X → ℝ) → Ω → X → ℝ)
    (v : X → ℝ) : ℝ := ∫ ω, (v ⬝ᵥ p v ω - c (p v ω) ω) ∂P

/-- The average indirect utility in terms of average demand. -/
theorem averageSurplus_eq (h : HeterogeneousPU P c p) (v : X → ℝ) : averageSurplus P c p v =
    v ⬝ᵥ (averageDemand h).P v - ∫ ω, c (p v ω) ω ∂P := by
  have := h.isProb
  obtain ⟨h1, h2⟩ := integral_dotProduct (P := P) (h.measurable v) (h.mem v) v
  rw [averageSurplus, integral_sub h1 (h.integrable v), h2]
  rfl

/-- No assignment does better on average than individual demand. -/
theorem HeterogeneousPU.assignment_le (h : HeterogeneousPU P c p) (v : X → ℝ) {q : X → ℝ}
    {r : Ω → X → ℝ} (hr : IsAssignment P c q r) :
    v ⬝ᵥ q - ∫ ω, c (r ω) ω ∂P ≤ averageSurplus P c p v := by
  have := h.isProb
  obtain ⟨h1, h2⟩ := integral_dotProduct (P := P) hr.measurable hr.mem v
  have h3 := (integral_dotProduct (P := P) (h.measurable v) (h.mem v) v).1
  rw [show q = fun x => ∫ ω, r ω x ∂P from funext fun x => (hr.average x).symm, ← h2,
    ← integral_sub h1 hr.integrable]
  exact integral_mono (h1.sub hr.integrable) (h3.sub (h.integrable v)) fun ω =>
    h.isMax v ω _ (hr.mem ω)

/-- **A representative agent** (Strzalecki, p. 150): average demand in the model of Allen and
Rehbeck maximises `v · q - c̄(q)` over all `q` that are the average of an assignment with an
integrable cost, where the cost function `c̄` does not depend on `v`. The value is the average
indirect utility. -/
theorem claim_10_8_representative_agent (h : HeterogeneousPU P c p) (v : X → ℝ) :
    IsAssignment P c ((averageDemand h).P v) (p v) ∧
    v ⬝ᵥ (averageDemand h).P v - averageCost P c ((averageDemand h).P v) = averageSurplus P c p v ∧
    ∀ q, (∃ r, IsAssignment P c q r) → v ⬝ᵥ q - averageCost P c q ≤
      v ⬝ᵥ (averageDemand h).P v - averageCost P c ((averageDemand h).P v) := by
  have h1 : IsAssignment P c ((averageDemand h).P v) (p v) :=
    ⟨h.measurable v, h.mem v, fun _ => rfl, h.integrable v⟩
  have h2 : ∀ q, (∃ r, IsAssignment P c q r) →
      v ⬝ᵥ q - averageCost P c q ≤ averageSurplus P c p v := fun q ⟨r, hr⟩ => by
    have h3 : v ⬝ᵥ q - averageSurplus P c p v ≤ averageCost P c q := by
      refine le_csInf ⟨_, r, hr, rfl⟩ ?_
      rintro y ⟨r', hr', rfl⟩
      linarith [h.assignment_le v hr']
    linarith
  have h3 : averageCost P c ((averageDemand h).P v) ≤ ∫ ω, c (p v ω) ω ∂P := by
    refine csInf_le ⟨v ⬝ᵥ (averageDemand h).P v - averageSurplus P c p v, ?_⟩ ⟨_, h1, rfl⟩
    rintro y ⟨r', hr', rfl⟩
    linarith [h.assignment_le v hr']
  have h4 := averageSurplus_eq h v
  have h5 := h2 _ ⟨_, h1⟩
  have h6 : v ⬝ᵥ (averageDemand h).P v - averageCost P c ((averageDemand h).P v) =
      averageSurplus P c p v := le_antisymm h5 (by linarith)
  exact ⟨h1, h6, fun q hq => h6 ▸ h2 q hq⟩

/-- **The generalised WDZ lemma** (Strzalecki, p. 150): average demand is a subgradient of the
average indirect utility, which is therefore convex. -/
theorem claim_10_8_generalised_wdz (h : HeterogeneousPU P c p) :
    IsSubgradient (averageSurplus P c p) (averageDemand h) ∧
      ConvexOn ℝ Set.univ (averageSurplus P c p) := by
  have h1 : IsSubgradient (averageSurplus P c p) (averageDemand h) := fun v w => by
    have h2 := h.assignment_le w (claim_10_8_representative_agent h v).1
    rw [averageSurplus_eq h v, dotProduct_sub, dotProduct_comm _ w, dotProduct_comm _ v]
    linarith
  exact ⟨h1, h1.convexOn⟩

/-- If average demand is continuous, it is the gradient of the average indirect utility, so that
changes of welfare are identified from demand (Strzalecki, p. 150). -/
theorem claim_10_8_generalised_wdz_gradient (h : HeterogeneousPU P c p)
    (hc : Continuous (averageDemand h).P) :
    IsGradient (averageSurplus P c p) (averageDemand h) :=
  (claim_10_8_generalised_wdz h).1.isGradient hc

/-- **The model of Allen and Rehbeck has instances with real heterogeneity**: two individuals with
the costs `±(q₀ - 1/2)` and two goods, one of whom always gets the first good for `v = 0`. -/
theorem claim_10_8_heterogeneous_instance : ∃ (P : Measure Bool) (c : (Fin 2 → ℝ) → Bool → ℝ)
    (p : (Fin 2 → ℝ) → Bool → Fin 2 → ℝ), HeterogeneousPU P c p ∧ p 0 true ≠ p 0 false := by
  let a : Bool → Fin 2 → ℝ := fun ω => if ω then ![1, 0] else ![0, 1]
  let p : (Fin 2 → ℝ) → Bool → Fin 2 → ℝ := fun v ω =>
    if v 1 + a ω 1 ≤ v 0 + a ω 0 then ![1, 0] else ![0, 1]
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨P, fun q ω => -(a ω ⬝ᵥ q), p, ⟨hP, fun v => measurable_of_countable _, fun v ω => ?_,
      fun v ω q hq => ?_, fun v => ?_⟩, fun he => ?_⟩
  · simp only [p]
    split_ifs
    · exact ⟨fun x => by fin_cases x <;> simp, by simp⟩
    · exact ⟨fun x => by fin_cases x <;> simp, by simp⟩
  · have h1 := hq.2
    have h2 := hq.1 0
    have h3 := hq.1 1
    rw [Fin.sum_univ_two] at h1
    have h4 : q 1 = 1 - q 0 := by linarith
    simp only [p]
    split_ifs with h5
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h4]
      nlinarith
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h4]
      nlinarith
  · exact Integrable.of_finite
  · have h1 := congrFun he 0
    simp only [p, a] at h1
    norm_num at h1

/-! ### Menu variation -/

omit [Fintype X] in
/-- **With menu variation the general form of perturbed utility has no content** (Strzalecki,
p. 149): if ties are allowed, zero utility and zero cost represent every stochastic choice
function. -/
theorem claim_10_8_no_bite (ρ : SCF X) : PURep 0 (fun _ => 0) ρ :=
  ⟨fun _ => EReal.zero_ne_bot, fun A _ p _ => by simp⟩

omit [Fintype X] in
/-- **This does not only come from ties** (Strzalecki, p. 149): for every stochastic choice function
with Positivity there is a real cost function for which `ρ(·, A)` is the unique solution in every
menu `A`, even with zero utility. -/
theorem claim_10_8_no_bite_unique {ρ : SCF X} (h : Positivity ρ) : ∃ c : (X → ℝ) → ℝ,
    PURep 0 (fun p => (c p : EReal)) ρ ∧ ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p →
      p ≠ ρ.P A → c (ρ.P A) < c p := by
  classical
  let c : (X → ℝ) → ℝ := fun p =>
    if ∃ B : Finset X, B.Nonempty ∧ p = ρ.P B then -((Function.support p).ncard : ℝ) else 0
  have hsupp : ∀ B : Finset X, Function.support (ρ.P B) = B := fun B => by
    ext x
    refine ⟨fun hx => ?_, fun hx => (h B x hx).ne'⟩
    by_contra hB
    exact hx (ρ.eq_zero B x hB)
  have hc : ∀ B : Finset X, B.Nonempty → c (ρ.P B) = -(B.card : ℝ) := fun B hB => by
    refine (ite_eq_left ⟨B, hB, rfl⟩).trans ?_
    rw [hsupp, Set.ncard_coe_finset]
  have hlt : ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p → p ≠ ρ.P A → c (ρ.P A) < c p := by
    intro A hA p hp hne
    rw [hc A hA]
    by_cases hB : ∃ B : Finset X, B.Nonempty ∧ p = ρ.P B
    · obtain ⟨B, hB, rfl⟩ := hB
      have hsub : B ⊆ A := fun x hx => by
        by_contra hxA
        exact (h B x hx).ne' (hp.eq_zero x hxA)
      have hcard := Finset.card_lt_card (hsub.ssubset_of_ne fun he => hne (by rw [he]))
      rw [hc B hB]
      exact neg_lt_neg (Nat.cast_lt.2 hcard)
    · rw [show c p = 0 from ite_eq_right hB]
      exact neg_neg_of_pos (Nat.cast_pos.2 hA.card_pos)
  refine ⟨c, ⟨fun p => EReal.coe_ne_bot _, fun A hA p hp => ?_⟩, hlt⟩
  have hle : c (ρ.P A) ≤ c p := by
    by_cases hne : p = ρ.P A
    · rw [hne]
    · exact (hlt A hA p hp hne).le
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

end Strzalecki.DiscreteChoice
