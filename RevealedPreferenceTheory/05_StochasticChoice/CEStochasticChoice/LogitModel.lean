/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Gumbel
import CEStochasticChoice.IndependentUtility
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Luce's model and the logit model

Chambers and Echenique, *Revealed Preference Theory*, §7.2.2, pp. 106-107: the logistic form of
binary choice probabilities, equation (7.12), and Proposition 7.7: independent Gumbel shocks to
utility generate Luce's model.

The set `X` is arbitrary, not only finite, as the book allows from p. 107 on. The shocks are any
independent random variables with the given distribution; `gumbelMeasure 1` on `ℝ^X` is an instance.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology

variable {X : Type*} [DecidableEq X]

/-! ### The logit form -/

/-- **The logistic function is a distribution function** (p. 106): `φ(t) = e^t / (1 + e^t)` is
strictly increasing and continuous, with limits zero and one. -/
theorem claim_7_2_logistic_is_cdf :
    (∀ t : ℝ, Real.sigmoid t = Real.exp t / (1 + Real.exp t)) ∧ StrictMono Real.sigmoid ∧
      Continuous Real.sigmoid ∧ Tendsto Real.sigmoid atBot (𝓝 0) ∧
        Tendsto Real.sigmoid atTop (𝓝 1) := by
  refine ⟨fun t => ?_, Real.sigmoid_strictMono, (by fun_prop), Real.tendsto_sigmoid_atBot,
    Real.tendsto_sigmoid_atTop⟩
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos t
  field_simp
  ring

/-- **The logistic form of binary choice** (p. 106): in a Luce model with index `u` and
`v(x) = log u(x)`, for `x ≠ y`, `q_{x,y} = u(x) / (u(x) + u(y))
= e^{v(x)-v(y)} / (1 + e^{v(x)-v(y)}) = φ(v(x) - v(y))`. -/
theorem claim_7_2_logistic {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) {x y : X}
    (hxy : x ≠ y) :
    binaryProb C x y = u x / (u x + u y) ∧
      binaryProb C x y = Real.exp (Real.log (u x) - Real.log (u y)) /
        (1 + Real.exp (Real.log (u x) - Real.log (u y))) ∧
      binaryProb C x y = Real.sigmoid (Real.log (u x) - Real.log (u y)) := by
  have hx := luce_index_pos h x
  have hy := luce_index_pos h y
  have h1 : binaryProb C x y = u x / (u x + u y) := by
    rw [binaryProb, h.2 _ x (by simp), Finset.sum_pair hxy]
  have h2 : u x / (u x + u y) = Real.exp (Real.log (u x) - Real.log (u y)) /
      (1 + Real.exp (Real.log (u x) - Real.log (u y))) := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    field_simp
    ring
  exact ⟨h1, h1.trans h2, (h1.trans h2).trans (claim_7_2_logistic_is_cdf.1 _).symm⟩

omit [DecidableEq X] in
/-- **Equation (7.12)** (Chambers-Echenique, p. 106): in a Luce model with index `u` and
`v = log u`, `P_A(x) = e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem equation_7_12 {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) {A : Finset X}
    {x : X} (hx : x ∈ A) :
    C.P A x = Real.exp (Real.log (u x)) / ∑ y ∈ A, Real.exp (Real.log (u y)) := by
  rw [h.2 A x hx, Real.exp_log (luce_index_pos h x)]
  congr 1
  exact Finset.sum_congr rfl fun y _ => (Real.exp_log (luce_index_pos h y)).symm

/-! ### Independent shocks to utility -/

/-- **Choice with independent shocks, weak inequalities** (p. 107): the probability that `x` has the
highest utility `v + ε` in `A`, ties included, is `∫ ∏_{y ∈ A, y ≠ x} G(v(x) - v(y) + t) dG(t)`. -/
theorem weak_choice_eq_integral {S : Type*} [MeasurableSpace S] {Q : Measure S} {ε : X → S → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hind : iIndepFun ε Q)
    (hε : ∀ x, Measurable (ε x)) (hlaw : ∀ x, Q.map (ε x) = μ) (v : X → ℝ) (A : Finset X)
    (x : X) : Q.real {s | ∀ y ∈ A, v y + ε y s ≤ v x + ε x s} =
      ∫ t, ∏ y ∈ A.erase x, μ.real (Set.Iic (v x - v y + t)) ∂μ := by
  rw [← iid_probability hind hε hlaw (fun y t => Set.Iic (v x - v y + t))
    (fun y => measurableSet_le measurable_snd (measurable_const.add measurable_fst)) A x]
  congr 1
  ext s
  constructor
  · intro h y hy
    have := h y (Finset.mem_of_mem_erase hy)
    exact Set.mem_Iic.2 (by linarith)
  · intro h y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    · have := Set.mem_Iic.1 (h y (Finset.mem_erase.2 ⟨hyx, hy⟩))
      linarith

/-- **Choice with independent shocks, strict inequalities** (p. 107): the probability that `x` has a
higher utility `v + ε` than every other element of `A`. -/
theorem strict_choice_eq_integral {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {ε : X → S → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hind : iIndepFun ε Q)
    (hε : ∀ x, Measurable (ε x)) (hlaw : ∀ x, Q.map (ε x) = μ) (v : X → ℝ) (A : Finset X)
    (x : X) : Q.real {s | ∀ y ∈ A, y ≠ x → v y + ε y s < v x + ε x s} =
      ∫ t, ∏ y ∈ A.erase x, μ.real (Set.Iio (v x - v y + t)) ∂μ := by
  rw [← iid_probability hind hε hlaw (fun y t => Set.Iio (v x - v y + t))
    (fun y => measurableSet_lt measurable_snd (measurable_const.add measurable_fst)) A x]
  congr 1
  ext s
  constructor
  · intro h y hy
    have := h y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
    exact Set.mem_Iio.2 (by linarith)
  · intro h y hy hyx
    have := Set.mem_Iio.1 (h y (Finset.mem_erase.2 ⟨hyx, hy⟩))
    linarith

omit [DecidableEq X] in
/-- **The logit model** (Proposition 7.7, p. 107), the value of the choice probabilities: for
independent shocks with the Gumbel distribution of parameter `α`, the probability that `x` has the
highest utility `v + ε` in `A` is `e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem gumbel_choice_probability {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {ε : X → S → ℝ} {α : ℝ} (hα : 0 < α) (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x))
    (hlaw : ∀ x, Q.map (ε x) = gumbelMeasure α) (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    Q.real {s | ∀ y ∈ A, v y + ε y s ≤ v x + ε x s} =
      Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  classical
  have := isProbabilityMeasure_gumbel hα
  rw [weak_choice_eq_integral hind hε hlaw v A x]
  have h1 : ∀ t, ∏ y ∈ A.erase x, (gumbelMeasure α).real (Set.Iic (v x - v y + t)) =
      Real.exp (-α * Real.exp (-t) * ∑ y ∈ A.erase x, Real.exp (v y - v x)) := by
    intro t
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [gumbel_real_Iic hα, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp only [h1]
  have hm : Measurable fun t : ℝ =>
      Real.exp (-α * Real.exp (-t) * ∑ y ∈ A.erase x, Real.exp (v y - v x)) := by fun_prop
  rw [integral_gumbel hα hm]
  have h0 : 0 ≤ ∑ y ∈ A.erase x, Real.exp (v y - v x) :=
    Finset.sum_nonneg fun y _ => (Real.exp_pos _).le
  have h2 : ∀ d ∈ Set.Ioi (0 : ℝ), α * Real.exp (-(α * d)) * Real.exp (-α *
      Real.exp (- -Real.log d) * ∑ y ∈ A.erase x, Real.exp (v y - v x)) =
        α * Real.exp (-(α * (1 + ∑ y ∈ A.erase x, Real.exp (v y - v x))) * d) := by
    intro d hd
    rw [neg_neg, Real.exp_log hd, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.2 (mul_pos hα (by linarith)))]
  have h3 : ∑ y ∈ A, Real.exp (v y) =
      Real.exp (v x) * (1 + ∑ y ∈ A.erase x, Real.exp (v y - v x)) := by
    rw [← Finset.add_sum_erase A _ hx, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := Real.exp_pos (v x)
  rw [h3, mul_zero, Real.exp_zero]
  field_simp

omit [DecidableEq X] in
/-- **Proposition 7.7** (Holman and Marley; Chambers-Echenique, p. 107): let `ε(x)`, `x ∈ X`, be
independent with distribution function `G(a) = exp(-exp(-a))`, and let
`P_A(x) = Pr(v(y) + ε(y) ≤ v(x) + ε(x) for all y ∈ A)`. Then the system conforms to Luce's model
with index `u(x) = e^{v(x)}`. -/
theorem proposition_7_7 {S : Type*} [MeasurableSpace S] {Q : Measure S} {ε : X → S → ℝ}
    (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x))
    (hG : ∀ x a, Q.real {s | ε x s ≤ a} = Real.exp (-Real.exp (-a))) (v : X → ℝ)
    {C : ChoiceProbabilities X}
    (hC : ∀ A : Finset X, ∀ x ∈ A, C.P A x = Q.real {s | ∀ y ∈ A, v y + ε y s ≤ v x + ε x s}) :
    LuceIndex C fun x => Real.exp (v x) := by
  have hprob := hind.isProbabilityMeasure
  have hlaw : ∀ x, Q.map (ε x) = gumbelMeasure 1 := by
    intro x
    refine eq_gumbel_of_cdf one_pos fun a => ?_
    rw [cdf_eq_real, map_measureReal_apply (hε x) measurableSet_Iic, neg_one_mul]
    exact hG x a
  exact ⟨fun x => (Real.exp_pos _).le, fun A x hx =>
    (hC A x hx).trans (gumbel_choice_probability one_pos hind hε hlaw v hx)⟩

omit [DecidableEq X] in
/-- **The logit system exists** (Proposition 7.7, p. 107): independent Gumbel shocks exist on `ℝ^X`
for every set `X`, and the probabilities `Pr(v(y) + ε(y) ≤ v(x) + ε(x) for all y ∈ A)` form a system
of choice probabilities, which conforms to Luce's model with index `e^v`. -/
theorem proposition_7_7_exists (v : X → ℝ) :
    ∃ C : ChoiceProbabilities X, (∀ A : Finset X, ∀ x ∈ A, C.P A x =
        (Measure.infinitePi fun _ : X => gumbelMeasure 1).real
          {e | ∀ y ∈ A, v y + e y ≤ v x + e x}) ∧ LuceIndex C fun x => Real.exp (v x) := by
  classical
  have := isProbabilityMeasure_gumbel one_pos
  have hu : ∀ x, 0 < Real.exp (v x) := fun x => Real.exp_pos _
  obtain ⟨hind, hlaw⟩ := canonical_shocks (X := X) (gumbelMeasure 1)
  refine ⟨luceSystem _ hu, fun A x hx => ?_, luceSystem_index _ hu⟩
  rw [(luceSystem_index _ hu).2 A x hx]
  exact (gumbel_choice_probability one_pos hind (fun x => measurable_pi_apply x) hlaw v hx).symm

omit [DecidableEq X] in
/-- **Differences of Gumbel shocks are logistic** (p. 106): for independent `ε(x)`, `ε(y)` with the
Gumbel distribution, `Pr(ε(y) - ε(x) ≤ t) = φ(t)`. So `q_{x,y}` is the probability that a logistic
random variable is below `v(x) - v(y)`. -/
theorem claim_7_2_gumbel_difference {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {ε : X → S → ℝ} (hind : iIndepFun ε Q) (hε : ∀ x, Measurable (ε x))
    (hlaw : ∀ x, Q.map (ε x) = gumbelMeasure 1) {x y : X} (hxy : x ≠ y) (t : ℝ) :
    Q.real {s | ε y s - ε x s ≤ t} = Real.sigmoid t := by
  classical
  have h := gumbel_choice_probability one_pos hind hε hlaw (fun z => if z = x then t else 0)
    (A := {x, y}) (x := x) (by simp)
  rw [Finset.sum_pair hxy, ite_eq_left rfl, ite_eq_right hxy.symm, Real.exp_zero, add_comm] at h
  rw [claim_7_2_logistic_is_cdf.1, ← h]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, le_refl, true_and, ite_eq_right hxy.symm, ite_true]
  constructor <;> intro h <;> linarith

end CE.StochasticChoice
