/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.InterdependentModel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Impossibility of first best mechanisms with interdependent values

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-161):
Proposition 9.1, due to Jehiel and Moldovanu.

The book assumes that the interim probabilities of every first best rule are differentiable with
derivatives that are never zero, and its proof adds the assumption that the interim utilities are
twice continuously differentiable. Here nothing is assumed about the interim utilities.

* `proposition_9_1_rigidity`: without any regularity assumption. If a first best rule is Bayesian
  incentive-compatible and the weights of agent `i` satisfy the second condition of the proposition
  for `a` and `b`, then the interim probability of `a` does not depend on his signal about `b`,
  except for countably many values of his signal about `a`.
* `proposition_9_1_local`: hence differentiability at one type, with a derivative that is not zero,
  excludes incentive compatibility. This is the weaker assumption mentioned on p. 160.
* `proposition_9_1`: the statement of the book. The denominators in its second condition are
  different from zero because of the first condition.
* `equation_9_7`, `equation_9_10`: the displays of the proof. For differentiable interim
  probabilities the equation (9.10), and in the same way (9.11), follows without the additional
  assumption, since the interim utility is differentiable with a differentiable gradient.

The signals are independent, with arbitrary distributions on the cube; densities are not needed in
this module. The weights are written `α j k i` for the weight of component `k` of the signal of
agent `j` in the utility of agent `i`.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

variable {I A : Type*} [Fintype A]

/-- **Display (9.7)** (Börgers, p. 160), the envelope theorem: in direction of the component `a` the
indirect utility of an agent with weights `c` has the derivative `c a * Q x a`, except for countably
many values of this component. -/
theorem equation_9_7 [DecidableEq A] {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T) {x : A → ℝ} (hx : x ∈ interdependentCube A) (a : A) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ C,
      HasDerivAt (fun r => interdependentIndirect c Q T (update x a r))
        (c a * Q (update x a s) a) s :=
  (interdependent_line_deriv (interdependent_line_subgradient h hx a)).2

/-- The gradient `c k * Q x k` as a linear functional. -/
noncomputable def interdependentGradient (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (x : A → ℝ) :
    (A → ℝ) →L[ℝ] ℝ :=
  ∑ k, (c k * Q x k) • (ContinuousLinearMap.proj k : (A → ℝ) →L[ℝ] ℝ)

theorem interdependentGradient_apply (c : A → ℝ) (Q : (A → ℝ) → A → ℝ) (x z : A → ℝ) :
    interdependentGradient c Q x z = ∑ k, c k * Q x k * z k := by
  simp [interdependentGradient]

/-- If the interim probabilities are continuous at an interior type, the indirect utility is
differentiable there, with the gradient `c k * Q x k`. -/
theorem interdependentIndirect_hasFDerivAt {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T) {x : A → ℝ} (hx : interdependentCube A ∈ nhds x)
    (hQ : ∀ k, ContinuousAt (fun y => Q y k) x) :
    HasFDerivAt (interdependentIndirect c Q T) (interdependentGradient c Q x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Filter.Tendsto (fun y => ∑ k, |c k * Q y k - c k * Q x k|) (nhds x) (nhds 0) := by
    have : ContinuousAt (fun y => ∑ k, |c k * Q y k - c k * Q x k|) x :=
      tendsto_finsetSum _ fun k _ => (((hQ k).const_mul (c k)).sub continuousAt_const).abs
    simpa [ContinuousAt] using this
  filter_upwards [hx, hlim.eventually (gt_mem_nhds hε)] with y hy hyε
  have hx' := mem_of_mem_nhds hx
  have h1 := h y hy x hx'
  have h2 := h x hx' y hy
  have e1 : ∑ k, c k * Q x k * (y - x) k = ∑ k, c k * Q x k * y k - ∑ k, c k * Q x k * x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, mul_sub]
  have e2 : ∑ k, c k * Q y k * (y - x) k = ∑ k, c k * Q y k * y k - ∑ k, c k * Q y k * x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, mul_sub]
  have e3 : ∑ k, c k * Q y k * (y - x) k - ∑ k, c k * Q x k * (y - x) k ≤ ε * ‖y - x‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ k, (c k * Q y k * (y - x) k - c k * Q x k * (y - x) k)
        ≤ ∑ k, |c k * Q y k - c k * Q x k| * ‖y - x‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sub_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) k) (abs_nonneg _)
      _ = (∑ k, |c k * Q y k - c k * Q x k|) * ‖y - x‖ := by rw [Finset.sum_mul]
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hyε.le (norm_nonneg _)
  rw [interdependentGradient_apply, Real.norm_eq_abs, abs_le]
  unfold interdependentIndirect at h1 h2 ⊢
  have hn : 0 ≤ ε * ‖y - x‖ := by positivity
  constructor <;> linarith

/-- **Displays (9.8)-(9.10) and (9.11)** (Börgers, pp. 160-161): if the interim probabilities are
differentiable at the interior types, then at each of them the cross derivatives, multiplied by the
weights, are equal. For the weights of agent `i` this is (9.10), for those of the welfare function
(9.11). Twice continuous differentiability of the interim utility is not assumed. -/
theorem equation_9_10 [DecidableEq A] {c : A → ℝ} {Q : (A → ℝ) → A → ℝ} {T : (A → ℝ) → ℝ}
    (h : IsInterdependentTruthful c Q T)
    (hQ : ∀ x ∈ interior (interdependentCube A), ∀ k, DifferentiableAt ℝ (fun y => Q y k) x)
    {x : A → ℝ} (hx : x ∈ interior (interdependentCube A)) (a b : A) :
    c a * fderiv ℝ (fun y => Q y a) x (Pi.single b 1) =
      c b * fderiv ℝ (fun y => Q y b) x (Pi.single a 1) := by
  have h1 : ∀ᶠ y in nhds x,
      HasFDerivAt (interdependentIndirect c Q T) (interdependentGradient c Q y) y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact interdependentIndirect_hasFDerivAt h (mem_interior_iff_mem_nhds.1 hy)
      fun k => (hQ y hy k).continuousAt
  have h2 : HasFDerivAt (interdependentGradient c Q) (∑ k, ((c k) •
      (fderiv ℝ (fun y => Q y k) x)).smulRight
        (ContinuousLinearMap.proj k : (A → ℝ) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    exact ((hQ x hx k).hasFDerivAt.const_mul (c k)).smul_const
      (ContinuousLinearMap.proj k : (A → ℝ) →L[ℝ] ℝ)
  have h3 := second_derivative_symmetric_of_eventually h1 h2 (Pi.single b 1) (Pi.single a 1)
  simpa [Pi.single_apply] using h3

variable [Fintype I] [DecidableEq I] {μ : I → Measure (A → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **Proposition 9.1 without regularity assumptions** (Börgers, pp. 159-161). Suppose that a first
best rule is part of a Bayesian incentive-compatible mechanism, and that for agent `i` the relative
weight of his signals about `a` and `b` in his own utility differs from the relative weight in the
welfare function. Then the interim probability of `a` does not change with his signal about `b`,
except for countably many values of his signal about `a`. -/
theorem proposition_9_1_rigidity [DecidableEq A]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t)
    (hIC : IsInterdependentBIC μ α q t) {i : I} {a b : A}
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    {x : A → ℝ} (hx : x ∈ interdependentCube A) {β β' : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) 1 \ C,
      interdependentProb μ q i (update (update x b β) a σ) a =
        interdependentProb μ q i (update (update x b β') a σ) a := by
  obtain ⟨T, hT⟩ := interdependentFirstBest_truthful hμ hq hf i
  exact interdependent_independence ((interdependentBIC_iff hμ hq ht).1 hIC i) hT hw hx hβ hβ'

/-- **Proposition 9.1, local form** (Börgers, p. 160: the condition is needed for some type only).
Let `q` be a first best rule. If there are an agent `i`, two alternatives `a` and `b` for which the
relative weights differ, and one type `x` of agent `i` at which the interim probability of `a` is
differentiable with a derivative with respect to the signal about `b` that is not zero, then `q` is
not part of a Bayesian incentive-compatible mechanism. No smoothness of the interim utility and
nothing about other types is assumed. -/
theorem proposition_9_1_local [DecidableEq A]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A) {α : I → A → I → ℝ}
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A}
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    {x : A → ℝ} (hx : x ∈ interdependentCube A) {L : (A → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (fun y => interdependentProb μ q i y a) L (interdependentCube A) x)
    (hLb : L (Pi.single b 1) ≠ 0) {t : I → (I → A → ℝ) → ℝ}
    (ht : IsInterdependentTransfer μ t) : ¬ IsInterdependentBIC μ α q t := by
  intro hIC
  have hab : a ≠ b := by
    rintro rfl
    exact hw rfl
  exact hLb (interdependent_deriv_zero hab (fun x hx β hβ β' hβ' =>
    proposition_9_1_rigidity hμ hq hf ht hIC hw hx hβ hβ') hx hL)

/-- If the weight of the signal about `b` in the welfare function is zero for agent `i`, then the
first condition of Proposition 9.1 fails. -/
theorem interdependentWeight_ne_zero [DecidableEq A]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ}
    (h1 : ∀ q, IsInterdependentRule q → IsInterdependentFirstBest α q → ∀ (i : I) (a : A),
      DifferentiableOn ℝ (fun x => interdependentProb μ q i x a) (interdependentCube A) ∧
        ∀ b, ∀ x ∈ interdependentCube A, fderivWithin ℝ (fun x => interdependentProb μ q i x a)
          (interdependentCube A) x (Pi.single b 1) ≠ 0)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    (i : I) (b : A) : interdependentWeight α i b ≠ 0 := by
  intro hb
  have h0 : (0 : A → ℝ) ∈ interdependentCube A := fun k => ⟨le_rfl, zero_le_one⟩
  obtain ⟨T, hT⟩ := interdependentFirstBest_truthful hμ hq hf i
  have hall : ∀ a, interdependentWeight α i a = 0 := by
    intro a
    by_contra ha
    have hab : a ≠ b := by
      rintro rfl
      exact ha hb
    refine (h1 q hq hf i a).2 b 0 h0 (interdependent_deriv_zero hab (fun x hx β hβ β' hβ' => ?_) h0
      ((h1 q hq hf i a).1 0 h0).hasFDerivWithinAt)
    obtain ⟨C, hC, h⟩ := interdependent_gradient hT hT hab (l := 1) (m := 0)
      (by rw [hb, mul_zero, mul_zero]) hx hβ hβ'
    refine ⟨C, hC, fun σ hσ => mul_left_cancel₀ ?_ (h σ hσ)⟩
    rwa [one_mul, zero_mul, sub_zero]
  -- the first best rule which ignores the signal of agent `i`
  have hW : ∀ k (θ : I → A → ℝ),
      interdependentWelfare α k (update θ i 0) = interdependentWelfare α k θ := by
    intro k θ
    rw [interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [hall, zero_mul, zero_mul]
    · rw [update_of_ne hj]
  have hq' : IsInterdependentRule (fun θ => q (update θ i 0)) :=
    ⟨measurable_pi_iff.2 fun k => interdependentRule_measurable hq i 0 k,
      fun θ hθ => hq.nonneg _ (interdependentProfile_update hθ i h0),
      fun θ hθ => hq.sum_one _ (interdependentProfile_update hθ i h0)⟩
  have hf' : IsInterdependentFirstBest α (fun θ => q (update θ i 0)) := by
    intro θ hθ k hk l
    have h := hf _ (interdependentProfile_update hθ i h0) k hk l
    rwa [hW, hW] at h
  refine (h1 _ hq' hf' i b).2 b 0 h0 ?_
  have e : (fun x => interdependentProb μ (fun θ => q (update θ i 0)) i x b) =
      fun _ => interdependentProb μ q i 0 b := by
    funext x
    simp only [interdependentProb, update_idem]
  rw [e, fderivWithin_const_apply]
  rfl

/-- **Proposition 9.1** (Börgers, pp. 159-160; Jehiel and Moldovanu). Assume that the interim
probabilities of every first best rule are differentiable on the cube and that their partial
derivatives are never zero. Assume also that there are an agent `i` and two alternatives `a` and `b`
such that the relative weight of his signals about them in his utility differs from their relative
weight in the welfare function. Then no first best direct mechanism is Bayesian
incentive-compatible.

The assumption in the proof of the book that interim utilities are twice continuously differentiable
is not needed. The first condition implies that the denominator on the right is not zero. -/
theorem proposition_9_1 [DecidableEq A] (hμ : ∀ i, ∀ᵐ x ∂μ i, x ∈ interdependentCube A)
    {α : I → A → I → ℝ}
    (hα : ∀ j k i, α j k i ≠ 0)
    (h1 : ∀ q, IsInterdependentRule q → IsInterdependentFirstBest α q → ∀ (i : I) (a : A),
      DifferentiableOn ℝ (fun x => interdependentProb μ q i x a) (interdependentCube A) ∧
        ∀ b, ∀ x ∈ interdependentCube A, fderivWithin ℝ (fun x => interdependentProb μ q i x a)
          (interdependentCube A) x (Pi.single b 1) ≠ 0)
    (h2 : ∃ (i : I) (a b : A), α i a i / α i b i ≠ (∑ j, α i a j) / ∑ j, α i b j)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  obtain ⟨i, a, b, hab⟩ := h2
  have hb := interdependentWeight_ne_zero hμ h1 hq hf i b
  have h0 : (0 : A → ℝ) ∈ interdependentCube A := fun k => ⟨le_rfl, zero_le_one⟩
  refine proposition_9_1_local hμ hq hf (i := i) (a := a) (b := b) ?_ h0
    ((h1 q hq hf i a).1 0 h0).hasFDerivWithinAt ((h1 q hq hf i a).2 b 0 h0) ht
  intro h
  refine hab ((div_eq_div_iff (hα i b i) hb).2 ?_)
  rw [mul_comm (∑ j, α i a j)]
  exact h

end Borgers.VotingInterdependence
