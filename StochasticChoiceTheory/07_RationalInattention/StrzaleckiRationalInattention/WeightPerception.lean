/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.MutualInformationChoice

/-!
# Example 6.7: weight perception with mutual information

Strzalecki, *Stochastic Choice Theory*, Example 6.7 (p. 90). The agent is rewarded with `w` for the
choice of the heavier of two objects. `example_6_7_symmetric` solves (6.5) for an arbitrary
symmetric prior on the pairs of weights, and `example_6_7` derives the choice probabilities of the
agent, with Lemma 6.6, if the prior has finite support. They only depend on the sign of the
difference of the weights: the psychometric function is a step function.

The solution of (6.5) is unique only if the two weights differ with positive probability; the book
does not say this (`example_6_7_equal_weights`).
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice

/-- The payoff of Example 6.7: `w` if the chosen object, `0` for the left and `1` for the right one,
is strictly heavier. The state is the pair of weights. -/
noncomputable def weightPayoff (w : ℝ) (x : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if s (1 - x) < s x then w else 0

/-- The step function of Example 6.7, as a function of the two weights. -/
noncomputable def stepFunction (κ w : ℝ) (s : Fin 2 → ℝ) : ℝ :=
  if s 1 < s 0 then Real.exp (w / κ) / (Real.exp (w / κ) + 1)
  else if s 0 < s 1 then 1 / (Real.exp (w / κ) + 1) else 1 / 2

/-- The objective in Example 6.7 is largest at one half. -/
theorem log_add_log_le {E a : ℝ} (hE : 1 < E) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Real.log (a * E + (1 - a)) + Real.log (a + (1 - a) * E) ≤ 2 * Real.log ((E + 1) / 2) ∧
      (Real.log (a * E + (1 - a)) + Real.log (a + (1 - a) * E) = 2 * Real.log ((E + 1) / 2) →
        a = 1 / 2) := by
  have h2 : 0 < a * E + (1 - a) := by nlinarith
  have h3 : 0 < a + (1 - a) * E := by nlinarith
  have h4 : 0 < (E + 1) / 2 := by linarith
  have h5 : 2 * Real.log ((E + 1) / 2) = Real.log (((E + 1) / 2) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  have h6 : ((E + 1) / 2) ^ 2 - (a * E + (1 - a)) * (a + (1 - a) * E) =
      ((a - 1 / 2) * (E - 1)) ^ 2 := by ring
  rw [h5, ← Real.log_mul h2.ne' h3.ne']
  refine ⟨Real.log_le_log (mul_pos h2 h3) ?_, fun h => ?_⟩
  · linarith [sq_nonneg ((a - 1 / 2) * (E - 1))]
  · have h7 := Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos h2 h3)) (Set.mem_Ioi.2 (pow_pos h4 2)) h
    rw [h7, sub_self, eq_comm, pow_eq_zero_iff two_ne_zero, mul_eq_zero] at h6
    rcases h6 with h8 | h8 <;> linarith

/-- **Example 6.7, problem (6.5) for an arbitrary symmetric prior** (Strzalecki, p. 90): `P` is a
probability measure on pairs of weights with `P(s(l) > s(r)) = P(s(l) < s(r)) = t`. The objective of
(6.5) at the probability `a` of the left object is `t` times the symmetric function in the book; so
`a = 1/2` is a solution, and it is the only solution if `t > 0`. -/
theorem example_6_7_symmetric {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (P : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure P] {t : ℝ} (h1 : P.real {s | s 1 < s 0} = t)
    (h2 : P.real {s | s 0 < s 1} = t) :
    (∀ a : ℝ, ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
        (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P =
      t * (Real.log (a * Real.exp (w / κ) + (1 - a)) +
        Real.log (a + (1 - a) * Real.exp (w / κ)))) ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
          (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P ≤
        ∫ s, Real.log (1 / 2 * Real.exp (weightPayoff w 0 s / κ) +
          (1 - 1 / 2) * Real.exp (weightPayoff w 1 s / κ)) ∂P ∧
      (0 < t → ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
          (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P =
        ∫ s, Real.log (1 / 2 * Real.exp (weightPayoff w 0 s / κ) +
          (1 - 1 / 2) * Real.exp (weightPayoff w 1 s / κ)) ∂P → a = 1 / 2) := by
  have m1 : MeasurableSet {s : Fin 2 → ℝ | s 1 < s 0} :=
    measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)
  have m2 : MeasurableSet {s : Fin 2 → ℝ | s 0 < s 1} :=
    measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)
  have key : ∀ a : ℝ, ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
      (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P =
        t * (Real.log (a * Real.exp (w / κ) + (1 - a)) +
          Real.log (a + (1 - a) * Real.exp (w / κ))) := by
    intro a
    have h3 : ∀ s : Fin 2 → ℝ, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
        (1 - a) * Real.exp (weightPayoff w 1 s / κ)) =
          Set.indicator {s : Fin 2 → ℝ | s 1 < s 0}
            (fun _ => Real.log (a * Real.exp (w / κ) + (1 - a))) s +
          Set.indicator {s : Fin 2 → ℝ | s 0 < s 1}
            (fun _ => Real.log (a + (1 - a) * Real.exp (w / κ))) s := by
      intro s
      rcases lt_trichotomy (s 0) (s 1) with h | h | h
      · simp [weightPayoff, Set.indicator, h, h.not_gt]
      · simp [weightPayoff, Set.indicator, h]
      · simp [weightPayoff, Set.indicator, h, h.not_gt]
    simp only [h3]
    rw [integral_add ((integrable_const _).indicator m1) ((integrable_const _).indicator m2),
      integral_indicator_const _ m1, integral_indicator_const _ m2, h1, h2, smul_eq_mul,
      smul_eq_mul, mul_add]
  refine ⟨key, fun a h0 h3 => ?_⟩
  have ht : 0 ≤ t := h1 ▸ measureReal_nonneg
  have hE : 1 < Real.exp (w / κ) := Real.one_lt_exp_iff.2 (div_pos hw hκ)
  have e : Real.log (1 / 2 * Real.exp (w / κ) + (1 - 1 / 2)) +
      Real.log (1 / 2 + (1 - 1 / 2) * Real.exp (w / κ)) =
        2 * Real.log ((Real.exp (w / κ) + 1) / 2) := by
    rw [two_mul]
    congr 2 <;> ring
  obtain ⟨h4, h5⟩ := log_add_log_le hE h0 h3
  rw [key, key, e]
  exact ⟨mul_le_mul_of_nonneg_left h4 ht, fun h6 h7 => h5 (mul_left_cancel₀ h6.ne' h7)⟩

universe u

variable {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Example 6.7** (Strzalecki, p. 90) for a prior with finite support: `z s` is the pair of
weights in the state `s : S`. The prior is symmetric, `P(z(l) > z(r)) = P(z(l) < z(r))`, and these
probabilities are positive. With mutual information as the cost, for every optimal choice
probabilities the average probability of each object is one half, and in every state of positive
probability the probability of the left object is the step function of the book. -/
theorem example_6_7 {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (p : beliefSet S) (z : S → Fin 2 → ℝ)
    (hsym : ∑ s with z s 1 < z s 0, (p : S → ℝ) s = ∑ s with z s 0 < z s 1, (p : S → ℝ) s)
    (hpos : 0 < ∑ s with z s 1 < z s 0, (p : S → ℝ) s) {r : S → Fin 2 → ℝ}
    (h : ActiveMenuRep (miCost κ) p (fun x s => weightPayoff w x (z s)) Finset.univ
      Finset.univ_nonempty r) :
    (∀ x, messageProb (p : S → ℝ) r x = 1 / 2) ∧
      ∀ s, 0 < (p : S → ℝ) s → r s 0 = stepFunction κ w (z s) ∧
        r s 1 = 1 - stepFunction κ w (z s) := by
  obtain ⟨h1, h2, -⟩ := lemma_6_6 hκ h
  set t := ∑ s with z s 1 < z s 0, (p : S → ℝ) s with ht
  have hsum : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
      ∑ y, g y = g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ := by
    intro g
    refine (Finset.sum_coe_sort Finset.univ fun y => g ⟨y, Finset.mem_univ y⟩).trans ?_
    rw [Fin.sum_univ_two]
  have hE : 1 < Real.exp (w / κ) := Real.one_lt_exp_iff.2 (div_pos hw hκ)
  -- the objective of (6.5)
  have key : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ, g ∈ beliefSet _ →
      logObjective κ (p : S → ℝ)
          (fun (x : ↥(Finset.univ : Finset (Fin 2))) s => weightPayoff w x (z s)) g =
        t * (Real.log (g ⟨0, Finset.mem_univ _⟩ * Real.exp (w / κ) +
          (1 - g ⟨0, Finset.mem_univ _⟩)) + Real.log (g ⟨0, Finset.mem_univ _⟩ +
            (1 - g ⟨0, Finset.mem_univ _⟩) * Real.exp (w / κ))) := by
    intro g hg
    have hg1 := hg.2
    rw [hsum] at hg1
    have hg2 : g ⟨1, Finset.mem_univ _⟩ = 1 - g ⟨0, Finset.mem_univ _⟩ := by linarith
    rw [mul_add]
    nth_rw 2 [hsym]
    rw [ht, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsum, hg2]
    rcases lt_trichotomy (z s 0) (z s 1) with h3 | h3 | h3
    · simp [weightPayoff, h3, h3.not_gt, mul_comm]
    · simp [weightPayoff, h3]
    · simp [weightPayoff, h3, h3.not_gt, mul_comm]
  have hb := h1.1
  have hb1 := hb.2
  rw [hsum] at hb1
  have hb0 : 0 ≤ messageProb (p : S → ℝ) r 0 := hb.1 ⟨0, Finset.mem_univ _⟩
  have hb2 : 0 ≤ messageProb (p : S → ℝ) r 1 := hb.1 ⟨1, Finset.mem_univ _⟩
  have hhalf : (fun _ : ↥(Finset.univ : Finset (Fin 2)) => (1 / 2 : ℝ)) ∈ beliefSet _ :=
    ⟨fun _ => by norm_num, by rw [hsum]; norm_num⟩
  have h3 := h1.2 _ hhalf
  rw [key _ hhalf, key _ hb] at h3
  have e : Real.log (1 / 2 * Real.exp (w / κ) + (1 - 1 / 2)) +
      Real.log (1 / 2 + (1 - 1 / 2) * Real.exp (w / κ)) =
        2 * Real.log ((Real.exp (w / κ) + 1) / 2) := by
    rw [two_mul]
    congr 2 <;> ring
  rw [e] at h3
  obtain ⟨h4, h5⟩ := log_add_log_le hE hb0 (by linarith)
  have a0 : messageProb (p : S → ℝ) r 0 = 1 / 2 :=
    h5 (le_antisymm h4 (le_of_mul_le_mul_left h3 hpos))
  have a1 : messageProb (p : S → ℝ) r 1 = 1 / 2 := by linarith
  have hE0 := Real.exp_pos (w / κ)
  refine ⟨fun x => by fin_cases x; exacts [a0, a1], fun s hs => ?_⟩
  rw [h2 s hs 0 (Finset.mem_univ _), h2 s hs 1 (Finset.mem_univ _), Fin.sum_univ_two, a0, a1]
  rcases lt_trichotomy (z s 0) (z s 1) with h6 | h6 | h6
  · simp only [weightPayoff, stepFunction, h6, h6.not_gt, sub_zero, sub_self, ite_true, ite_false,
      zero_div, Real.exp_zero]
    constructor <;> field_simp <;> ring
  · simp only [weightPayoff, stepFunction, h6, lt_self_iff_false, sub_zero, sub_self, ite_false,
      zero_div, Real.exp_zero]
    norm_num
  · simp only [weightPayoff, stepFunction, h6, h6.not_gt, sub_zero, sub_self, ite_true, ite_false,
      zero_div, Real.exp_zero]
    constructor <;> field_simp
    ring

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If the two weights are equal with probability one, then the prior is symmetric, but every
probability solves (6.5), not only one half (Strzalecki, p. 90, "the solution must be
symmetric"). -/
theorem example_6_7_equal_weights {κ w : ℝ} (p : S → ℝ) (z : S → Fin 2 → ℝ)
    (h : ∀ s, z s 0 = z s 1) {g : Fin 2 → ℝ} (hg : g ∈ beliefSet (Fin 2)) :
    IsSolution κ p (fun x s => weightPayoff w x (z s)) g := by
  have key : ∀ g ∈ beliefSet (Fin 2),
      logObjective κ p (fun x s => weightPayoff w x (z s)) g = 0 := by
    intro g hg
    have h1 := hg.2
    rw [Fin.sum_univ_two] at h1
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [weightPayoff, h s, h1]
  exact ⟨hg, fun g' hg' => by rw [key g hg, key g' hg']⟩

end Strzalecki.RationalInattention
