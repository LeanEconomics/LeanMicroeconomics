/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaUtilitySemiorders.JndUniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Psychophysics: Weber's law, intransitive indifference and marginal utility

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1, pp. 93-96
and 101-102. Weber's law with the example of the two rods; the relation of discernible difference
that it defines on positive stimuli, a semi-order L-represented by a logarithm; Luce's example of
the cups of coffee; relations of proximity that are not transitive; counting just noticeable
differences under decreasing marginal utility; Bernoulli's logarithm.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop}

/-- **Weber's law** (Gilboa, p. 94): the just noticeable difference `Δ S` is the proportion `k` of
the initial stimulus `S`, for every positive stimulus. -/
def WeberLaw (Δ : ℝ → ℝ) (k : ℝ) : Prop := ∀ S > 0, Δ S / S = k

/-- The example of the rods (Gilboa, p. 94): if 1.1 feet is the minimal length discerned from one
foot, the constant is 0.1 and the minimal length discerned from two feet is 2.2 feet. -/
theorem claim_7_4_rods {Δ : ℝ → ℝ} {k : ℝ} (h : WeberLaw Δ k) (h1 : 1 + Δ 1 = 11 / 10) :
    k = 1 / 10 ∧ 2 + Δ 2 = 22 / 10 := by
  have h2 := h 1 one_pos
  have h3 := h 2 two_pos
  rw [div_one] at h2
  have hk : k = 1 / 10 := by linarith
  rw [div_eq_iff two_ne_zero] at h3
  exact ⟨hk, by rw [h3, hk]; norm_num⟩

/-- **Weber's law gives a semi-order with a constant step on a logarithmic scale** (Gilboa,
pp. 94-96). On positive stimuli, let `x P y` mean that `x` exceeds `y` by more than the just
noticeable difference at `y`. Then `P` is a semi-order, L-represented by
`u x = log x / log (1 + k)`, and one just noticeable difference raises `u` by exactly one. -/
theorem claim_7_4_weber_semiorder {Δ : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (h : WeberLaw Δ k) :
    IsSemiorder (fun x y : Set.Ioi (0 : ℝ) => Δ y < x.val - y.val) ∧
      LRepresents (fun x : Set.Ioi (0 : ℝ) => Real.log x / Real.log (1 + k))
        (fun x y : Set.Ioi (0 : ℝ) => Δ y < x.val - y.val) ∧
      ∀ S > 0, Real.log (S + Δ S) / Real.log (1 + k) - Real.log S / Real.log (1 + k) = 1 := by
  have hlog : 0 < Real.log (1 + k) := Real.log_pos (by linarith)
  have hΔ : ∀ S > 0, S + Δ S = (1 + k) * S := fun S hS => by
    rw [(div_eq_iff (ne_of_gt hS)).mp (h S hS)]
    ring
  have hu : LRepresents (fun x : Set.Ioi (0 : ℝ) => Real.log x / Real.log (1 + k))
      (fun x y : Set.Ioi (0 : ℝ) => Δ y < x.val - y.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    dsimp only
    rw [← sub_div, one_lt_div hlog, lt_sub_iff_add_lt', lt_sub_iff_add_lt', hΔ y hy,
      ← Real.log_mul hy.ne' (by positivity), mul_comm y, Real.log_lt_log_iff (by positivity) hx]
  refine ⟨semiorder_of_jnd zero_le_one hu, hu, fun S hS => ?_⟩
  rw [hΔ S hS, Real.log_mul (by positivity) (ne_of_gt hS)]
  field_simp
  ring

/-- **Luce's cups of coffee under transitivity** (Gilboa, pp. 95-96): with a complete and
transitive preference, indifference between any two consecutive cups makes all cups
equivalent. -/
theorem claim_7_4_coffee {r : X → X → Prop} (hr : Rational r) (c : ℕ → X)
    (hc : ∀ i, Indifferent r (c i) (c (i + 1))) (i j : ℕ) : Indifferent r (c i) (c j) := by
  have h0 : ∀ i, Indifferent r (c 0) (c i) := fun i => by
    induction i with
    | zero => exact proposition_1_9d hr.1 _
    | succ n ih => exact proposition_1_9f hr.2 ih (hc n)
  exact proposition_1_9f hr.2 (proposition_1_9e (h0 i)) (h0 j)

/-- A semi-order allows the pattern that is observed: every two consecutive cups are equivalent,
and cups far enough apart are strictly ranked (Gilboa, p. 96). -/
theorem claim_7_4_coffee_semiorder :
    ∃ P : ℕ → ℕ → Prop, IsSemiorder P ∧ (∀ i, Indiff P i (i + 1)) ∧
      ∀ i j, i + 2 < j → P j i := by
  have hu : LRepresents (fun i : ℕ => (i : ℝ) / 2) (fun i j : ℕ => 1 < (i : ℝ) / 2 - j / 2) :=
    fun _ _ => Iff.rfl
  refine ⟨_, semiorder_of_jnd zero_le_one hu, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · have : (i : ℝ) + 2 < j := by exact_mod_cast hij
    linarith

/-- **Cutting the grain in half** (Gilboa, p. 95): if the utility of the amount of sugar is
continuous at zero, then after finitely many halvings the cup with the remaining grain is not
distinguished from the cup without sugar. -/
theorem claim_7_4_halving {P : ℝ → ℝ → Prop} {u : ℝ → ℝ} (hu : LRepresents u P)
    (hc : ContinuousAt u 0) : ∃ n : ℕ, Indiff P ((1 / 2) ^ n) 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := ((hc.tendsto.comp ht).eventually (Metric.ball_mem_nhds _ one_pos)).exists
  rw [Real.dist_eq, abs_lt] at hn
  refine ⟨n, fun h => ?_, fun h => ?_⟩
  · have := (hu _ _).mp h
    dsimp only [Function.comp_apply] at hn
    linarith [hn.2]
  · have := (hu _ _).mp h
    dsimp only [Function.comp_apply] at hn
    linarith [hn.1]

/-- **Proximity is not transitive** (Gilboa, p. 96): neither being within `ε` of each other on the
line, nor sitting next to each other in a row. -/
theorem claim_7_4_proximity :
    (∀ ε > 0, ¬ TransitivePref fun x y : ℝ => |x - y| < ε) ∧
      ¬ TransitivePref fun i j : ℤ => |i - j| = 1 := by
  refine ⟨fun ε hε h => ?_, fun h => ?_⟩
  · have h1 : |(0 : ℝ) - ε / 2| < ε := by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
    have h2 : |ε / 2 - ε| < ε := by
      rw [show ε / 2 - ε = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith
    have h3 : |(0 : ℝ) - ε| < ε := h 0 (ε / 2) ε h1 h2
    rw [zero_sub, abs_neg, abs_of_pos hε] at h3
    exact lt_irrefl _ h3
  · have := h 0 1 0 (by norm_num) (by norm_num)
    norm_num at this

/-- **Counting just noticeable differences of money** (Gilboa, p. 101). Let the utility of a daily
amount of money be continuous and strictly concave on the nonnegative amounts, and let `P` be its
semi-order. The second hundred dollars add less utility than the first, and whenever `n + 1`
successive strict preferences lead from 200 down to 100, as many lead from 100 down to 0. -/
theorem claim_7_4_fewer_jnds {u : ℝ → ℝ} (hc : ContinuousOn u (Set.Ici 0))
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) u) :
    u 200 - u 100 < u 100 - u 0 ∧
      ∀ n : ℕ, PrefSteps (fun x y : Set.Ici (0 : ℝ) => 1 < u x - u y) (n + 1)
          ⟨200, by norm_num⟩ ⟨100, by norm_num⟩ →
        PrefSteps (fun x y : Set.Ici (0 : ℝ) => 1 < u x - u y) (n + 1)
          ⟨100, by norm_num⟩ ⟨0, by norm_num⟩ := by
  have hmid := hconc.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 200 by norm_num)) (by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  norm_num at hmid
  have hlt : u 200 - u 100 < u 100 - u 0 := by linarith
  have hu : LRepresents (fun x : Set.Ici (0 : ℝ) => u x) (fun x y => 1 < u x - u y) :=
    fun _ _ => Iff.rfl
  refine ⟨hlt, fun n h => ?_⟩
  have h1 := prefSteps_lt hu n _ _ h
  refine (claim_7_4_count_steps hu n _ _ fun t h2 h3 => ?_).mpr (h1.trans hlt)
  obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 100 by norm_num)
    (hc.mono Set.Icc_subset_Ici_self) ⟨h2, h3⟩
  exact ⟨⟨z, hz.1⟩, hzt⟩

/-- **Bernoulli's logarithm** (Gilboa, p. 102, note 57): marginal utility inversely proportional to
the amount of money gives a logarithmic utility. -/
theorem claim_7_4_bernoulli {u : ℝ → ℝ} {c : ℝ} (h : ∀ x > 0, HasDerivAt u (c / x) x) :
    ∃ b, ∀ x > 0, u x = c * Real.log x + b := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x => u x - c * Real.log x) 0
      (Set.Ioi 0) x := fun x hx => by
    have h1 := (h x hx).sub ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul c)
    have he : c / x - c * x⁻¹ = 0 := by rw [div_eq_mul_inv, sub_self]
    rw [he] at h1
    exact h1.hasDerivWithinAt
  refine ⟨u 1, fun x hx => ?_⟩
  have h2 := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun x => u x - c * Real.log x) (fun y hy => (hd y hy).differentiableWithinAt)
    (fun y hy => by
      have := (hd y hy).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 0 y hy)
      rw [this]
      ext
      simp) hx (Set.mem_Ioi.mpr one_pos)
  rw [Real.log_one, mul_zero, sub_zero] at h2
  linarith

/-- Conversely the logarithmic utility has marginal utility inversely proportional to the amount,
and it is strictly concave when the factor is positive. -/
theorem claim_7_4_bernoulli_converse {c : ℝ} (hc : 0 < c) (b : ℝ) :
    (∀ x > 0, HasDerivAt (fun x => c * Real.log x + b) (c / x) x) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) fun x => c * Real.log x + b := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have h := ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul c).add_const b
    rwa [← div_eq_mul_inv] at h
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have h := strictConcaveOn_log_Ioi.2 hx hy hxy hs ht hst
    simp only [smul_eq_mul] at h ⊢
    have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_lt_mul_of_pos_left h hc]

end Gilboa.UtilitySemiorders
