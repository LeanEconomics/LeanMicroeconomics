/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiStochasticRisk.Lotteries

/-!
# Deliberate randomization between two lotteries

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (p. 59). The preference over lotteries is
represented by a quasi-concave function `V`, and the menu is `{p, q}` with `V(p) > V(q)`; the agent
can choose any mixture `r_α = α p + (1-α) q`.

The book says that `r_α` is weakly preferred to both lotteries as long as `α` is large enough. For a
linear `V`, which is quasi-concave, this holds only for `α = 1`
(`claim_4_7_simple_large_weight_printed_false`). What is true is that the set of such `α` is an
interval with upper end `1` (`claim_4_7_simple_large_weight`). An optimal weight `α*` exists if `V`
is continuous on the segment, and it is unique if `V` is strictly quasi-concave
(`claim_4_7_simple_optimal_weight`), so that the choice probability `ρ(p, q) = α*` is well defined.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*}

/-- `V` is **quasi-concave**: a mixture is at least as good as the worse lottery. -/
def QuasiConcavePref (V : Lottery Z → ℝ) : Prop :=
  ∀ (a : unitInterval) (p q : Lottery Z), min (V p) (V q) ≤ V (mix a p q)

/-- `V` is **strictly quasi-concave**: a proper mixture of two different lotteries is better than
the worse one. -/
def StrictQuasiConcavePref (V : Lottery Z → ℝ) : Prop :=
  ∀ (a : unitInterval) (p q : Lottery Z), 0 < (a : ℝ) → (a : ℝ) < 1 → p ≠ q →
    min (V p) (V q) < V (mix a p q)

/-- Expected utility is quasi-concave. -/
theorem quasiConcavePref_EU (u : Z → ℝ) : QuasiConcavePref (EU u) := by
  intro a p q
  rw [EU_mix]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (EU u p) (EU u q)) a.2.1
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (EU u p) (EU u q)) (sub_nonneg.2 a.2.2)
  nlinarith

/-- A mixture with a larger weight on `p` is a mixture of `p` and of the first mixture. -/
theorem exists_mix_mix {a b : unitInterval} (hab : (a : ℝ) ≤ b) (p q : Lottery Z) :
    ∃ c : unitInterval, mix b p q = mix c p (mix a p q) := by
  by_cases ha : (a : ℝ) = 1
  · refine ⟨1, lottery_ext fun z => ?_⟩
    have hb : (b : ℝ) = 1 := le_antisymm b.2.2 (ha ▸ hab)
    simp [mix_weights, hb]
  · have h1 : 0 < 1 - (a : ℝ) := sub_pos.2 (lt_of_le_of_ne a.2.2 ha)
    refine ⟨⟨(b - a) / (1 - a), div_nonneg (sub_nonneg.2 hab) h1.le, ?_⟩,
      lottery_ext fun z => ?_⟩
    · rw [div_le_one h1]
      linarith [b.2.2]
    · simp only [mix_weights]
      field_simp
      ring

/-- **Large weights on the better lottery** (Strzalecki, p. 59, corrected): let `V` be quasi-concave
with `V(p) > V(q)`. If the mixture with weight `a` is at least as good as `p`, then so are all
mixtures with a larger weight on `p`, and all of them are better than `q`. -/
theorem claim_4_7_simple_large_weight {V : Lottery Z → ℝ} (hV : QuasiConcavePref V)
    {p q : Lottery Z} (hpq : V q < V p) {a : unitInterval} (ha : V p ≤ V (mix a p q))
    (b : unitInterval)
    (hab : (a : ℝ) ≤ b) : V p ≤ V (mix b p q) ∧ V q < V (mix b p q) := by
  obtain ⟨c, hc⟩ := exists_mix_mix hab p q
  have h1 : V p ≤ V (mix b p q) := by
    rw [hc]
    exact (le_min le_rfl ha).trans (hV c p _)
  exact ⟨h1, hpq.trans_le h1⟩

/-- **The printed statement on p. 59 of Strzalecki fails for expected utility**, which is
quasi-concave: every mixture with a weight below one is strictly worse than `p`, however large the
weight is. -/
theorem claim_4_7_simple_large_weight_printed_false :
    ∃ (V : Lottery Bool → ℝ) (p q : Lottery Bool), QuasiConcavePref V ∧ V q < V p ∧
      ∀ a : unitInterval, (a : ℝ) < 1 → V (mix a p q) < V p := by
  refine ⟨EU fun b => if b then 1 else 0, pointMass true, pointMass false,
    quasiConcavePref_EU _, ?_, fun a ha => ?_⟩
  · simp [EU_pointMass]
  · rw [EU_mix, EU_pointMass, EU_pointMass]
    simpa using ha

/-- **The optimal weight `α*`** (Strzalecki, p. 59) exists if `V` is continuous along the segment
from `q` to `p`; it is unique if `V` is strictly quasi-concave and `p ≠ q`. -/
theorem claim_4_7_simple_optimal_weight {V : Lottery Z → ℝ} {p q : Lottery Z}
    (hc : Continuous fun a : unitInterval => V (mix a p q)) :
    (∃ a : unitInterval, ∀ b, V (mix b p q) ≤ V (mix a p q)) ∧
      (StrictQuasiConcavePref V → p ≠ q →
        ∃! a : unitInterval, ∀ b, V (mix b p q) ≤ V (mix a p q)) := by
  have h1 : ∃ a : unitInterval, ∀ b, V (mix b p q) ≤ V (mix a p q) := by
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    exact ⟨a, fun b => ha (Set.mem_univ b)⟩
  refine ⟨h1, fun hV hpq => ?_⟩
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hne
  have h2 : mix b p q ≠ mix a p q := fun e => hne (mix_weight_injective hpq e)
  let c : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hc2 : (c : ℝ) = 1 / 2 := rfl
  have h3 := hV c _ _ (by rw [hc2]; norm_num) (by rw [hc2]; norm_num) h2
  have h4 : V (mix b p q) = V (mix a p q) := le_antisymm (ha b) (hb a)
  rw [h4, min_self] at h3
  let d : unitInterval := ⟨(b + a) / 2, by linarith [b.2.1, a.2.1], by linarith [b.2.2, a.2.2]⟩
  have h5 : mix c (mix b p q) (mix a p q) = mix d p q := by
    refine lottery_ext fun z => ?_
    simp only [mix_weights, hc2, d]
    ring
  rw [h5] at h3
  exact absurd (ha d) (not_le.2 h3)

/-- **Deliberate randomization happens** (Strzalecki, p. 59 and Figure 4.3): there is a strictly
quasi-concave `V` with `V(p) > V(q)`, continuous on the segment, for which the unique optimal weight
is `2/3`. -/
theorem claim_4_7_simple_instance :
    ∃ (V : Lottery Bool → ℝ) (p q : Lottery Bool), StrictQuasiConcavePref V ∧ V q < V p ∧
      Continuous (fun a : unitInterval => V (mix a p q)) ∧
      ∃ a : unitInterval, (a : ℝ) = 2 / 3 ∧ (∀ b, V (mix b p q) ≤ V (mix a p q)) ∧
        ∀ b, (∀ c, V (mix c p q) ≤ V (mix b p q)) → b = a := by
  classical
  let V : Lottery Bool → ℝ := fun r => -(r.weights true - 2 / 3) ^ 2
  have hw : ∀ a : unitInterval,
      (mix a (pointMass true) (pointMass false)).weights true = (a : ℝ) := by
    intro a
    simp [mix_weights, pointMass_weights]
  have hVa : ∀ a : unitInterval,
      V (mix a (pointMass true) (pointMass false)) = -((a : ℝ) - 2 / 3) ^ 2 := fun a => by
    simp only [V, hw]
  have hne : (pointMass true : Lottery Bool) ≠ pointMass false :=
    pointMass_injective.ne (by decide)
  have hV : StrictQuasiConcavePref V := by
    intro a p q h0 h1 hpq
    have h2 : p.weights true ≠ q.weights true := by
      intro h
      refine hpq (lottery_ext fun z => ?_)
      have h3 : ∀ r : Lottery Bool, r.weights false = 1 - r.weights true := fun r => by
        have := weights_sum_eq_one (Finset.subset_univ r.weights.support)
        rw [Fintype.sum_bool] at this
        linarith
      cases z
      · rw [h3, h3, h]
      · exact h
    have h3 : 0 < (a : ℝ) * (1 - a) * (p.weights true - q.weights true) ^ 2 :=
      mul_pos (mul_pos h0 (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.2 h2))
    have h4 := mul_le_mul_of_nonneg_left (min_le_left (V p) (V q)) h0.le
    have h5 := mul_le_mul_of_nonneg_left (min_le_right (V p) (V q)) (by linarith : 0 ≤ 1 - (a : ℝ))
    have h6 : V (mix a p q) = a * V p + (1 - a) * V q +
        (a : ℝ) * (1 - a) * (p.weights true - q.weights true) ^ 2 := by
      simp only [V, mix_weights]
      ring
    nlinarith
  have hc : Continuous fun a : unitInterval => V (mix a (pointMass true) (pointMass false)) := by
    simp only [hVa]
    fun_prop
  let a : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have ha2 : (a : ℝ) = 2 / 3 := rfl
  have ha : ∀ b, V (mix b (pointMass true) (pointMass false)) ≤
      V (mix a (pointMass true) (pointMass false)) := fun b => by
    rw [hVa, hVa, ha2]
    nlinarith [sq_nonneg ((b : ℝ) - 2 / 3)]
  refine ⟨V, pointMass true, pointMass false, hV, ?_, hc, a, ha2, ha, fun b hb => ?_⟩
  · simp only [V, pointMass_weights]
    norm_num
  · exact ((claim_4_7_simple_optimal_weight hc).2 hV hne).unique hb ha

end Strzalecki.StochasticRisk
