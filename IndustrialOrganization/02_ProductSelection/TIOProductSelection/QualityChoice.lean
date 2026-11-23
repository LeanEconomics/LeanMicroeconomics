/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The choice of quality: Spence's distortion

Tirole, §2.2.1, pp. 100-102.

A monopolist chooses an output `q` and a quality `s`; `P(q, s)` is the inverse demand and
`C(q, s)` the cost. The planner maximises `W(q, s) = ∫₀^q P(x, s) dx − C(q, s)`, the monopolist
`Πᵐ(q, s) = qP(q, s) − C(q, s)`.

* `eq_2_1`, `eq_2_2`: the planner's first-order conditions `P = C_q` and `∫₀^q P_s = C_s`
  (the second by differentiation under the integral sign, `hasDerivAt_grossSurplus_quality`).
* `eq_2_3`, `eq_2_4`: the monopolist's `P + qP_q = C_q` and `qP_s = C_s`.
* `claim_2_2_1_a`, `claim_2_2_1_b`: Spence's proposition: for a given output the monopolist
  undersupplies quality (every planner's optimum at that output is strictly higher) when the
  average marginal valuation of quality `(∫₀^q P_s)/q` exceeds the marginal consumer's `P_s(q, s)`,
  and oversupplies it when it is lower. The book's "undersupplies quality relative to the
  optimum" is made precise for a planner's welfare concave in quality (docs/corrections.md).
* `claim_2_2_1_c`: services that are perfect substitutes for price reductions,
  `P = D⁻¹(q) + s`, `C = sq`: (2.4) holds identically and there is no bias.
-/

namespace TIO.ProductSelection

open MeasureTheory

/-- Social welfare `W(q, s) = ∫₀^q P(x, s) dx − C(q, s)` (Tirole, §2.2.1, p. 100). -/
noncomputable def planWelfare (P C : ℝ → ℝ → ℝ) (q s : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..q, P x s) - C q s

/-- The monopolist's profit `Πᵐ(q, s) = qP(q, s) − C(q, s)` (Tirole, §2.2.1, p. 101). -/
def monoProfit (P C : ℝ → ℝ → ℝ) (q s : ℝ) : ℝ := q * P q s - C q s

/-- **Equation (2.1)** (Tirole, p. 100): at an optimum of the planner in output, `P(q, s) = C_q`. -/
theorem eq_2_1 {P C : ℝ → ℝ → ℝ} {q s Cq : ℝ} (hP : Continuous (fun x => P x s))
    (hC : HasDerivAt (fun q' => C q' s) Cq q)
    (hmax : IsLocalMax (fun q' => planWelfare P C q' s) q) : P q s = Cq := by
  have hd : HasDerivAt (fun q' => planWelfare P C q' s) (P q s - Cq) q :=
    (hP.integral_hasStrictDerivAt 0 q).hasDerivAt.sub hC
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Differentiation of the gross surplus `∫₀^q P(x, s) dx` in quality under the integral sign,
when `P` and `P_s` are continuous in `x` and `P_s` is bounded on `[0, q]` near `s`. -/
theorem hasDerivAt_grossSurplus_quality {P Ps : ℝ → ℝ → ℝ} {q s B : ℝ}
    (hP : ∀ s', Continuous (fun x => P x s')) (hPs : ∀ s', Continuous (fun x => Ps x s'))
    (hd : ∀ x s', HasDerivAt (fun s'' => P x s'') (Ps x s') s')
    (hB : ∀ x ∈ Set.uIcc 0 q, ∀ s' ∈ Metric.ball s 1, |Ps x s'| ≤ B) :
    HasDerivAt (fun s' => ∫ x in (0 : ℝ)..q, P x s') (∫ x in (0 : ℝ)..q, Ps x s) s := by
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := q) (F := fun s' x => P x s') (F' := fun s' x => Ps x s')
    (x₀ := s) (bound := fun _ => B) (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun s' => (hP s').aestronglyMeasurable)
    ((hP s).intervalIntegrable 0 q) (hPs s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s' hs' => by
      simpa using hB x (Set.uIoc_subset_uIcc hx) s' hs')
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s' _ => hd x s')
  exact this.2

/-- **Equation (2.2)** (Tirole, p. 100): at an optimum of the planner in quality,
`∫₀^q P_s(x, s) dx = C_s(q, s)`. -/
theorem eq_2_2 {P Ps C : ℝ → ℝ → ℝ} {q s B Cs : ℝ}
    (hP : ∀ s', Continuous (fun x => P x s')) (hPs : ∀ s', Continuous (fun x => Ps x s'))
    (hd : ∀ x s', HasDerivAt (fun s'' => P x s'') (Ps x s') s')
    (hB : ∀ x ∈ Set.uIcc 0 q, ∀ s' ∈ Metric.ball s 1, |Ps x s'| ≤ B)
    (hC : HasDerivAt (fun s' => C q s') Cs s)
    (hmax : IsLocalMax (fun s' => planWelfare P C q s') s) :
    (∫ x in (0 : ℝ)..q, Ps x s) = Cs := by
  have hd' : HasDerivAt (fun s' => planWelfare P C q s') ((∫ x in (0 : ℝ)..q, Ps x s) - Cs) s :=
    (hasDerivAt_grossSurplus_quality hP hPs hd hB).sub hC
  have := hmax.hasDerivAt_eq_zero hd'
  linarith

/-- **Equation (2.3)** (Tirole, p. 101): marginal revenue equals marginal cost,
`P(q, s) + qP_q(q, s) = C_q(q, s)`. -/
theorem eq_2_3 {P C : ℝ → ℝ → ℝ} {q s Pq Cq : ℝ} (hPq : HasDerivAt (fun q' => P q' s) Pq q)
    (hC : HasDerivAt (fun q' => C q' s) Cq q)
    (hmax : IsLocalMax (fun q' => monoProfit P C q' s) q) : P q s + q * Pq = Cq := by
  have hd : HasDerivAt (fun q' => monoProfit P C q' s) (1 * P q s + q * Pq - Cq) q :=
    ((hasDerivAt_id q).mul hPq).sub hC
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **Equation (2.4)** (Tirole, p. 101): the monopolist's quality at a given output,
`qP_s(q, s) = C_s(q, s)`. -/
theorem eq_2_4 {P C : ℝ → ℝ → ℝ} {q s Ps Cs : ℝ} (hPs : HasDerivAt (fun s' => P q s') Ps s)
    (hC : HasDerivAt (fun s' => C q s') Cs s)
    (hmax : IsLocalMax (fun s' => monoProfit P C q s') s) : q * Ps = Cs := by
  have hd : HasDerivAt (fun s' => monoProfit P C q s') (q * Ps - Cs) s :=
    (hPs.const_mul q).sub hC
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- A concave function with a positive derivative at an interior point `a` is maximised (over a
convex set) only to the right of `a`. -/
theorem concave_max_gt_of_deriv_pos {f : ℝ → ℝ} {S : Set ℝ} {a f' sstar : ℝ}
    (hf : ConcaveOn ℝ S f) (ha : S ∈ nhds a) (hd : HasDerivAt f f' a) (hpos : 0 < f')
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, f s ≤ f sstar) : a < sstar := by
  rcases lt_trichotomy sstar a with h | h | h
  · have hsl := hf.le_slope_of_hasDerivAt hs (mem_of_mem_nhds ha) h hd
    rw [slope_def_field] at hsl
    have hfa := hmax a (mem_of_mem_nhds ha)
    have : 0 < (f a - f sstar) / (a - sstar) := lt_of_lt_of_le hpos hsl
    have : 0 < f a - f sstar := by
      rwa [div_pos_iff_of_pos_right (sub_pos.2 h)] at this
    linarith
  · subst h
    have hloc : IsLocalMax f sstar := Filter.mem_of_superset ha fun y hy => hmax y hy
    linarith [hloc.hasDerivAt_eq_zero hd]
  · exact h

/-- A concave function with a negative derivative at an interior point `a` is maximised only to
the left of `a`. -/
theorem concave_max_lt_of_deriv_neg {f : ℝ → ℝ} {S : Set ℝ} {a f' sstar : ℝ}
    (hf : ConcaveOn ℝ S f) (ha : S ∈ nhds a) (hd : HasDerivAt f f' a) (hneg : f' < 0)
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, f s ≤ f sstar) : sstar < a := by
  rcases lt_trichotomy sstar a with h | h | h
  · exact h
  · subst h
    have hloc : IsLocalMax f sstar := Filter.mem_of_superset ha fun y hy => hmax y hy
    linarith [hloc.hasDerivAt_eq_zero hd]
  · have hsl := hf.slope_le_of_hasDerivAt (mem_of_mem_nhds ha) hs h hd
    rw [slope_def_field] at hsl
    have hfa := hmax a (mem_of_mem_nhds ha)
    have : (f sstar - f a) / (sstar - a) < 0 := lt_of_le_of_lt hsl hneg
    have : f sstar - f a < 0 := by
      rwa [div_neg_iff, or_iff_right (fun h' => absurd h'.2 (not_lt.2 (sub_pos.2 h).le)),
        and_iff_left (sub_pos.2 h)] at this
    linarith

/-- **Claim** (Tirole, §2.2.1, p. 101): Spence's proposition, undersupply. At a given output
`q > 0`, let `sᵐ` be the monopolist's quality, satisfying (2.4) `qP_s(q, sᵐ) = C_s(q, sᵐ)`. If
the average marginal valuation of quality exceeds the marginal one,
`(∫₀^q P_s(x, sᵐ) dx)/q > P_s(q, sᵐ)`, and the planner's welfare is concave in quality, then
every quality the planner would choose at that output is strictly higher than `sᵐ`. -/
theorem claim_2_2_1_a {P C : ℝ → ℝ → ℝ} {S : Set ℝ} {q sm G Psq Cs sstar : ℝ} (hq : 0 < q)
    (hconc : ConcaveOn ℝ S (fun s => planWelfare P C q s)) (hS : S ∈ nhds sm)
    (hW : HasDerivAt (fun s => planWelfare P C q s) (G - Cs) sm)
    (h24 : q * Psq = Cs) (hbias : Psq < G / q)
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, planWelfare P C q s ≤ planWelfare P C q sstar) :
    sm < sstar := by
  apply concave_max_gt_of_deriv_pos hconc hS hW _ hs hmax
  rw [lt_div_iff₀ hq] at hbias
  linarith

/-- **Claim** (Tirole, §2.2.1, p. 101): "and conversely". If the average marginal valuation of
quality is lower than the marginal consumer's, the monopolist oversupplies quality at the given
output: every planner's quality at that output is strictly lower. -/
theorem claim_2_2_1_b {P C : ℝ → ℝ → ℝ} {S : Set ℝ} {q sm G Psq Cs sstar : ℝ} (hq : 0 < q)
    (hconc : ConcaveOn ℝ S (fun s => planWelfare P C q s)) (hS : S ∈ nhds sm)
    (hW : HasDerivAt (fun s => planWelfare P C q s) (G - Cs) sm)
    (h24 : q * Psq = Cs) (hbias : G / q < Psq)
    (hs : sstar ∈ S) (hmax : ∀ s ∈ S, planWelfare P C q s ≤ planWelfare P C q sstar) :
    sstar < sm := by
  apply concave_max_lt_of_deriv_neg hconc hS hW _ hs hmax
  rw [div_lt_iff₀ hq] at hbias
  linarith

/-- **Claim** (Tirole, §2.2.1, p. 101). Services that are perfect substitutes for price
reductions: with `P(q, s) = D⁻¹(q) + s` and `C(q, s) = sq`, equation (2.4) holds at every
`(q, s)` (`P_s = 1`, `C_s = q`), and the average and marginal valuations of quality coincide. -/
theorem claim_2_2_1_c (Dinv : ℝ → ℝ) (q s : ℝ) (hq : 0 < q) :
    HasDerivAt (fun s' => Dinv q + s') 1 s ∧ HasDerivAt (fun s' => s' * q) q s ∧ q * 1 = q ∧
      (∫ _ in (0 : ℝ)..q, (1 : ℝ)) / q = 1 := by
  refine ⟨?_, ?_, mul_one q, ?_⟩
  · simpa using (hasDerivAt_id s).const_add (Dinv q)
  · simpa using (hasDerivAt_id s).mul_const q
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, div_self hq.ne']

end TIO.ProductSelection
