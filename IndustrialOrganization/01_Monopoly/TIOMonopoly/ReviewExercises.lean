/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Review Exercises tagged [1]

Tirole, Review Exercises, pp. 461-462: Exercises 3, 4, 5 (tag `[1]`) and 6 (tags `[1, 2, 3]`).

* Review Exercise 3 (linear demand `q = a − bp`, marginal cost `c`):
  `review_exercise_3_i` (the elasticity increases with `b`), `review_exercise_3_ii` (the
  welfare loss `(a − bc)²/(8b)`, a constant fraction `1/4` of the welfare `(a − bc)²/(2b)`
  under marginal-cost pricing, whatever `b`).
* Review Exercise 4 (demand `D(p, d)`): `review_exercise_4_i` (`∂²D/∂p∂d ≥ 0` and
  `∂D/∂d > 0` imply that any monopoly price for `d'` is at most any monopoly price for
  `d > d'`), `review_exercise_4_ii` (for `D = d(1 − p)` the condition fails and the monopoly
  price does not depend on `d`).
* Review Exercise 5 (learning by doing with linear demand): `review_exercise_5` (the optimal
  outputs, Lerner indices, and output growth `q₂ − q₁ = (1 − c)λ(1 − δ)/(4 − δλ²)`;
  correction 6: output rises iff the future is discounted, `δ < 1`).
* Review Exercise 6 is a discussion question (listed only).
-/

namespace TIO.Monopoly

open Set

/-! ### Review Exercise 3 -/

/-- **Review Exercise 3 (i)** (Tirole, p. 461). For linear demand `q = a − bp`, the elasticity
`ε = bp/(a − bp)` (a positive number) is, at any price `p > 0`, a strictly increasing function
of `b` on the range `0 < b < a/p` where demand is positive. -/
theorem review_exercise_3_i {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    StrictMonoOn (fun b => b * p / (a - b * p)) (Ioo 0 (a / p)) ∧
      ∀ b, 0 < b → b * p < a → elasticity (-b) (a - b * p) p = b * p / (a - b * p) := by
  refine ⟨?_, fun b _ _ => by unfold elasticity; ring⟩
  intro x hx y hy hxy
  have hx' : x * p < a := by have := hx.2; rwa [lt_div_iff₀ hp] at this
  have hy' : y * p < a := by have := hy.2; rwa [lt_div_iff₀ hp] at this
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos ha hp]

/-- Total welfare under linear demand `q = a − bp` at price `p ≤ a/b` with unit cost `c`:
consumer surplus `∫_p^{a/b} (a − bx) dx` plus profit `(p − c)(a − bp)`. -/
noncomputable def linWelfare (a b c p : ℝ) : ℝ :=
  (∫ x in p..a / b, (a - b * x)) + (p - c) * (a - b * p)

theorem linCS_eq {a b p : ℝ} (hb : 0 < b) :
    (∫ x in p..a / b, (a - b * x)) = (a - b * p) ^ 2 / (2 * b) := by
  have hd : ∀ x ∈ Set.uIcc p (a / b),
      HasDerivAt (fun y => a * y - b * y ^ 2 / 2) (a - b * x) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul a).sub (((hasDerivAt_pow 2 x).const_mul b).div_const 2)
    refine this.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  field_simp
  ring

/-- **Review Exercise 3 (ii)** (Tirole, p. 461). With `0 < b`, `0 ≤ c < a/b`, the monopoly
price `pᵐ = (a + bc)/(2b)` maximises profit; the welfare under marginal-cost pricing is
`(a − bc)²/(2b)`, the welfare loss is `(a − bc)²/(8b)`, and the relative welfare loss is `1/4`
for every `b`. -/
theorem review_exercise_3_ii {a b c : ℝ} (hb : 0 < b) (hc : b * c < a) :
    (∀ p, (p - c) * (a - b * p) ≤ ((a + b * c) / (2 * b) - c) * (a - b * ((a + b * c) / (2 * b))))
      ∧ linWelfare a b c c = (a - b * c) ^ 2 / (2 * b) ∧
      linWelfare a b c c - linWelfare a b c ((a + b * c) / (2 * b)) = (a - b * c) ^ 2 / (8 * b) ∧
      (linWelfare a b c c - linWelfare a b c ((a + b * c) / (2 * b))) / linWelfare a b c c =
        1 / 4 := by
  have hW : ∀ p, linWelfare a b c p = (a - b * p) ^ 2 / (2 * b) + (p - c) * (a - b * p) := by
    intro p; unfold linWelfare; rw [linCS_eq hb]
  have hpos : 0 < a - b * c := by linarith
  have hWc : linWelfare a b c c = (a - b * c) ^ 2 / (2 * b) := by rw [hW]; ring
  have hWL : linWelfare a b c c - linWelfare a b c ((a + b * c) / (2 * b)) =
      (a - b * c) ^ 2 / (8 * b) := by
    rw [hW, hW]; field_simp; ring
  refine ⟨fun p => ?_, hWc, hWL, ?_⟩
  · have e : ((a + b * c) / (2 * b) - c) * (a - b * ((a + b * c) / (2 * b))) =
        (a - b * c) ^ 2 / (4 * b) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * b * p - a - b * c)]
  · rw [hWL, hWc]
    have : (a - b * c) ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-! ### Review Exercise 4 -/

/-- **Review Exercise 4 (i)** (Tirole, pp. 461-462). Constant marginal cost `c`, demand
`D(p, d)` differentiable, with `∂D/∂d > 0` and `∂²D/∂p∂d ≥ 0`, and positive sales at the
monopoly price for `d`. Then the monopoly
price is a nondecreasing function of `d`, in the strong sense of the exercise: any monopoly
price for `d'` does not exceed any monopoly price for `d` when `d' < d` (proved by the
revealed-preference reasoning of §1.1.1, without concavity; the concave case is a special
case). -/
theorem review_exercise_4_i {D Dp Dpd Dd : ℝ → ℝ → ℝ} {c d d' pm pm' : ℝ}
    (hDpos : 0 < D pm d)
    (hDp : ∀ x e, HasDerivAt (fun y => D y e) (Dp x e) x)
    (hDpd : ∀ x e, HasDerivAt (fun e' => Dp x e') (Dpd x e) e) (hcross : ∀ x e, 0 ≤ Dpd x e)
    (hDd : ∀ x e, HasDerivAt (fun e' => D x e') (Dd x e) e) (hshift : ∀ x e, 0 < Dd x e)
    (hdd : d' < d)
    (hm : ∀ p, (p - c) * D p d ≤ (pm - c) * D pm d)
    (hm' : ∀ p, (p - c) * D p d' ≤ (pm' - c) * D pm' d') : pm' ≤ pm := by
  -- the monopoly price is at least c
  have hc : c ≤ pm := by
    by_contra h
    push Not at h
    have := hm c
    simp only [sub_self, zero_mul] at this
    have : (pm - c) * D pm d < 0 := mul_neg_of_neg_of_pos (by linarith) hDpos
    linarith
  -- h(x) = D(x, d) − D(x, d') is positive and nondecreasing
  have hDpmono : ∀ x, Monotone (fun e => Dp x e) :=
    fun x => monotone_of_hasDerivAt_nonneg (hDpd x) (fun e => hcross x e)
  have hh : Monotone (fun x => D x d - D x d') := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => Dp x d - Dp x d')
      (fun x => (hDp x d).sub (hDp x d'))
    intro x
    simp only [Pi.zero_apply, sub_nonneg]
    exact hDpmono x hdd.le
  have hhpos : ∀ x, 0 < D x d - D x d' := by
    intro x
    have := strictMono_of_hasDerivAt_pos (hDd x) (hshift x) hdd
    linarith
  by_contra hlt
  push Not at hlt
  have h1 := hm' pm
  have h2 := hm pm'
  have key : (pm' - c) * (D pm' d - D pm' d') ≤ (pm - c) * (D pm d - D pm d') := by nlinarith
  have hmono := hh hlt.le
  simp only at hmono
  have : (pm - c) * (D pm d - D pm d') < (pm' - c) * (D pm' d - D pm' d') := by
    calc (pm - c) * (D pm d - D pm d') ≤ (pm - c) * (D pm' d - D pm' d') :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ < (pm' - c) * (D pm' d - D pm' d') :=
          mul_lt_mul_of_pos_right (by linarith) (hhpos pm')
  linarith

/-- An instance of the hypotheses of `review_exercise_4_i`: `D(p, d) = d − p` (so
`∂D/∂d = 1`, `∂²D/∂p∂d = 0`), `c = 0`, `d' = 1 < d = 2`, with monopoly prices `1/2` and `1`. -/
theorem review_exercise_4_i_instance : (1 / 2 : ℝ) ≤ 1 :=
  review_exercise_4_i (D := fun p e => e - p) (Dp := fun _ _ => -1) (Dpd := fun _ _ => 0)
    (Dd := fun _ _ => 1) (c := 0) (d := 2) (d' := 1) (by norm_num)
    (fun x e => by simpa using (hasDerivAt_id x).const_sub e)
    (fun x e => hasDerivAt_const e _) (fun _ _ => le_rfl)
    (fun x e => by simpa using (hasDerivAt_id e).sub_const x) (fun _ _ => one_pos)
    (by norm_num) (fun p => by nlinarith [sq_nonneg (p - 1)])
    (fun p => by nlinarith [sq_nonneg (p - 1 / 2)])

/-- **Review Exercise 4 (ii)** (Tirole, p. 462). For `D(p, d) = d(1 − p)` (`d > 0`),
`∂D/∂d = 1 − p > 0` on `p < 1` while `∂²D/∂p∂d = −1 < 0`: the sufficient condition fails, and
the monopoly price `(1 + c)/2` does not depend on `d`. -/
theorem review_exercise_4_ii {c d : ℝ} (hd : 0 < d) :
    (∀ p, (p - c) * (d * (1 - p)) ≤ ((1 + c) / 2 - c) * (d * (1 - (1 + c) / 2))) ∧
      HasDerivAt (fun p => d * (1 - p)) (-d) 0 ∧
      HasDerivAt (fun e => -e) (-1) d := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le (sq_nonneg (p - (1 + c) / 2))]
  · have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul d
    simpa using this
  · exact (hasDerivAt_id' d).neg

/-! ### Review Exercise 5 -/

/-- Two-period profit with linear demand `q = 1 − p`, marginal cost `c` in period 1 and
`c − λq₁` in period 2, discount factor `δ` (Tirole, Review Exercise 5, p. 462). -/
def reviewFiveProfit (c lam δ p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * (1 - p₁) + δ * ((p₂ - (c - lam * (1 - p₁))) * (1 - p₂))

/-- **Review Exercise 5** (Tirole, p. 462). With `0 < λ`, `0 < δ ≤ 1`, `δλ² < 4` ("λ small")
and `c < 1`: the optimal outputs are `q₁ = (1 − c)(2 + δλ)/(4 − δλ²)` and
`q₂ = (1 − c + λq₁)/2` (prices `pᵢ = 1 − qᵢ`); in period 2 the Lerner index equals the inverse
elasticity `q₂/p₂` (with marginal cost `c − λq₁`), in period 1 it is below it
(`(p₁ − c)/p₁ < q₁/p₁`: the firm sells more to learn); and output grows,
`q₂ − q₁ = (1 − c)λ(1 − δ)/(4 − δλ²)`, which is positive iff `δ < 1` (with no discounting
output is constant, correction 6). -/
theorem review_exercise_5 {c lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : δ * lam ^ 2 < 4) (hc : c < 1) :
    let q₁ := (1 - c) * (2 + δ * lam) / (4 - δ * lam ^ 2)
    let q₂ := (1 - c + lam * q₁) / 2
    (∀ p₁ p₂, reviewFiveProfit c lam δ p₁ p₂ ≤ reviewFiveProfit c lam δ (1 - q₁) (1 - q₂)) ∧
      ((1 - q₂) - (c - lam * q₁) = q₂) ∧ (1 - q₁ - c < q₁) ∧
      q₂ - q₁ = (1 - c) * lam * (1 - δ) / (4 - δ * lam ^ 2) ∧ (0 < q₂ - q₁ ↔ δ < 1) := by
  intro q₁ q₂
  have hden : 0 < 4 - δ * lam ^ 2 := by linarith
  have hq₁ : q₁ * (4 - δ * lam ^ 2) = (1 - c) * (2 + δ * lam) := by
    change (1 - c) * (2 + δ * lam) / (4 - δ * lam ^ 2) * (4 - δ * lam ^ 2) = _
    field_simp
  have hgrow : q₂ - q₁ = (1 - c) * lam * (1 - δ) / (4 - δ * lam ^ 2) := by
    change (1 - c + lam * q₁) / 2 - q₁ = _
    rw [eq_div_iff hden.ne']
    nlinarith
  refine ⟨fun p₁ p₂ => ?_, ?_, ?_, hgrow, ?_⟩
  · -- inner maximisation over p₂, then the concave quadratic in q₁ = 1 − p₁
    unfold reviewFiveProfit
    set x := 1 - p₁ with hx
    have hin : δ * ((p₂ - (c - lam * x)) * (1 - p₂)) ≤ δ * ((1 - c + lam * x) ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_left _ hδ0.le
      nlinarith [sq_nonneg (p₂ - (1 + c - lam * x) / 2)]
    have hp1 : p₁ = 1 - x := by rw [hx]; ring
    rw [hp1]
    have hopt2 : δ * ((1 - q₂ - (c - lam * (1 - (1 - q₁)))) * (1 - (1 - q₂))) =
        δ * ((1 - c + lam * q₁) ^ 2 / 4) := by
      change δ * ((1 - (1 - c + lam * q₁) / 2 - (c - lam * (1 - (1 - q₁)))) *
        (1 - (1 - (1 - c + lam * q₁) / 2))) = _
      ring
    rw [hopt2]
    clear_value q₂ q₁
    have e : ((1 - q₁ - c) * (1 - (1 - q₁)) + δ * ((1 - c + lam * q₁) ^ 2 / 4)) -
        ((1 - x - c) * (1 - (1 - x)) + δ * ((1 - c + lam * x) ^ 2 / 4)) =
        (4 - δ * lam ^ 2) / 4 * (x - q₁) ^ 2 := by
      linear_combination (-(q₁ - x) / 2) * hq₁
    have hsq : 0 ≤ (4 - δ * lam ^ 2) / 4 * (x - q₁) ^ 2 := by positivity
    linarith
  · change 1 - (1 - c + lam * q₁) / 2 - (c - lam * q₁) = (1 - c + lam * q₁) / 2
    ring
  · have : (1 - c) / 2 < q₁ := by
      change (1 - c) / 2 < (1 - c) * (2 + δ * lam) / (4 - δ * lam ^ 2)
      rw [div_lt_div_iff₀ (by norm_num) hden]
      have : 0 < 1 - c := by linarith
      nlinarith [mul_pos hδ0 hlam, mul_pos this (mul_pos hδ0 hlam)]
    linarith
  · rw [hgrow]
    have h1c : 0 < 1 - c := by linarith
    constructor
    · intro h
      by_contra hδ
      push Not at hδ
      have : δ = 1 := le_antisymm hδ1 hδ
      rw [this] at h
      simp at h
    · intro h
      apply div_pos _ hden
      exact mul_pos (mul_pos h1c hlam) (by linarith)

end TIO.Monopoly
