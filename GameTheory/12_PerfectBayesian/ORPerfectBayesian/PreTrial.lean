/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.BeerQuiche

/-!
# Exercise 246.2: pre-trial negotiation

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.4, pp. 246-247 (Exercise
246.2, Figure 247.1).

Player 1 is non-negligent (`tl`) or negligent (`tr`, prior probability `q`, a parameter: the book
does not give it); she offers `3` (`true`) or `5` (`false`); player 2 accepts (`Y = true`) or
rejects (`N = false`). Payoffs (`ptU`, Figure 247.1): an accepted offer `o` gives `(-o, o)`; a
rejection gives `(-6, 0)` if player 1 is non-negligent and `(-11, 5)` if she is negligent.

* `exercise_246_2_a`: the situation as a signaling game (`ptGame q`, a `sigBEGOA`) with the payoffs
  of Figure 247.1.
* `pt_scalar`, `pt_iff`, `exercise_246_2_b`: **all sequential equilibria** (and PBE), for every
  prior `q ∈ (0, 1)`:
  - `PT5` (both types offer `5`, for every `q`): `5` is accepted, `µ(neg | 3) ≥ 3/5` and `3` is
    accepted with probability at most `1/3` (rejected for sure if `µ(neg | 3) > 3/5`);
  - `PT3` (both types offer `3`): if `q < 3/5`, `3` is accepted; if `q = 3/5`, `3` is accepted
    with probability `a₃` and `5` with probability `a₅ ≤ 4a₃/3`; if `q > 3/5` both offers are
    rejected; in all cases `5` is accepted unless `µ(neg | 5) = 1`;
  - `PTH` (only for `q > 3/5`): the non-negligent type offers `3`, the negligent type mixes,
    `µ(neg | 5) = 1`, and either both offers are rejected (when the negligent type offers `3`
    with probability `x ≥ 3(1 − q)/(2q)`), or `x = 3(1 − q)/(2q)` (so `µ(neg | 3) = 3/5`) and
    the acceptance probabilities satisfy `4a₃ = 3a₅ > 0`.
  There are no separating equilibria.
* `exercise_246_2_c`: a criterion ruling out unreasonable equilibria — the D1 criterion of
  Cho and Kreps (universal divinity of Banks and Sobel, for two types) `PassesD1`: after an
  unused message, a type for whom the set of player 2's responses (acceptance probabilities)
  making the deviation weakly profitable is contained in the set making it strictly profitable
  for the other type gets belief zero. Every `PT5` equilibrium fails it (the negligent type gains
  from offering `3` only if it is accepted with probability `≥ 3/4`, the non-negligent type for
  every probability `> 1/3`, so after `3` player 2 must believe "non-negligent" and accept),
  while for every `q` some sequential equilibrium of type `PT3` passes it.
  `exercise_246_2_c_ic`: MWG's intuitive criterion (13.AA.4) does not suffice: the pure `PT5`
  equilibrium has reasonable beliefs relative to `Θ**` and passes it.

## Departures

* The prior probability of negligence is not given in the book: it is a parameter `q ∈ (0, 1)`
  and the answer is given by cases (docs/corrections.md).
* "Player 1 has to pay 5 to player 2 if he is negligent": "he" is player 1 (pronoun slip).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function
  MWG.AdverseSelection MWG.SimultaneousMoveGames

/-! ### The game -/

/-- The priors: player 1 is negligent (`tr`) with probability `q`, non-negligent (`tl`) with
probability `1 − q`; player 2 has one type. -/
noncomputable def ptPrior (q : ℝ) : (i : Fin 2) → exTypes i → ℝ :=
  fun i t => if (i : ℕ) = 0 then (if (t : ℕ) = 1 then q else 1 - q) else 1

theorem ptPrior_tl (q : ℝ) : ptPrior q 0 tl = 1 - q := rfl

theorem ptPrior_tr (q : ℝ) : ptPrior q 0 tr = q := rfl

theorem ptPrior_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ∀ i t, 0 < ptPrior q i t := by
  intro i t
  rcases fin_two_cases i with rfl | rfl
  · rcases ex0_cases t with rfl | rfl
    · rw [ptPrior_tl]
      linarith
    · rw [ptPrior_tr]
      exact hq0
  · rw [show ptPrior q 1 t = 1 from rfl]
    norm_num

theorem ptPrior_sum (q : ℝ) : ∀ i, ∑ t, ptPrior q i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_ex0, ptPrior_tl, ptPrior_tr]
    ring
  · rw [sum_ex1]
    rfl

/-- The payoffs of Figure 247.1 (O&R, p. 247): the offer `m` (`true`: `3`, `false`: `5`) accepted
(`r = true`) gives `(-o, o)`; rejected, `(-6, 0)` for the non-negligent type `tl` and `(-11, 5)`
for the negligent type `tr` (court expenses `6`, compensation `5` if negligent). -/
def ptU (i : Fin 2) (t : exTypes 0) (m r : Bool) : ℝ :=
  if i = 0 then (if r then -(if m then 3 else 5) else if (t : ℕ) = 1 then -11 else -6)
  else (if r then (if m then 3 else 5) else if (t : ℕ) = 1 then 5 else 0)

/-- **Exercise 246.2** (O&R, p. 246): the pre-trial negotiation game with prior `q` of
negligence. -/
noncomputable abbrev ptGame {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    BEGOA (sigForm Bool Bool).toSimultaneous exTypes :=
  sigBEGOA Bool Bool (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU

theorem ptU_n3 (r : Bool) : ptU 0 tl true r = if r then -3 else -6 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_n5 (r : Bool) : ptU 0 tl false r = if r then -5 else -6 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_g3 (r : Bool) : ptU 0 tr true r = if r then -3 else -11 := by
  cases r <;> norm_num [ptU, tr_val]

theorem ptU_g5 (r : Bool) : ptU 0 tr false r = if r then -5 else -11 := by
  cases r <;> norm_num [ptU, tr_val]

theorem ptU_2n3 (r : Bool) : ptU 1 tl true r = if r then 3 else 0 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_2n5 (r : Bool) : ptU 1 tl false r = if r then 5 else 0 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_2g3 (r : Bool) : ptU 1 tr true r = if r then 3 else 5 := by
  cases r <;> norm_num [ptU, tr_val]

theorem ptU_2g5 (r : Bool) : ptU 1 tr false r = 5 := by
  cases r <;> norm_num [ptU, tr_val]

/-- **Exercise 246.2 (a)** (O&R, p. 246). The pre-trial negotiation is a signaling game
(`IsSignalingGame`, §12.3.1): player 1 (who knows whether she is negligent) sends the offer,
player 2 (one type) accepts or rejects, the prior of negligence is `q`, and the payoffs are those
of Figure 247.1. -/
theorem exercise_246_2_a {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsSignalingGame (sigForm Bool Bool).toSimultaneous exTypes ∧
      (ptGame hq0 hq1).prior 0 tl = 1 - q ∧ (ptGame hq0 hq1).prior 0 tr = q ∧
      (∀ θ : (i : Fin 2) → exTypes i, θ 0 = tl →
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr true] = -3 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr true] = 3 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr false] = -6 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr false] = 0 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr true] = -5 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr true] = 5 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr false] = -6 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr false] = 0) ∧
      (∀ θ : (i : Fin 2) → exTypes i, θ 0 = tr →
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr true] = -3 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr true] = 3 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr false] = -11 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr false] = 5 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr true] = -5 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr true] = 5 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr false] = -11 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr false] = 5) := by
  refine ⟨sigForm_isSignalingGame (by simp), rfl, rfl, fun θ hθ => ?_, fun θ hθ => ?_⟩ <;>
    simp only [sigBEGOA, sigPay, hθ, ptU_n3, ptU_n5, ptU_g3, ptU_g5, ptU_2n3, ptU_2n5, ptU_2g3,
      ptU_2g5, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-! ### The sequential equilibria, on the reduced variables -/

/-- Both types offer `5` (`xn`, `xg`: probabilities that the non-negligent and the negligent
type offer `3`; `a3`, `a5`: acceptance probabilities; `v3`, `v5`: beliefs of negligence). -/
def PT5 (q xn xg a3 a5 v3 v5 : ℝ) : Prop :=
  xn = 0 ∧ xg = 0 ∧ a5 = 1 ∧ v5 = q ∧ 3 / 5 ≤ v3 ∧ a3 ≤ 1 / 3 ∧ (3 / 5 < v3 → a3 = 0)

/-- Both types offer `3`. -/
def PT3 (q xn xg a3 a5 v3 v5 : ℝ) : Prop :=
  xn = 1 ∧ xg = 1 ∧ v3 = q ∧ (v5 < 1 → a5 = 1) ∧
    ((q < 3 / 5 ∧ a3 = 1) ∨ (q = 3 / 5 ∧ 3 * a5 ≤ 4 * a3) ∨ (3 / 5 < q ∧ a3 = 0 ∧ a5 = 0))

/-- The non-negligent type offers `3`, the negligent type mixes (only for `q > 3/5`). -/
def PTH (q xn xg a3 a5 v3 v5 : ℝ) : Prop :=
  xn = 1 ∧ 0 < xg ∧ xg < 1 ∧ 3 / 5 < q ∧ v5 = 1 ∧ v3 * ((1 - q) + q * xg) = q * xg ∧
    ((a3 = 0 ∧ a5 = 0 ∧ 3 * (1 - q) ≤ 2 * q * xg) ∨
      (2 * q * xg = 3 * (1 - q) ∧ 4 * a3 = 3 * a5 ∧ 0 < a5))

theorem nonpos_of_mul_nonpos_of_pos {a b : ℝ} (ha : 0 < a) (h : a * b ≤ 0) : b ≤ 0 := by
  nlinarith

/-- **Pre-trial negotiation on the reduced variables.** For a prior `q ∈ (0, 1)` and
probabilities `xn, xg, a3, a5, v3, v5`, the equilibrium conditions (optimality of both types
and of player 2's responses, Bayes' rule on the path) hold iff the variables are of type `PT5`,
`PT3` or `PTH`. -/
theorem pt_scalar {q xn xg a3 a5 v3 v5 : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hn0 : 0 ≤ xn)
    (hn1 : xn ≤ 1) (hg0 : 0 ≤ xg) (hg1 : xg ≤ 1) (h30 : 0 ≤ a3) (h31 : a3 ≤ 1) (h50 : 0 ≤ a5)
    (h51 : a5 ≤ 1) (hv30 : 0 ≤ v3) (hv31 : v3 ≤ 1) (hv50 : 0 ≤ v5) (hv51 : v5 ≤ 1) :
    ((1 - xn) * (3 * a3 - a5) ≤ 0 ∧ xn * (a5 - 3 * a3) ≤ 0 ∧
      (1 - xg) * (8 * a3 - 6 * a5) ≤ 0 ∧ xg * (6 * a5 - 8 * a3) ≤ 0 ∧
      (1 - a3) * (3 - 5 * v3) ≤ 0 ∧ a3 * (5 * v3 - 3) ≤ 0 ∧
      (1 - a5) * (5 - 5 * v5) ≤ 0 ∧ a5 * (5 * v5 - 5) ≤ 0 ∧
      ((0 < xn ∨ 0 < xg) → v3 * ((1 - q) * xn + q * xg) = q * xg) ∧
      ((xn < 1 ∨ xg < 1) → v5 * ((1 - q) * (1 - xn) + q * (1 - xg)) = q * (1 - xg))) ↔
    PT5 q xn xg a3 a5 v3 v5 ∨ PT3 q xn xg a3 a5 v3 v5 ∨ PTH q xn xg a3 a5 v3 v5 := by
  constructor
  · rintro ⟨Sn1, Sn2, Sg1, Sg2, R31, R32, R51, R52, B3, B5⟩
    rcases eq_or_lt_of_le hn0 with hxn | hxn
    · -- the non-negligent type offers `5` for sure
      subst hxn
      have hB5 := B5 (Or.inl (by norm_num))
      have hv5 : v5 < 1 := by
        by_contra h
        have h1 : v5 = 1 := le_antisymm hv51 (not_lt.mp h)
        rw [h1] at hB5
        nlinarith
      have ha5 : a5 = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a5) (by linarith) R51
        linarith
      rw [ha5] at Sn1 Sg2
      have ha3 : a3 ≤ 1 / 3 := by linarith
      have hxg : xg = 0 := eq_zero_of_mul_nonpos hg0 (by linarith) Sg2
      rw [hxg] at hB5
      have hv5q : v5 = q := by linarith
      have hv3 : 3 / 5 ≤ v3 := by
        have := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - a3) R31
        linarith
      refine Or.inl ⟨rfl, hxg, ha5, hv5q, hv3, ha3, fun h => ?_⟩
      exact eq_zero_of_mul_nonpos h30 (by linarith) R32
    · rcases eq_or_lt_of_le hn1 with hxn' | hxn'
      · -- the non-negligent type offers `3` for sure
        subst hxn'
        rcases eq_or_lt_of_le hg1 with hxg | hxg
        · -- pooling on `3`
          subst hxg
          have hv3 : v3 = q := by
            have := B3 (Or.inl hxn)
            linarith
          have hc5 : v5 < 1 → a5 = 1 := fun h => by
            have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a5) (by linarith) R51
            linarith
          rw [hv3] at R31 R32
          refine Or.inr (Or.inl ⟨rfl, rfl, hv3, hc5, ?_⟩)
          rcases lt_trichotomy q (3 / 5) with hq | hq | hq
          · left
            refine ⟨hq, ?_⟩
            have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a3) (by linarith) R31
            linarith
          · right; left
            exact ⟨hq, by linarith⟩
          · right; right
            have ha3 : a3 = 0 := eq_zero_of_mul_nonpos h30 (by linarith) R32
            refine ⟨hq, ha3, ?_⟩
            rw [ha3] at Sn2
            linarith
        · -- the negligent type offers `5` with positive probability
          have hv5 : v5 = 1 := by
            have := B5 (Or.inr hxg)
            have h2 : (v5 - 1) * (q * (1 - xg)) = 0 := by linarith
            rcases mul_eq_zero.mp h2 with h | h
            · linarith
            · exfalso
              nlinarith [mul_pos hq0 (by linarith : (0 : ℝ) < 1 - xg)]
          rcases eq_or_lt_of_le hg0 with hxg0 | hxg0
          · -- separating: impossible
            subst hxg0
            have hv3 : v3 = 0 := by
              have := B3 (Or.inl hxn)
              have h2 : v3 * (1 - q) = 0 := by linarith
              rcases mul_eq_zero.mp h2 with h | h
              · exact h
              · linarith
            rw [hv3] at R31
            have ha3 : a3 = 1 := by
              have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a3) (by norm_num) R31
              linarith
            rw [ha3] at Sg1
            linarith
          · -- the negligent type mixes
            have hB3 := B3 (Or.inl hxn)
            have hD : 0 < (1 - q) + q * xg := by nlinarith [mul_nonneg hq0.le hg0]
            have hind : 4 * a3 = 3 * a5 := by
              have h1 := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - xg) Sg1
              have h2 := nonpos_of_mul_nonpos_of_pos hxg0 Sg2
              linarith
            have hqx : q * xg < q := by nlinarith [mul_lt_mul_of_pos_left hxg hq0]
            refine Or.inr (Or.inr ⟨rfl, hxg0, hxg, ?_, hv5, by linarith, ?_⟩)
            · rcases eq_or_lt_of_le h50 with ha5 | ha5
              · rw [← ha5] at hind
                have ha3 : a3 = 0 := by linarith
                rw [ha3] at R31
                have hv3 : 3 / 5 ≤ v3 := by linarith
                nlinarith [mul_le_mul_of_nonneg_right hv3 hD.le]
              · have ha3 : 0 < a3 := by linarith
                have hv3a := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - a3) R31
                have hv3b := nonpos_of_mul_nonpos_of_pos ha3 R32
                have hv3 : v3 = 3 / 5 := by linarith
                rw [hv3] at hB3
                linarith
            · rcases eq_or_lt_of_le h50 with ha5 | ha5
              · rw [← ha5] at hind
                have ha3 : a3 = 0 := by linarith
                rw [ha3] at R31
                have hv3 : 3 / 5 ≤ v3 := by linarith
                refine Or.inl ⟨ha3, ha5.symm, ?_⟩
                nlinarith [mul_le_mul_of_nonneg_right hv3 hD.le]
              · have ha3 : 0 < a3 := by linarith
                have hv3a := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - a3) R31
                have hv3b := nonpos_of_mul_nonpos_of_pos ha3 R32
                have hv3 : v3 = 3 / 5 := by linarith
                rw [hv3] at hB3
                exact Or.inr ⟨by linarith, hind, ha5⟩
      · -- the non-negligent type mixes: impossible
        have h1 := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - xn) Sn1
        have h2 := nonpos_of_mul_nonpos_of_pos hxn Sn2
        have hB5 := B5 (Or.inl hxn')
        have hv5 : v5 < 1 := by
          by_contra h
          have h3 : v5 = 1 := le_antisymm hv51 (not_lt.mp h)
          rw [h3] at hB5
          nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - q) (by linarith : (0 : ℝ) < 1 - xn)]
        have ha5 : a5 = 1 := by
          have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a5) (by linarith) R51
          linarith
        have ha3 : a3 = 1 / 3 := by linarith
        rw [ha5, ha3] at Sg2
        have hxg : xg = 0 := eq_zero_of_mul_nonpos hg0 (by norm_num) Sg2
        have hv3 : v3 = 0 := by
          have := B3 (Or.inl hxn)
          rw [hxg] at this
          have h3 : v3 * ((1 - q) * xn) = 0 := by linarith
          rcases mul_eq_zero.mp h3 with h | h
          · exact h
          · exfalso
            nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - q) hxn]
        rw [hv3, ha3] at R31
        norm_num at R31
  · rintro (⟨rfl, rfl, rfl, rfl, hv3, ha3, hc⟩ | ⟨rfl, rfl, rfl, hc5, hcase⟩ |
      ⟨rfl, hg0', hg1', hq, rfl, hB3, hcase⟩)
    · refine ⟨by linarith, by norm_num, by linarith, by norm_num, by nlinarith, ?_, by norm_num,
        by nlinarith, fun h => by norm_num at h, fun _ => by ring⟩
      rcases eq_or_lt_of_le hv3 with h | h
      · rw [← h]
        norm_num
      · rw [hc h]
        norm_num
    · have hR51 : (1 - a5) * (5 - 5 * v5) ≤ 0 := by
        rcases eq_or_lt_of_le hv51 with h | h
        · rw [h]
          norm_num
        · rw [hc5 h]
          norm_num
      rcases hcase with ⟨hq, rfl⟩ | ⟨rfl, h⟩ | ⟨hq, rfl, rfl⟩
      · exact ⟨by norm_num, by linarith, by norm_num, by linarith, by norm_num, by nlinarith, hR51,
          by nlinarith, fun _ => by ring, fun h => by norm_num at h⟩
      · exact ⟨by norm_num, by linarith, by norm_num, by linarith, by norm_num, by norm_num, hR51,
          by nlinarith, fun _ => by ring, fun h => by norm_num at h⟩
      · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by norm_num, hR51,
          by norm_num, fun _ => by ring, fun h => by norm_num at h⟩
    · have hD : 0 < (1 - q) + q * xg := by nlinarith
      have hS : 8 * a3 - 6 * a5 = 0 := by
        rcases hcase with ⟨rfl, rfl, -⟩ | ⟨-, h, -⟩ <;> linarith
      have hv3 : 3 / 5 ≤ v3 ∧ (0 < a3 → v3 = 3 / 5) := by
        rcases hcase with ⟨rfl, rfl, h⟩ | ⟨h, -, -⟩
        · refine ⟨?_, fun h' => absurd h' (lt_irrefl 0)⟩
          by_contra hlt
          have hlt' : v3 < 3 / 5 := not_le.mp hlt
          nlinarith [mul_lt_mul_of_pos_right hlt' hD]
        · have h5 : (5 * v3 - 3) * ((1 - q) + q * xg) = 0 := by linarith
          rcases mul_eq_zero.mp h5 with h6 | h6
          · exact ⟨by linarith, fun _ => by linarith⟩
          · linarith
      have hR32 : a3 * (5 * v3 - 3) ≤ 0 := by
        rcases eq_or_lt_of_le h30 with h | h
        · rw [← h]
          norm_num
        · rw [hv3.2 h]
          norm_num
      have hS' : 6 * a5 - 8 * a3 = 0 := by linarith
      refine ⟨by norm_num, ?_, by rw [hS]; norm_num, by rw [hS']; norm_num,
        by nlinarith [hv3.1], hR32,
        by norm_num, by norm_num, fun _ => by linarith, fun _ => by ring⟩
      rcases hcase with ⟨rfl, rfl, -⟩ | ⟨-, h, -⟩ <;> linarith

/-! ### All sequential equilibria -/

/-- **Exercise 246.2 (b)**, the reduced form. For every prior `q ∈ (0, 1)` the reduced
equilibrium conditions (those of every PBE and every sequential equilibrium) hold iff the
strategies are probabilities and of type `PT5`, `PT3` or `PTH`. -/
theorem pt_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) :
    IsSigMixEq (ptPrior q) ptU x y ν ↔ SigProb x y ν ∧
      (PT5 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PT3 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PTH q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) := by
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1, hν0, hν1, hS, hR, hB⟩
    refine ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, ?_⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    have hS1 := hS tl true
    have hS2 := hS tl false
    have hW1 := hS tr true
    have hW2 := hS tr false
    have hR1 := hR true true
    have hR2 := hR true false
    have hR3 := hR false true
    have hR4 := hR false false
    simp only [sigU, sigV, ptU_n3, ptU_n5, ptU_g3, ptU_g5, ptU_2n3, ptU_2n5, ptU_2g3, ptU_2g5,
      ↓reduceIte, Bool.false_eq_true, e1, e2, e3, e4, e5, e6] at hS1 hS2 hW1 hW2 hR1 hR2 hR3 hR4
    refine (pt_scalar hq0 hq1 (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
      (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
      (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
      (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mp
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, fun h => ?_, fun h => ?_⟩
    · have hex : ∃ t, 0 < x t true := by
        rcases h with h | h
        · exact ⟨tl, h⟩
        · exact ⟨tr, h⟩
      have := hB true hex tr
      rw [ptPrior_tl, ptPrior_tr] at this
      linarith
    · have hex : ∃ t, 0 < x t false := by
        rcases h with h | h
        · exact ⟨tl, by linarith⟩
        · exact ⟨tr, by linarith⟩
      have := hB false hex tr
      rw [ptPrior_tl, ptPrior_tr, e1, e2] at this
      linarith
  · rintro ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, hT⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    obtain ⟨Sn1, Sn2, Sg1, Sg2, R31, R32, R51, R52, B3, B5⟩ :=
      (pt_scalar hq0 hq1 (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
        (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
        (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
        (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mpr hT
    refine ⟨hx0, hx1, hy0, hy1, hν0, hν1, fun t m' => ?_, fun m r' => ?_, fun m hm t' => ?_⟩
    · rcases ex0_cases t with rfl | rfl <;> cases m' <;>
        simp only [sigU, ptU_n3, ptU_n5, ptU_g3, ptU_g5, ↓reduceIte, Bool.false_eq_true,
          e1, e2, e3, e4] <;> linarith
    · cases m <;> cases r' <;>
        simp only [sigV, ptU_2n3, ptU_2n5, ptU_2g3, ptU_2g5, ↓reduceIte, Bool.false_eq_true, e3,
          e4, e5, e6] <;> linarith
    · cases m
      · have hlt : x tl true < 1 ∨ x tr true < 1 := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have := B5 hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [ptPrior_tl, ptPrior_tr, e1, e2, e6] <;> linarith
      · have hlt : 0 < x tl true ∨ 0 < x tr true := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl ht
          · exact Or.inr ht
        have := B3 hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [ptPrior_tl, ptPrior_tr, e5] <;> linarith

/-- **Exercise 246.2 (b)** (O&R, p. 246): the sequential equilibria of the pre-trial negotiation
game, for every prior `q ∈ (0, 1)` of negligence. Every sequential equilibrium of the associated
extensive game comes from a profile of type `PT5`, `PT3` or `PTH` (the latter only for
`q > 3/5`); conversely every such profile, with its beliefs, is a sequential equilibrium (and a
perfect Bayesian equilibrium). -/
theorem exercise_246_2_b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ β μ, IsSeqEquilibrium (assocForm (ptGame hq0 hq1))
        (assoc_finite (ptGame hq0 hq1) sigForm_finite) (assoc_h0 (ptGame hq0 hq1))
        (assocPayoff (ptGame hq0 hq1)) β μ →
      ∃ σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ,
        (∀ i, assocBehav (ptGame hq0 hq1) σ i = β i) ∧ ∃ ν : Bool → exTypes 0 → ℝ,
          PT5 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr) ∨
          PT3 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr) ∨
          PTH q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr)) ∧
    ∀ x y ν, SigProb x y ν →
      (PT5 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PT3 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PTH q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) →
      IsPBE (ptGame hq0 hq1) sigForm_finite (sigMix x y) (sigBel (ptPrior q) ν) ∧
      IsSeqEquilibrium (assocForm (ptGame hq0 hq1)) (assoc_finite (ptGame hq0 hq1) sigForm_finite)
        (assoc_h0 (ptGame hq0 hq1)) (assocPayoff (ptGame hq0 hq1))
        (assocProfile (ptGame hq0 hq1) (sigMix x y))
        (prodBelief (ptGame hq0 hq1) (sigBel (ptPrior q) ν)) := by
  refine ⟨fun β μ hSE => ?_, fun x y ν hp hT => ?_⟩
  · obtain ⟨σ, hσ, ν, hν⟩ := sig_SE_reduced (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU hSE
    exact ⟨σ, hσ, ν, ((pt_iff hq0 hq1 _ _ _).mp hν).2⟩
  · have h := (pt_iff hq0 hq1 x y ν).mpr ⟨hp, hT⟩
    exact ⟨isPBE_sigMix (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU h,
      sigMix_isSE (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU h⟩

/-- **Exercise 246.2 (b)**, perfect Bayesian equilibria: every PBE (Definition 232.1, mixed
strategies allowed) is of type `PT5`, `PT3` or `PTH`. -/
theorem exercise_246_2_b_pbe {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ}
    {μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ}
    (hP : IsPBE (ptGame hq0 hq1) sigForm_finite σ μ) :
    PT5 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) ∨
      PT3 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) ∨
      PTH q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) :=
  ((pt_iff hq0 hq1 _ _ _).mp
    (isSigMixEq_of_isPBE (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU hP)).2

/-- **Exercise 246.2 (b)**: no separating sequential equilibrium (a type offering `3` for sure
while the other offers `5` for sure) exists, for any prior. -/
theorem exercise_246_2_b_no_separating {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ)
    (h : IsSigMixEq (ptPrior q) ptU x y ν) :
    ¬ ((x tl true = 1 ∧ x tr true = 0) ∨ (x tl true = 0 ∧ x tr true = 1)) := by
  rcases ((pt_iff hq0 hq1 x y ν).mp h).2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> linarith

/-! ### Exercise 246.2 (c): the D1 criterion -/

/-- Type `t`'s payoff from the message `m` when player 2 answers with `true` with probability
`a`. -/
def devU (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (t : exTypes 0) (m : Bool) (a : ℝ) : ℝ :=
  a * u 0 t m true + (1 - a) * u 0 t m false

/-- Type `t`'s equilibrium payoff. -/
def eqU (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (t : exTypes 0) : ℝ :=
  x t true * sigU u y t true + x t false * sigU u y t false

/-- The D1 elimination of type `t` at the message `m` (Cho and Kreps; for two types, Banks and
Sobel's universal divinity): every response of player 2 (probability `a` of `true`) that makes
`m` weakly profitable for `t` makes it strictly profitable for the other type `t'`, and some
response makes it strictly profitable for `t'`. -/
def D1Elim (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (m : Bool) (t t' : exTypes 0) : Prop :=
  t ≠ t' ∧ (∀ a, 0 ≤ a → a ≤ 1 → eqU u x y t ≤ devU u t m a → eqU u x y t' < devU u t' m a) ∧
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ eqU u x y t' < devU u t' m a

/-- **The D1 criterion** (a refinement of sequential equilibrium for signaling games): after a
message sent by no type, player 2's belief gives probability zero to every type eliminated by
`D1Elim`. -/
def PassesD1 (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) : Prop :=
  ∀ m, x tl m = 0 → x tr m = 0 → ∀ t t', D1Elim u x y m t t' → ν m t = 0

/-- **Exercise 246.2 (c)** (O&R, p. 246). The D1 criterion (Cho–Kreps; Banks–Sobel's divinity,
the reference of the exercise) rules out every equilibrium in which both types offer `5`: after
the unused offer `3` the negligent type would gain only if `3` were accepted with probability at
least `3/4`, the non-negligent type for every probability above `1/3`, so player 2 must believe
that the offer `3` comes from the non-negligent type; but all these equilibria have
`µ(neg | 3) ≥ 3/5`. On the other hand, for every prior `q` some sequential equilibrium in which
both types offer `3` passes the criterion (accepted offers if `q ≤ 3/5`, rejected offers if
`q > 3/5`). -/
theorem exercise_246_2_c {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ x y ν, SigProb x y ν →
      PT5 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) →
        ¬ PassesD1 ptU x y ν) ∧
    ∃ x y ν, SigProb x y ν ∧
      PT3 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∧
      IsSeqEquilibrium (assocForm (ptGame hq0 hq1)) (assoc_finite (ptGame hq0 hq1) sigForm_finite)
        (assoc_h0 (ptGame hq0 hq1)) (assocPayoff (ptGame hq0 hq1))
        (assocProfile (ptGame hq0 hq1) (sigMix x y))
        (prodBelief (ptGame hq0 hq1) (sigBel (ptPrior q) ν)) ∧
      PassesD1 ptU x y ν := by
  refine ⟨fun x y ν hp hT hD1 => ?_, ?_⟩
  · obtain ⟨hx0, hx1, hy0, hy1, -, -⟩ := hp
    obtain ⟨hn, hg, ha5, -, hv3, -, -⟩ := hT
    have e1 : x tl false = 1 := by linarith [hx1 tl]
    have e2 : x tr false = 1 := by linarith [hx1 tr]
    have e4 : y false false = 0 := by linarith [hy1 false]
    have hEq : ∀ t, eqU ptU x y t = -5 := by
      intro t
      rcases ex0_cases t with rfl | rfl <;>
        simp only [eqU, sigU, hn, hg, e1, e2, ha5, e4, ptU_n5, ptU_g5, ↓reduceIte,
          Bool.false_eq_true] <;> ring
    have hel : D1Elim ptU x y true tr tl := by
      refine ⟨by decide, fun a _ _ h => ?_, 1, by norm_num, le_rfl, ?_⟩
      · rw [hEq] at h ⊢
        simp only [devU, ptU_n3, ptU_g3, ↓reduceIte, Bool.false_eq_true] at h ⊢
        linarith
      · rw [hEq]
        simp only [devU, ptU_n3, ↓reduceIte, Bool.false_eq_true]
        norm_num
    have := hD1 true hn hg tr tl hel
    linarith
  · rcases le_or_gt q (3 / 5) with hq | hq
    · -- `3` accepted
      have hp : SigProb (bqPool true) (bqResp 1 1) (bqBel q q) :=
        bq_sigProb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0.le hq1.le
          hq0.le hq1.le
      have hT : PT3 q (bqPool true tl true) (bqPool true tr true) (bqResp 1 1 true true)
          (bqResp 1 1 false true) (bqBel q q true tr) (bqBel q q false tr) := by
        refine ⟨rfl, rfl, rfl, fun _ => rfl, ?_⟩
        rcases lt_or_eq_of_le hq with hq | hq
        · exact Or.inl ⟨hq, rfl⟩
        · refine Or.inr (Or.inl ⟨hq, ?_⟩)
          norm_num [bqResp]
      refine ⟨_, _, _, hp, hT, ((exercise_246_2_b hq0 hq1).2 _ _ _ hp (Or.inr (Or.inl hT))).2,
        fun m hl _ t t' hD => ?_⟩
      cases m
      · exfalso
        obtain ⟨-, -, a, ha0, ha1, hlt⟩ := hD
        have hEq : ∀ t, eqU ptU (bqPool true) (bqResp 1 1) t = -3 := by
          intro t
          rcases ex0_cases t with rfl | rfl <;>
            norm_num [eqU, sigU, bqPool, bqResp, ptU_n3, ptU_g3]
        rw [hEq] at hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [devU, ptU_n5, ptU_g5, ↓reduceIte, Bool.false_eq_true] at hlt <;> linarith
      · norm_num [bqPool] at hl
    · -- both offers rejected
      have hp : SigProb (bqPool true) (bqResp 0 0) (bqBel q 1) :=
        bq_sigProb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0.le hq1.le
          (by norm_num) (by norm_num)
      have hT : PT3 q (bqPool true tl true) (bqPool true tr true) (bqResp 0 0 true true)
          (bqResp 0 0 false true) (bqBel q 1 true tr) (bqBel q 1 false tr) := by
        refine ⟨rfl, rfl, rfl, fun h => ?_, Or.inr (Or.inr ⟨hq, rfl, rfl⟩)⟩
        norm_num [bqBel, tr_val] at h
      refine ⟨_, _, _, hp, hT, ((exercise_246_2_b hq0 hq1).2 _ _ _ hp (Or.inr (Or.inl hT))).2,
        fun m hl _ t t' hD => ?_⟩
      cases m
      · exfalso
        obtain ⟨hne, hsub, -⟩ := hD
        have hEq : eqU ptU (bqPool true) (bqResp 0 0) tl = -6 ∧
            eqU ptU (bqPool true) (bqResp 0 0) tr = -11 := by
          constructor <;> norm_num [eqU, sigU, bqPool, bqResp, ptU_n3, ptU_g3]
        rcases ex0_cases t with rfl | rfl <;> rcases ex0_cases t' with rfl | rfl
        · exact hne rfl
        · have := hsub 0 le_rfl zero_le_one (by
            rw [hEq.1]
            simp only [devU, ptU_n5, ↓reduceIte, Bool.false_eq_true]
            norm_num)
          rw [hEq.2] at this
          simp only [devU, ptU_g5, ↓reduceIte, Bool.false_eq_true] at this
          norm_num at this
        · have := hsub 0 le_rfl zero_le_one (by
            rw [hEq.2]
            simp only [devU, ptU_g5, ↓reduceIte, Bool.false_eq_true]
            norm_num)
          rw [hEq.1] at this
          simp only [devU, ptU_n5, ↓reduceIte, Bool.false_eq_true] at this
          norm_num at this
        · exact hne rfl
      · norm_num [bqPool] at hl

/-- Against the belief "non-negligent", player 2 accepts every offer. -/
theorem pt_accept_mem (m : Bool) :
    (fun _ => true) ∈ (toMWG13 ptU).eqResponses Set.univ m := by
  refine ⟨ptB tl, ⟨(ptB_isBeliefOn tl).1, (ptB_isBeliefOn tl).2.1, fun _ _ => Set.mem_univ _⟩,
    fun j r => ?_⟩
  cases j
  have hsum : ∀ s' : (j : Unit) → Bool,
      ((toMWG13 ptU).responseGame m (ptB tl)).payoff () s' = ptU 1 tl m (s' ()) := by
    intro s'
    simp [SignalingGame.responseGame, toMWG13, ptB]
  rw [hsum, hsum, update_self]
  cases m <;> cases r <;> norm_num [ptU_2n3, ptU_2n5]

/-- **Exercise 246.2 (c)**: MWG's intuitive criterion (13.AA.4) is not enough. The pure
equilibrium in which both types offer `5`, `5` is accepted, `3` is rejected and player 2
believes that an offer of `3` comes from the negligent type is a PBE of O&R (and of MWG's
signaling game, for every prior) whose beliefs are reasonable relative to `Θ**` (neither type is
equilibrium dominated at `3`: an accepted `3` beats the equilibrium payoff `−5`), so it passes
the intuitive criterion, although it fails D1 (`exercise_246_2_c`). -/
theorem exercise_246_2_c_ic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsPBE (ptGame hq0 hq1) sigForm_finite (sigPure (fun _ => false) (fun m => !m))
        (sigBel (ptPrior q) (bqBel 1 q)) ∧
      ¬ (toMWG13 ptU).ViolatesIC ((toMWG13 ptU).eqPayoff (fun _ => false) (fun m _ => !m)) ∧
      ¬ PassesD1 ptU (bqPool false) (bqResp 0 1) (bqBel 1 q) := by
  have hmix : sigMix (bqPool false) (bqResp 0 1) = sigPure (fun _ => false) (fun m => !m) := by
    rw [← sigMix_pure]
    congr 1
    funext m r
    cases m <;> cases r <;> norm_num [bqResp]
  have hp : SigProb (bqPool false) (bqResp 0 1) (bqBel 1 q) :=
    bq_sigProb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hq0.le hq1.le
  have hT : PT5 q (bqPool false tl true) (bqPool false tr true) (bqResp 0 1 true true)
      (bqResp 0 1 false true) (bqBel 1 q true tr) (bqBel 1 q false tr) := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩ <;> norm_num [bqBel, bqResp, tr_val]
  have hP : IsPBE (ptGame hq0 hq1) sigForm_finite (sigPure (fun _ => false) (fun m => !m))
      (sigBel (ptPrior q) (bqBel 1 q)) := by
    rw [← hmix]
    exact ((exercise_246_2_b hq0 hq1).2 _ _ _ hp (Or.inl hT)).1
  refine ⟨hP, SignalingGame.passesIC_of_reasonable
    ((sig_isPBE_iff (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU _ _ _).mp hP) ?_,
    (exercise_246_2_c hq0 hq1).1 _ _ _ hp hT⟩
  intro a _ θ _
  change ¬ (toMWG13 ptU).EqDominated _ a θ
  intro h
  have := h _ (pt_accept_mem a)
  simp only [SignalingGame.eqPayoff, toMWG13, Bool.not_false] at this
  rcases ex0_cases θ with rfl | rfl <;> cases a <;>
    norm_num [ptU_n3, ptU_n5, ptU_g3, ptU_g5] at this

end OR.PerfectBayesian
