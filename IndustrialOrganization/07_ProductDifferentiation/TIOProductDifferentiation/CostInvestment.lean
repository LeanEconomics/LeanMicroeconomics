/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LinearCity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The linear city: unequal costs and cost-reducing investment (Exercise 7.2)

Tirole, *The Theory of Industrial Organization*, §7.1.1.2, Exercise 7.2**, p. 282, and its
Answer, p. 301.

Linear transport costs, firms at the two extremes of the city, constant marginal costs `c₁`,
`c₂` with `|c₁ − c₂| < 3t` (the costs "do not differ too much"). The price game is the
covered-market game of `TIOProductDifferentiation.LinearCity` (`linProfit₁`, `linProfit₂`),
with firm `i`'s own cost `cᵢ`.

* `ci_lcg_br_char`: the full best-response correspondence of the generic covered-market game.
* `exercise_7_2_i_reaction`: demands `Dᵢ = (pⱼ − pᵢ + t)/2t` and the reaction functions
  `Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2` (global best responses).
* `exercise_7_2_i`: the unique Nash equilibrium `pᵢ = t + (2cᵢ + cⱼ)/3`, positive market
  shares, and the reduced-form profits `Πⁱ = (t + (cⱼ − cᵢ)/3)²/2t`.
* `exercise_7_2_ii`: `∂²Πⁱ/∂cᵢ∂cⱼ = −1/9t < 0`.
* `exercise_7_2_iii`: in the first-stage investment game the derivative of firm `i`'s
  objective splits, by the envelope theorem, into the direct effect `−Dᵢ < 0` and the
  strategic effect `(pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t > 0`, `∂pⱼ/∂cᵢ = 1/3`.

The Answer on p. 301 agrees with all of these; its part (ii) is only the hint "This is
straightforward".
-/

namespace TIO.ProductDifferentiation

open TIO.ShortRunPriceCompetition

/-! ### Exercise 7.2: unequal marginal costs (p. 282; Answer p. 301) -/

/-- Exercise 7.2: firm `i`'s Nash price `pᵢ(cᵢ, cⱼ) = t + (2cᵢ + cⱼ)/3`. -/
noncomputable def ex72Price (t cᵢ cⱼ : ℝ) : ℝ := t + (2 * cᵢ + cⱼ) / 3

/-- Exercise 7.2: firm `i`'s reduced-form profit `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/2t`. -/
noncomputable def ex72Profit (t cᵢ cⱼ : ℝ) : ℝ := (t + (cⱼ - cᵢ) / 3) ^ 2 / (2 * t)

/-- Exercise 7.2: firm `i`'s reaction function `Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2`. -/
noncomputable def ex72Reaction (t cᵢ pⱼ : ℝ) : ℝ := (pⱼ + t + cᵢ) / 2

/-- Best responses in the generic covered-market game: with `u = q + K − c`, a best response
`p` satisfies `p ≥ q + K` (sells nothing) if `u ≤ 0`, `p = (q + K + c)/2` if `0 < u ≤ 4T`, and
`p = q + K − 2T` if `u > 4T`. -/
theorem ci_lcg_br_char {T K c q p : ℝ} (hT : 0 < T)
    (hbr : ∀ x, lcgProfit T K c x q ≤ lcgProfit T K c p q) :
    (q + K - c ≤ 0 → q + K ≤ p) ∧ (0 < q + K - c → q + K - c ≤ 4 * T → p = (q + K + c) / 2) ∧
      (4 * T < q + K - c → p = q + K - 2 * T) := by
  refine ⟨fun hu => ?_, fun hu h4 => ?_, fun h4 => ?_⟩
  · by_contra hlt
    push Not at hlt
    have h0 := hbr c
    rw [lcg_at_cost] at h0
    have hD : 0 < clamp01 ((q + K - p) / (2 * T)) :=
      clamp01_pos (div_pos (by linarith) (by positivity))
    have : lcgProfit T K c p q < 0 := by
      unfold lcgProfit; exact mul_neg_of_neg_of_pos (by linarith) hD
    linarith
  · by_contra hne
    have := (lcg_br_interior hT hu.le h4).2.2 hu p hne
    linarith [hbr ((q + K + c) / 2)]
  · by_contra hne
    have := (lcg_br_high hT h4).2 p hne
    linarith [hbr (q + K - 2 * T)]

theorem ci_linProfit_lcg {t : ℝ} (ht : 0 < t) (c : ℝ) :
    linProfit₁ t c = lcgProfit t t c ∧ linProfit₂ t c = lcgProfit t t c :=
  ⟨by rw [lc_linProfit₁_eq, lc_quadProfit₁_zero ht],
    by rw [lc_linProfit₂_eq, lc_quadProfit₂_zero ht]⟩

/-- **Exercise 7.2 (i), demands and reaction functions** (Tirole, p. 282; Answer, p. 301).
Linear costs, firms at the extremes, marginal costs `c₁`, `c₂`. As long as `|p₁ − p₂| ≤ t` the
demand is `Dᵢ = (pⱼ − pᵢ + t)/2t` and the profit `(pᵢ − cᵢ)Dᵢ`; the reaction function
`Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2` is a global best response in the covered-market game whenever
`cᵢ − t ≤ pⱼ ≤ cᵢ + 3t`, the unique one when `pⱼ > cᵢ − t`. -/
theorem exercise_7_2_i_reaction {t : ℝ} (ht : 0 < t) (c₁ c₂ : ℝ) :
    (∀ p₁ p₂, |p₁ - p₂| ≤ t →
      linProfit₁ t c₁ p₁ p₂ = (p₁ - c₁) * (p₂ - p₁ + t) / (2 * t) ∧
        linProfit₂ t c₂ p₂ p₁ = (p₂ - c₂) * (p₁ - p₂ + t) / (2 * t)) ∧
      (∀ q, c₁ - t ≤ q → q ≤ c₁ + 3 * t → ∀ p,
        linProfit₁ t c₁ p q ≤ linProfit₁ t c₁ (ex72Reaction t c₁ q) q ∧
          (c₁ - t < q → p ≠ ex72Reaction t c₁ q →
            linProfit₁ t c₁ p q < linProfit₁ t c₁ (ex72Reaction t c₁ q) q)) ∧
      (∀ q, c₂ - t ≤ q → q ≤ c₂ + 3 * t → ∀ p,
        linProfit₂ t c₂ p q ≤ linProfit₂ t c₂ (ex72Reaction t c₂ q) q ∧
          (c₂ - t < q → p ≠ ex72Reaction t c₂ q →
            linProfit₂ t c₂ p q < linProfit₂ t c₂ (ex72Reaction t c₂ q) q)) := by
  obtain ⟨e₁, -⟩ := ci_linProfit_lcg ht c₁
  obtain ⟨-, e₂⟩ := ci_linProfit_lcg ht c₂
  refine ⟨fun p₁ p₂ h => ?_, fun q h1 h2 p => ?_, fun q h1 h2 p => ?_⟩
  · have h' := (abs_le.1 h)
    have h'' : |p₂ - p₁| ≤ t := by rw [abs_sub_comm]; exact h
    exact ⟨((claim_7_1_b (c := c₁) ht).1 p₁ p₂ h).2.2.1,
      ((claim_7_1_b (c := c₂) ht).1 p₂ p₁ h'').2.2.2⟩
  · rw [e₁]
    have hbr := lcg_br_interior (K := t) (c := c₁) (q := q) ht (by linarith) (by linarith)
    rw [show (q + t + c₁) / 2 = ex72Reaction t c₁ q from rfl] at hbr
    exact ⟨hbr.2.1 p, fun hq hne => hbr.2.2 (by linarith) p hne⟩
  · rw [e₂]
    have hbr := lcg_br_interior (K := t) (c := c₂) (q := q) ht (by linarith) (by linarith)
    rw [show (q + t + c₂) / 2 = ex72Reaction t c₂ q from rfl] at hbr
    exact ⟨hbr.2.1 p, fun hq hne => hbr.2.2 (by linarith) p hne⟩

/-- **Exercise 7.2 (i)** (Tirole, p. 282; Answer, p. 301). Linear costs, firms at the extremes,
marginal costs with `|c₁ − c₂| < 3t` ("they do not differ too much"): the covered-market price
game has the unique Nash equilibrium `pᵢ(cᵢ, cⱼ) = t + (2cᵢ + cⱼ)/3`, the fixed point
`pᵢ = Rᵢ(Rⱼ(pᵢ))`; each firm has a positive market share `(t + (cⱼ − cᵢ)/3)/2t ∈ (0, 1)`, and
the reduced-form profits are `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/2t`. -/
theorem exercise_7_2_i {t c₁ c₂ : ℝ} (ht : 0 < t) (hc : |c₁ - c₂| < 3 * t) :
    (∀ p₁ p₂, IsNashPair (linProfit₁ t c₁) (linProfit₂ t c₂) p₁ p₂ ↔
      p₁ = ex72Price t c₁ c₂ ∧ p₂ = ex72Price t c₂ c₁) ∧
      ex72Price t c₁ c₂ = ex72Reaction t c₁ (ex72Reaction t c₂ (ex72Price t c₁ c₂)) ∧
      ex72Price t c₂ c₁ = ex72Reaction t c₂ (ex72Reaction t c₁ (ex72Price t c₂ c₁)) ∧
      0 < (ex72Price t c₂ c₁ - ex72Price t c₁ c₂ + t) / (2 * t) ∧
      (ex72Price t c₂ c₁ - ex72Price t c₁ c₂ + t) / (2 * t) < 1 ∧
      linProfit₁ t c₁ (ex72Price t c₁ c₂) (ex72Price t c₂ c₁) = ex72Profit t c₁ c₂ ∧
      linProfit₂ t c₂ (ex72Price t c₂ c₁) (ex72Price t c₁ c₂) = ex72Profit t c₂ c₁ := by
  obtain ⟨e₁, -⟩ := ci_linProfit_lcg ht c₁
  obtain ⟨-, e₂⟩ := ci_linProfit_lcg ht c₂
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hd : 0 < 2 * t := by linarith
  refine ⟨fun p₁ p₂ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁, e₂]
    simp only [ex72Price]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨A1, A2, A3⟩ := ci_lcg_br_char ht h1
      obtain ⟨B1, B2, B3⟩ := ci_lcg_br_char ht h2
      rcases le_or_gt (p₂ + t - c₁) 0 with u | u
      · have a1 := A1 u
        rcases le_or_gt (p₁ + t - c₂) 0 with v | v
        · exfalso; linarith [B1 v]
        rcases le_or_gt (p₁ + t - c₂) (4 * t) with w | w
        · exfalso; linarith [B2 v w]
        · exfalso; linarith [B3 w]
      rcases le_or_gt (p₂ + t - c₁) (4 * t) with u' | u'
      · have a2 := A2 u u'
        rcases le_or_gt (p₁ + t - c₂) 0 with v | v
        · exfalso; linarith [B1 v]
        rcases le_or_gt (p₁ + t - c₂) (4 * t) with w | w
        · have b2 := B2 v w
          constructor <;> linarith
        · exfalso; linarith [B3 w]
      · have a3 := A3 u'
        rcases le_or_gt (p₁ + t - c₂) 0 with v | v
        · exfalso; linarith [B1 v]
        rcases le_or_gt (p₁ + t - c₂) (4 * t) with w | w
        · exfalso; linarith [B2 v w]
        · exfalso; linarith [B3 w]
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have h := (lcg_br_interior (K := t) (c := c₁) (q := t + (2 * c₂ + c₁) / 3) ht
          (by linarith) (by linarith)).2.1 x
        rwa [show (t + (2 * c₂ + c₁) / 3 + t + c₁) / 2 = t + (2 * c₁ + c₂) / 3 by ring] at h
      · have h := (lcg_br_interior (K := t) (c := c₂) (q := t + (2 * c₁ + c₂) / 3) ht
          (by linarith) (by linarith)).2.1 x
        rwa [show (t + (2 * c₁ + c₂) / 3 + t + c₂) / 2 = t + (2 * c₂ + c₁) / 3 by ring] at h
  · unfold ex72Price ex72Reaction; ring
  · unfold ex72Price ex72Reaction; ring
  · unfold ex72Price; exact div_pos (by linarith) hd
  · unfold ex72Price; rw [div_lt_one hd]; linarith
  · rw [e₁, lcg_mid ht (by unfold ex72Price; linarith) (by unfold ex72Price; linarith)]
    unfold ex72Price ex72Profit; field_simp; ring
  · rw [e₂, lcg_mid ht (by unfold ex72Price; linarith) (by unfold ex72Price; linarith)]
    unfold ex72Price ex72Profit; field_simp; ring

/-- **Exercise 7.2 (ii)** (Tirole, p. 282; the Answer, p. 301, says only "This is
straightforward"). `∂Πⁱ/∂cⱼ = (t + (cⱼ − cᵢ)/3)/3t` and `∂Πⁱ/∂cᵢ = −(t + (cⱼ − cᵢ)/3)/3t`, and
the cross partial, in either order, is `∂²Πⁱ/∂cᵢ∂cⱼ = −1/9t < 0`. -/
theorem exercise_7_2_ii {t : ℝ} (ht : 0 < t) :
    (∀ cᵢ cⱼ, HasDerivAt (fun x => ex72Profit t cᵢ x) ((t + (cⱼ - cᵢ) / 3) / (3 * t)) cⱼ) ∧
      (∀ cᵢ cⱼ, HasDerivAt (fun x => ex72Profit t x cⱼ) (-((t + (cⱼ - cᵢ) / 3) / (3 * t))) cᵢ) ∧
      (∀ cᵢ cⱼ, HasDerivAt (fun x => (t + (cⱼ - x) / 3) / (3 * t)) (-1 / (9 * t)) cᵢ) ∧
      (∀ cᵢ cⱼ, HasDerivAt (fun y => -((t + (y - cᵢ) / 3) / (3 * t))) (-1 / (9 * t)) cⱼ) ∧
      -1 / (9 * t) < 0 := by
  have ht' : t ≠ 0 := ht.ne'
  refine ⟨fun cᵢ cⱼ => ?_, fun cᵢ cⱼ => ?_, fun cᵢ cⱼ => ?_, fun cᵢ cⱼ => ?_,
    div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  · have h := (((((hasDerivAt_id' cⱼ).sub_const cᵢ).div_const 3).const_add t).pow 2).div_const
      (2 * t)
    unfold ex72Profit
    convert h using 1
    push_cast
    field_simp
  · have h := (((((hasDerivAt_const cᵢ cⱼ).sub (hasDerivAt_id' cᵢ)).div_const 3).const_add
      t).pow 2).div_const (2 * t)
    unfold ex72Profit
    convert h using 1
    simp only [Pi.sub_apply]
    push_cast
    field_simp
    ring
  · have h := ((((hasDerivAt_const cᵢ cⱼ).sub (hasDerivAt_id' cᵢ)).div_const 3).const_add
      t).div_const (3 * t)
    convert h using 1
    field_simp
    ring
  · have h := (((((hasDerivAt_id' cⱼ).sub_const cᵢ).div_const 3).const_add t).div_const
      (3 * t)).neg
    convert h using 1
    field_simp
    ring

/-- **Exercise 7.2 (iii)** (Tirole, p. 282; Answer, p. 301). First stage: firm `i` chooses its
marginal cost `cᵢ` at investment cost `φ(cᵢ)`, maximising
`[pᵢ(cᵢ, cⱼ) − cᵢ][pⱼ(cᵢ, cⱼ) − pᵢ(cᵢ, cⱼ) + t]/2t − φ(cᵢ)`, which is the reduced form
`Πⁱ(cᵢ, cⱼ) − φ(cᵢ)` (and, for `|cᵢ − cⱼ| < 3t`, the stage-2 equilibrium profit,
`exercise_7_2_i`). By the envelope theorem the derivative through `pᵢ` vanishes
(`∂/∂pᵢ = 0` at `pᵢ`), with `∂pᵢ/∂cᵢ = 2/3` and `∂pⱼ/∂cᵢ = 1/3`; the derivative in `cᵢ` is
`0·(2/3) + (−Dᵢ) + (pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t − φ'(cᵢ)`: the direct effect `−Dᵢ < 0` and the
strategic effect `(pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t > 0`, as in the location game. The decomposition holds
for any `φ` differentiable at `cᵢ`; Tirole's `φ' < 0`, `φ'' > 0` are not needed for it. -/
theorem exercise_7_2_iii {t : ℝ} (ht : 0 < t) (φ : ℝ → ℝ) {φ' cᵢ cⱼ : ℝ}
    (hφ : HasDerivAt φ φ' cᵢ) :
    HasDerivAt (fun p => (p - cᵢ) * (ex72Price t cⱼ cᵢ - p + t) / (2 * t)) 0
        (ex72Price t cᵢ cⱼ) ∧
      HasDerivAt (fun x => ex72Price t x cⱼ) (2 / 3) cᵢ ∧
      HasDerivAt (fun x => ex72Price t cⱼ x) (1 / 3) cᵢ ∧
      (∀ x, (ex72Price t x cⱼ - x) * (ex72Price t cⱼ x - ex72Price t x cⱼ + t) / (2 * t) =
        ex72Profit t x cⱼ) ∧
      HasDerivAt (fun x => (ex72Price t x cⱼ - x) *
          (ex72Price t cⱼ x - ex72Price t x cⱼ + t) / (2 * t) - φ x)
        (0 * (2 / 3) + -((ex72Price t cⱼ cᵢ - ex72Price t cᵢ cⱼ + t) / (2 * t)) +
          (ex72Price t cᵢ cⱼ - cᵢ) * (1 / 3) / (2 * t) - φ') cᵢ ∧
      (|cᵢ - cⱼ| < 3 * t →
        -((ex72Price t cⱼ cᵢ - ex72Price t cᵢ cⱼ + t) / (2 * t)) < 0 ∧
          0 < (ex72Price t cᵢ cⱼ - cᵢ) * (1 / 3) / (2 * t)) := by
  have ht' : t ≠ 0 := ht.ne'
  have hid : ∀ x, (ex72Price t x cⱼ - x) * (ex72Price t cⱼ x - ex72Price t x cⱼ + t) /
      (2 * t) = ex72Profit t x cⱼ := fun x => by
    unfold ex72Price ex72Profit; field_simp; ring
  refine ⟨?_, ?_, ?_, hid, ?_, fun hc => ?_⟩
  · have h := (((hasDerivAt_id' (ex72Price t cᵢ cⱼ)).sub_const cᵢ).mul
      (((hasDerivAt_const (ex72Price t cᵢ cⱼ) (ex72Price t cⱼ cᵢ)).sub
        (hasDerivAt_id' (ex72Price t cᵢ cⱼ))).add_const t)).div_const (2 * t)
    convert h using 1
    simp only [Pi.sub_apply]
    unfold ex72Price
    field_simp
    ring
  · have h := (((hasDerivAt_id' cᵢ).const_mul 2).add_const cⱼ).div_const 3 |>.const_add t
    unfold ex72Price
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' cᵢ).const_add (2 * cⱼ)).div_const 3 |>.const_add t
    unfold ex72Price
    convert h using 1
  · have h := ((exercise_7_2_ii ht).2.1 cᵢ cⱼ).sub hφ
    simp only [hid]
    convert h using 1
    unfold ex72Price; field_simp; ring
  · obtain ⟨h1, h2⟩ := abs_lt.1 hc
    unfold ex72Price
    refine ⟨neg_neg_of_pos (div_pos (by linarith) (by positivity)), ?_⟩
    exact div_pos (mul_pos (by linarith) (by norm_num)) (by positivity)

end TIO.ProductDifferentiation
