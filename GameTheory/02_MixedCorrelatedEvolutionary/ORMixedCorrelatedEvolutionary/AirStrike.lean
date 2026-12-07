/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.FiniteExamples

/-!
# Exercise 36.2: Air strike

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, Exercise 36.2 (p. 36).

Army A attacks one of three targets with values `v₁ > v₂ > v₃ > 0` (here `v 0 > v 1 > v 2 > 0`),
army B defends one; A's payoff is the value of the attacked target if it is undefended and `0`
otherwise, B's payoff is the negative (`airStrike v`, strictly competitive:
`exercise_36_2_strictlyCompetitive`). The book prints no answer. With
`θ = v₁v₂/(v₁ + v₂)` there are three regimes:

* `v₃ < θ` (`exercise_36_2_a`): the unique equilibrium has A attacking targets 1 and 2 with
  probabilities `(v₂, v₁)/(v₁ + v₂)` and B defending them with probabilities
  `(v₁, v₂)/(v₁ + v₂)`; target 3 is neither attacked nor defended. The value is `θ`.
* `v₃ > θ` (`exercise_36_2_b`): the unique equilibrium has A attacking target `k` with
  probability proportional to `1/vₖ` and B defending it with probability `1 - V/vₖ`, where
  `V = 2/(1/v₁ + 1/v₂ + 1/v₃)` is the value.
* `v₃ = θ` (`exercise_36_2_c`): B's equilibrium strategy is unique, `(v₁, v₂, 0)/(v₁ + v₂)`, and
  A's equilibrium strategies are all `p` with `p₁v₁ = p₂v₂ ≥ p₃v₃` (a segment). The value is `θ`.

The proofs use the guarantee form of Proposition 22.2 for the mixed extension
(`isMixedNE_payoffTable_zeroSum_iff`): `(p, q)` is an equilibrium iff `p` guarantees A the
value against every defended target and `q` holds A to the value against every attacked target.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-- A's payoff in the air strike game: `vᵢ` if target `i` is attacked and target `j ≠ i` is
defended, `0` if the attacked target is defended. -/
def airStrikeU (v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 0 else v i

/-- **Exercise 36.2** (O&R, p. 36), the game: player 1 (army A) chooses the target attacked,
player 2 (army B) the target defended; A's payoff is the expected damage, B's its negative. -/
def airStrike (v : Fin 3 → ℝ) : NormalForm (Fin 2) fun _ => Fin 3 :=
  payoffTable (airStrikeU v) fun i j => -airStrikeU v i j

/-- **Exercise 36.2** (O&R, p. 36). The air strike game is strictly competitive. -/
theorem exercise_36_2_strictlyCompetitive (v : Fin 3 → ℝ) :
    (StrategicGame.ofPayoff (airStrike v)).IsStrictlyCompetitive :=
  StrategicGame.isStrictlyCompetitive_of_isPayoffRep
    (StrategicGame.ofPayoff_isPayoffRep (airStrike v)) fun a => by
      simp [airStrike, payoffTable]

/-- A's expected damage from `p` when B defends target `b`: `Σ_a pₐvₐ - p_b v_b`. -/
theorem airStrike_col (v p : Fin 3 → ℝ) (b : Fin 3) :
    ∑ a, p a * airStrikeU v a b = p 0 * v 0 + p 1 * v 1 + p 2 * v 2 - p b * v b := by
  fin_cases b <;> simp [Fin.sum_univ_three, airStrikeU] <;> ring

/-- A's expected damage from attacking target `a` when B defends with `q`: `vₐ(1 - qₐ)`. -/
theorem airStrike_row (v : Fin 3 → ℝ) (q : MixedStrategy (Fin 3)) (a : Fin 3) :
    ∑ b, q.1 b * airStrikeU v a b = v a * (1 - q.1 a) := by
  have hq := q.2.2
  rw [Fin.sum_univ_three] at hq
  fin_cases a
  · simp [Fin.sum_univ_three, airStrikeU]
    linear_combination (v 0) * hq
  · simp [Fin.sum_univ_three, airStrikeU]
    linear_combination (v 1) * hq
  · simp [Fin.sum_univ_three, airStrikeU]
    linear_combination (v 2) * hq

/-- Guarantee form of the equilibrium condition in the air strike game: given strategies `p*`,
`q*` guaranteeing `V`, `(p, q)` is a mixed strategy Nash equilibrium iff A's damage from `p` is
at least `V` whichever target is defended and A's damage from every target against `q` is at
most `V`. -/
theorem airStrike_isMixedNE_iff (v : Fin 3 → ℝ) {V : ℝ} (ps qs : MixedStrategy (Fin 3))
    (hps : ∀ b, V ≤ ps.1 0 * v 0 + ps.1 1 * v 1 + ps.1 2 * v 2 - ps.1 b * v b)
    (hqs : ∀ a, v a * (1 - qs.1 a) ≤ V) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔
      (∀ b, V ≤ (α 0).1 0 * v 0 + (α 0).1 1 * v 1 + (α 0).1 2 * v 2 - (α 0).1 b * v b) ∧
        ∀ a, v a * (1 - (α 1).1 a) ≤ V := by
  rw [airStrike, isMixedNE_payoffTable_zeroSum_iff _ _ (fun _ _ => rfl) ps qs
    (fun b => (airStrike_col v ps.1 b).symm ▸ hps b)
    (fun a => (airStrike_row v qs a).symm ▸ hqs a)]
  simp only [airStrike_col, airStrike_row]

/-- In every mixed strategy Nash equilibrium of the air strike game A's expected damage is the
value `V` guaranteed by `p*`, `q*`. -/
theorem airStrike_value (v : Fin 3 → ℝ) {V : ℝ} (ps qs : MixedStrategy (Fin 3))
    (hps : ∀ b, V ≤ ps.1 0 * v 0 + ps.1 1 * v 1 + ps.1 2 * v 2 - ps.1 b * v b)
    (hqs : ∀ a, v a * (1 - qs.1 a) ≤ V) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = V :=
  expectedPayoff_of_isMixedNE_zeroSum _ _ (fun _ _ => rfl) ps qs
    (fun b => (airStrike_col v ps.1 b).symm ▸ hps b)
    (fun a => (airStrike_row v qs a).symm ▸ hqs a) h

/-! ### The arithmetic of the three regimes -/

/-- B's side when `v₃ ≤ θ` (`θ (v₁ + v₂) = v₁v₂`): `q` holds A to at most `θ` on every target
iff `q = (v₁, v₂, 0)/(v₁ + v₂)`. -/
theorem airStrike_low_q {v0 v1 v2 t q0 q1 q2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (ht : t * (v0 + v1) = v0 * v1) (hv2 : v2 ≤ t) (hq2 : 0 ≤ q2) (hq : q0 + q1 + q2 = 1) :
    (v0 * (1 - q0) ≤ t ∧ v1 * (1 - q1) ≤ t ∧ v2 * (1 - q2) ≤ t) ↔
      q0 = v0 / (v0 + v1) ∧ q1 = v1 / (v0 + v1) ∧ q2 = 0 := by
  have hs : 0 < v0 + v1 := by linarith
  rw [eq_div_iff hs.ne', eq_div_iff hs.ne']
  constructor
  · rintro ⟨a0, a1, -⟩
    have b0 : v0 ≤ q0 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right a0 hs.le]
    have b1 : v1 ≤ q1 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right a1 hs.le]
    have c : 1 ≤ q0 + q1 := by nlinarith
    have e2 : q2 = 0 := by linarith
    have e1 : q1 = 1 - q0 := by linarith
    rw [e1] at b1
    exact ⟨by linarith, by rw [e1]; linarith, e2⟩
  · rintro ⟨e0, e1, e2⟩
    have k0 : (v0 * (1 - q0) - t) * (v0 + v1) = 0 := by linear_combination (-v0) * e0 - ht
    have k1 : (v1 * (1 - q1) - t) * (v0 + v1) = 0 := by linear_combination (-v1) * e1 - ht
    have k0' := (mul_eq_zero.mp k0).resolve_right hs.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_right hs.ne'
    refine ⟨by linarith, by linarith, ?_⟩
    rw [e2]
    linarith

/-- A's side when `v₃ < θ`: `p` guarantees A at least `θ` whichever target is defended iff
`p = (v₂, v₁, 0)/(v₁ + v₂)`. -/
theorem airStrike_low_p {v0 v1 v2 t p0 p1 p2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (ht : t * (v0 + v1) = v0 * v1) (hv2 : v2 < t) (hp2 : 0 ≤ p2) (hp : p0 + p1 + p2 = 1) :
    (t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p0 * v0 ∧ t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p1 * v1 ∧
        t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p2 * v2) ↔
      p0 = v1 / (v0 + v1) ∧ p1 = v0 / (v0 + v1) ∧ p2 = 0 := by
  have hs : 0 < v0 + v1 := by linarith
  have htpos : 0 < t := by nlinarith [mul_pos h0 h1]
  rw [eq_div_iff hs.ne', eq_div_iff hs.ne']
  constructor
  · rintro ⟨B0, B1, -⟩
    have k : 0 ≤ p2 * ((v0 + v1) * (v2 - t)) := by
      have hpv : (p0 + p1 + p2) * (v0 * v1) = v0 * v1 := by rw [hp, one_mul]
      have hpt : p2 * (t * (v0 + v1)) = p2 * (v0 * v1) := by rw [ht]
      nlinarith [mul_le_mul_of_nonneg_left B0 h0.le, mul_le_mul_of_nonneg_left B1 h1.le]
    have e2 : p2 = 0 := by
      rcases hp2.eq_or_lt with h | h
      · exact h.symm
      · have := mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg hs (by linarith : v2 - t < 0))
        linarith
    rw [e2] at B0 B1 hp
    have c0 : v1 ≤ p0 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right B1 hs.le]
    have c1 : v0 ≤ p1 * (v0 + v1) := by nlinarith [mul_le_mul_of_nonneg_right B0 hs.le]
    have e1 : p1 = 1 - p0 := by linarith
    rw [e1] at c1
    exact ⟨by linarith, by rw [e1]; linarith, e2⟩
  · rintro ⟨e0, e1, e2⟩
    have k0 : (p0 * v0 - t) * (v0 + v1) = 0 := by linear_combination v0 * e0 - ht
    have k1 : (p1 * v1 - t) * (v0 + v1) = 0 := by linear_combination v1 * e1 - ht
    have k0' := (mul_eq_zero.mp k0).resolve_right hs.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_right hs.ne'
    rw [e2]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- A's side when `v₃ = θ`: `p` guarantees A at least `θ` whichever target is defended iff
`p₁v₁ = p₂v₂ ≥ p₃v₃`. -/
theorem airStrike_mid_p {v0 v1 v2 t p0 p1 p2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (ht : t * (v0 + v1) = v0 * v1) (hv2 : v2 = t) (hp : p0 + p1 + p2 = 1) :
    (t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p0 * v0 ∧ t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p1 * v1 ∧
        t ≤ p0 * v0 + p1 * v1 + p2 * v2 - p2 * v2) ↔
      p0 * v0 = p1 * v1 ∧ p2 * v2 ≤ p0 * v0 := by
  have hs : 0 < v0 + v1 := by linarith
  constructor
  · rintro ⟨B0, B1, B2⟩
    have hsum : v0 * (p1 * v1 + p2 * v2 - t) + v1 * (p0 * v0 + p2 * v2 - t) = 0 := by
      linear_combination (v0 * v1) * hp + (p2 * (v0 + v1)) * hv2 - (1 - p2) * ht
    have r0 : 0 ≤ p1 * v1 + p2 * v2 - t := by linarith
    have r1 : 0 ≤ p0 * v0 + p2 * v2 - t := by linarith
    have z0 : p1 * v1 + p2 * v2 - t = 0 := by
      nlinarith [mul_nonneg h0.le r0, mul_nonneg h1.le r1]
    have z1 : p0 * v0 + p2 * v2 - t = 0 := by
      nlinarith [mul_nonneg h0.le r0, mul_nonneg h1.le r1]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e, f⟩
    have k : (p0 * v0 + p2 * v2 - t) * (v0 + v1) = 0 := by
      linear_combination v0 * e + (v0 * v1) * hp + (p2 * (v0 + v1)) * hv2 - (1 - p2) * ht
    have k' := (mul_eq_zero.mp k).resolve_right hs.ne'
    refine ⟨by linarith, by linarith, by linarith⟩

/-- B's side when `v₃ ≥ θ`, with `wₖ = 1/vₖ` and `V(w₁ + w₂ + w₃) = 2`: `q` holds A to at most
`V` on every target iff `qₖ = 1 - Vwₖ` for every `k`. -/
theorem airStrike_high_q {v0 v1 v2 w0 w1 w2 V q0 q1 q2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (h2 : 0 < v2) (hw0 : w0 * v0 = 1) (hw1 : w1 * v1 = 1) (hw2 : w2 * v2 = 1)
    (hV : V * (w0 + w1 + w2) = 2) (hq : q0 + q1 + q2 = 1) :
    (v0 * (1 - q0) ≤ V ∧ v1 * (1 - q1) ≤ V ∧ v2 * (1 - q2) ≤ V) ↔
      q0 = 1 - V * w0 ∧ q1 = 1 - V * w1 ∧ q2 = 1 - V * w2 := by
  have hw0p : 0 < w0 := by nlinarith
  have hw1p : 0 < w1 := by nlinarith
  have hw2p : 0 < w2 := by nlinarith
  constructor
  · rintro ⟨a0, a1, a2⟩
    have b0 : 1 - q0 ≤ V * w0 := by
      have m := mul_le_mul_of_nonneg_left a0 hw0p.le
      have e : w0 * (v0 * (1 - q0)) = 1 - q0 := by linear_combination (1 - q0) * hw0
      linarith
    have b1 : 1 - q1 ≤ V * w1 := by
      have m := mul_le_mul_of_nonneg_left a1 hw1p.le
      have e : w1 * (v1 * (1 - q1)) = 1 - q1 := by linear_combination (1 - q1) * hw1
      linarith
    have b2 : 1 - q2 ≤ V * w2 := by
      have m := mul_le_mul_of_nonneg_left a2 hw2p.le
      have e : w2 * (v2 * (1 - q2)) = 1 - q2 := by linear_combination (1 - q2) * hw2
      linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e0, e1, e2⟩
    rw [e0, e1, e2]
    refine ⟨le_of_eq ?_, le_of_eq ?_, le_of_eq ?_⟩
    · linear_combination V * hw0
    · linear_combination V * hw1
    · linear_combination V * hw2

/-- A's side when `v₃ > θ`, with `wₖ = 1/vₖ`, `H = w₁ + w₂ + w₃`, `VH = 2` and `Vwₖ < 1`: `p`
guarantees A at least `V` whichever target is defended iff `pₖ = wₖ/H` for every `k`. -/
theorem airStrike_high_p {v0 v1 v2 w0 w1 w2 V p0 p1 p2 : ℝ} (h0 : 0 < v0) (h1 : 0 < v1)
    (h2 : 0 < v2) (hw0 : w0 * v0 = 1) (hw1 : w1 * v1 = 1) (hw2 : w2 * v2 = 1)
    (hV : V * (w0 + w1 + w2) = 2) (hl0 : V * w0 < 1) (hl1 : V * w1 < 1) (hl2 : V * w2 < 1)
    (hp : p0 + p1 + p2 = 1) :
    (V ≤ p0 * v0 + p1 * v1 + p2 * v2 - p0 * v0 ∧ V ≤ p0 * v0 + p1 * v1 + p2 * v2 - p1 * v1 ∧
        V ≤ p0 * v0 + p1 * v1 + p2 * v2 - p2 * v2) ↔
      p0 = w0 / (w0 + w1 + w2) ∧ p1 = w1 / (w0 + w1 + w2) ∧ p2 = w2 / (w0 + w1 + w2) := by
  have hw0p : 0 < w0 := by nlinarith
  have hw1p : 0 < w1 := by nlinarith
  have hw2p : 0 < w2 := by nlinarith
  have hH : 0 < w0 + w1 + w2 := by linarith
  rw [eq_div_iff hH.ne', eq_div_iff hH.ne', eq_div_iff hH.ne']
  set S := p0 * v0 + p1 * v1 + p2 * v2 with hS
  constructor
  · rintro ⟨B0, B1, B2⟩
    have hsum : (1 - V * w0) * (S - p0 * v0 - V) + (1 - V * w1) * (S - p1 * v1 - V) +
        (1 - V * w2) * (S - p2 * v2 - V) = 0 := by
      linear_combination (V * p0) * hw0 + (V * p1) * hw1 + (V * p2) * hw2 + V * hp +
        (V - S) * hV + hS
    have m0 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - V * w0) (by linarith : 0 ≤ S - p0 * v0 - V)
    have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - V * w1) (by linarith : 0 ≤ S - p1 * v1 - V)
    have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - V * w2) (by linarith : 0 ≤ S - p2 * v2 - V)
    have z0 := (mul_eq_zero.mp (by linarith : (1 - V * w0) * (S - p0 * v0 - V) = 0)).resolve_left
      (by linarith)
    have z1 := (mul_eq_zero.mp (by linarith : (1 - V * w1) * (S - p1 * v1 - V) = 0)).resolve_left
      (by linarith)
    have z2 := (mul_eq_zero.mp (by linarith : (1 - V * w2) * (S - p2 * v2 - V) = 0)).resolve_left
      (by linarith)
    -- each `pₖvₖ` equals `c = S - V`, so `pₖ = c wₖ` and `c H = 1`
    have f0 : p0 = (S - V) * w0 := by linear_combination (-p0) * hw0 - w0 * z0
    have f1 : p1 = (S - V) * w1 := by linear_combination (-p1) * hw1 - w1 * z1
    have f2 : p2 = (S - V) * w2 := by linear_combination (-p2) * hw2 - w2 * z2
    have hc : (S - V) * (w0 + w1 + w2) = 1 := by linear_combination f0.symm + f1.symm + f2.symm + hp
    refine ⟨?_, ?_, ?_⟩
    · rw [f0]; linear_combination w0 * hc
    · rw [f1]; linear_combination w1 * hc
    · rw [f2]; linear_combination w2 * hc
  · rintro ⟨e0, e1, e2⟩
    -- `pₖvₖ = 1/H` for every `k`, so each bound is `2/H = V`
    have g0 : p0 * v0 * (w0 + w1 + w2) = 1 := by linear_combination v0 * e0 + hw0
    have g1 : p1 * v1 * (w0 + w1 + w2) = 1 := by linear_combination v1 * e1 + hw1
    have g2 : p2 * v2 * (w0 + w1 + w2) = 1 := by linear_combination v2 * e2 + hw2
    have k0 : (S - p0 * v0 - V) * (w0 + w1 + w2) = 0 := by
      rw [hS]; linear_combination g1 + g2 - hV
    have k1 : (S - p1 * v1 - V) * (w0 + w1 + w2) = 0 := by
      rw [hS]; linear_combination g0 + g2 - hV
    have k2 : (S - p2 * v2 - V) * (w0 + w1 + w2) = 0 := by
      rw [hS]; linear_combination g0 + g1 - hV
    have k0' := (mul_eq_zero.mp k0).resolve_right hH.ne'
    have k1' := (mul_eq_zero.mp k1).resolve_right hH.ne'
    have k2' := (mul_eq_zero.mp k2).resolve_right hH.ne'
    refine ⟨by linarith, by linarith, by linarith⟩

/-! ### The equilibria -/

/-- `θ = v₁v₂/(v₁ + v₂)`, the threshold for `v₃` and the value of the game when `v₃ ≤ θ`. -/
noncomputable def airStrikeTheta (v : Fin 3 → ℝ) : ℝ := v 0 * v 1 / (v 0 + v 1)

/-- `H = 1/v₁ + 1/v₂ + 1/v₃`. -/
noncomputable def airStrikeH (v : Fin 3 → ℝ) : ℝ := 1 / v 0 + 1 / v 1 + 1 / v 2

/-- `V = 2/H`, the value of the game when `v₃ ≥ θ`. -/
noncomputable def airStrikeValue (v : Fin 3 → ℝ) : ℝ := 2 / airStrikeH v

/-- A's equilibrium strategy when `v₃ < θ`: `(v₂, v₁, 0)/(v₁ + v₂)`. -/
noncomputable def airStrikeLowA (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 1 / (v 0 + v 1), v 0 / (v 0 + v 1), 0]

/-- B's equilibrium strategy when `v₃ ≤ θ`: `(v₁, v₂, 0)/(v₁ + v₂)`. -/
noncomputable def airStrikeLowB (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 / (v 0 + v 1), v 1 / (v 0 + v 1), 0]

/-- A's equilibrium strategy when `v₃ > θ`: `pₖ = (1/vₖ)/H`. -/
noncomputable def airStrikeHighA (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => 1 / v k / airStrikeH v

/-- B's equilibrium strategy when `v₃ > θ`: `qₖ = 1 - V/vₖ`. -/
noncomputable def airStrikeHighB (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => 1 - airStrikeValue v / v k

/-- A statement about all three targets is a statement about each. -/
theorem forall_fin_three_iff {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

/-- Two vectors indexed by the three targets are equal iff their entries are. -/
theorem fin_three_funext_iff {f g : Fin 3 → ℝ} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h => by simp [h], fun ⟨h0, h1, h2⟩ => funext fun i => by fin_cases i <;> assumption⟩

/-- The probabilities of a mixed strategy on three targets add up to one. -/
theorem mixedStrategy_fin_three_sum (σ : MixedStrategy (Fin 3)) : σ.1 0 + σ.1 1 + σ.1 2 = 1 := by
  have := σ.2.2
  rwa [Fin.sum_univ_three] at this

/-- The threshold `θ` satisfies `θ (v₁ + v₂) = v₁v₂`. -/
theorem airStrikeTheta_mul {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    airStrikeTheta v * (v 0 + v 1) = v 0 * v 1 := by
  have hs : v 0 + v 1 ≠ 0 := by linarith
  rw [airStrikeTheta, div_mul_cancel₀ _ hs]

/-- `(v₁, v₂, 0)/(v₁ + v₂)` is a mixed strategy. -/
theorem isMixedStrategy_airStrikeLowB {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    IsMixedStrategy (airStrikeLowB v) := by
  have hs : 0 < v 0 + v 1 := by linarith
  refine ⟨fun k => ?_, ?_⟩
  · revert k
    exact forall_fin_three_iff.mpr ⟨div_nonneg h0.le hs.le, div_nonneg h1.le hs.le, le_rfl⟩
  · simp only [airStrikeLowB, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero]
    field_simp

/-- `(v₂, v₁, 0)/(v₁ + v₂)` is a mixed strategy. -/
theorem isMixedStrategy_airStrikeLowA {v : Fin 3 → ℝ} (h0 : 0 < v 0) (h1 : 0 < v 1) :
    IsMixedStrategy (airStrikeLowA v) := by
  have hs : 0 < v 0 + v 1 := by linarith
  refine ⟨fun k => ?_, ?_⟩
  · revert k
    exact forall_fin_three_iff.mpr ⟨div_nonneg h1.le hs.le, div_nonneg h0.le hs.le, le_rfl⟩
  · simp only [airStrikeLowA, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero]
    field_simp
    ring

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ < θ = v₁v₂/(v₁ + v₂)`. The air strike game has a
unique mixed strategy Nash equilibrium: A attacks targets 1 and 2 with probabilities
`(v₂, v₁)/(v₁ + v₂)`, B defends them with probabilities `(v₁, v₂)/(v₁ + v₂)`, and target 3 is
neither attacked nor defended. -/
theorem exercise_36_2_a {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : v 2 < airStrikeTheta v) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔ (α 0).1 = airStrikeLowA v ∧ (α 1).1 = airStrikeLowB v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_low_p h0 h1 ht hθ (hA.1 2)
    (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr (by simp [airStrikeLowA]))
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
    (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  rw [airStrike_isMixedNE_iff v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs α, forall_fin_three_iff,
    forall_fin_three_iff, airStrike_low_p h0 h1 ht hθ ((α 0).2.1 2)
    (mixedStrategy_fin_three_sum (α 0)), airStrike_low_q h0 h1 ht hθ.le ((α 1).2.1 2)
    (mixedStrategy_fin_three_sum (α 1)), fin_three_funext_iff, fin_three_funext_iff]
  simp [airStrikeLowA, airStrikeLowB]

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ < θ`: the value of the game is `θ`. -/
theorem exercise_36_2_a_value {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : v 2 < airStrikeTheta v) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = airStrikeTheta v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_low_p h0 h1 ht hθ (hA.1 2)
      (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr (by simp [airStrikeLowA]))
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
      (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  exact airStrike_value v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs h

/-- **Exercise 36.2** (O&R, p. 36), boundary regime `v₃ = θ`. B's equilibrium strategy is
unique, `(v₁, v₂, 0)/(v₁ + v₂)`, while A's equilibrium strategies are exactly the `p` with
`p₁v₁ = p₂v₂ ≥ p₃v₃`. -/
theorem exercise_36_2_c {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : v 2 = airStrikeTheta v) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔
      ((α 0).1 0 * v 0 = (α 0).1 1 * v 1 ∧ (α 0).1 2 * v 2 ≤ (α 0).1 0 * v 0) ∧
        (α 1).1 = airStrikeLowB v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_mid_p h0 h1 ht hθ
    (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr ⟨by
      change v 1 / (v 0 + v 1) * v 0 = v 0 / (v 0 + v 1) * v 1
      ring, by
      change 0 * v 2 ≤ v 1 / (v 0 + v 1) * v 0
      rw [zero_mul]
      positivity⟩)
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
    (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  rw [airStrike_isMixedNE_iff v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs α, forall_fin_three_iff,
    forall_fin_three_iff, airStrike_mid_p h0 h1 ht hθ (mixedStrategy_fin_three_sum (α 0)),
    airStrike_low_q h0 h1 ht hθ.le ((α 1).2.1 2) (mixedStrategy_fin_three_sum (α 1)),
    fin_three_funext_iff]
  simp [airStrikeLowB]

/-- **Exercise 36.2** (O&R, p. 36), boundary regime `v₃ = θ`: the value of the game is `θ`. -/
theorem exercise_36_2_c_value {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : v 2 = airStrikeTheta v) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = airStrikeTheta v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  have ht := airStrikeTheta_mul h0 h1
  have hA := isMixedStrategy_airStrikeLowA h0 h1
  have hB := isMixedStrategy_airStrikeLowB h0 h1
  have hps : ∀ b, airStrikeTheta v ≤ airStrikeLowA v 0 * v 0 + airStrikeLowA v 1 * v 1 +
      airStrikeLowA v 2 * v 2 - airStrikeLowA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_mid_p h0 h1 ht hθ
      (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr ⟨by
        change v 1 / (v 0 + v 1) * v 0 = v 0 / (v 0 + v 1) * v 1
        ring, by
        change 0 * v 2 ≤ v 1 / (v 0 + v 1) * v 0
        rw [zero_mul]
        positivity⟩)
  have hqs : ∀ a, v a * (1 - airStrikeLowB v a) ≤ airStrikeTheta v :=
    forall_fin_three_iff.mpr ((airStrike_low_q h0 h1 ht hθ.le (hB.1 2)
      (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr (by simp [airStrikeLowB]))
  exact airStrike_value v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs h

/-- When `θ < v₃`, the value `V = 2/(1/v₁ + 1/v₂ + 1/v₃)` lies strictly below every target
value. -/
theorem airStrikeValue_lt {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : airStrikeTheta v < v 2) :
    airStrikeValue v < v 0 ∧ airStrikeValue v < v 1 ∧ airStrikeValue v < v 2 := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hs : 0 < v 0 + v 1 := by linarith
  have hH : 0 < airStrikeH v := by rw [airStrikeH]; positivity
  have key : v 0 * v 1 < v 2 * (v 0 + v 1) := (div_lt_iff₀ hs).mp hθ
  have e : v 2 * airStrikeH v * (v 0 * v 1) = v 2 * (v 0 + v 1) + v 0 * v 1 := by
    rw [airStrikeH]
    field_simp
    ring
  have h2H : 2 < v 2 * airStrikeH v := by nlinarith [mul_pos h0 h1]
  have hV2 : airStrikeValue v < v 2 := by
    rw [airStrikeValue, div_lt_iff₀ hH]
    exact h2H
  exact ⟨by linarith, by linarith, hV2⟩

/-- The setup of the regime `v₃ > θ`: `(1/vₖ)/H` and `1 - V/vₖ` are mixed strategies, and they
guarantee the value `V` to A and to B. -/
theorem airStrike_high_guarantee {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : airStrikeTheta v < v 2) :
    IsMixedStrategy (airStrikeHighA v) ∧ IsMixedStrategy (airStrikeHighB v) ∧
      (∀ b, airStrikeValue v ≤ airStrikeHighA v 0 * v 0 + airStrikeHighA v 1 * v 1 +
        airStrikeHighA v 2 * v 2 - airStrikeHighA v b * v b) ∧
      ∀ a, v a * (1 - airStrikeHighB v a) ≤ airStrikeValue v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hH : 0 < airStrikeH v := by rw [airStrikeH]; positivity
  obtain ⟨hV0, hV1, hV2⟩ := airStrikeValue_lt h2 h12 h01 hθ
  have hw0 : 1 / v 0 * v 0 = 1 := one_div_mul_cancel h0.ne'
  have hw1 : 1 / v 1 * v 1 = 1 := one_div_mul_cancel h1.ne'
  have hw2 : 1 / v 2 * v 2 = 1 := one_div_mul_cancel h2.ne'
  have hV : airStrikeValue v * (1 / v 0 + 1 / v 1 + 1 / v 2) = 2 :=
    div_mul_cancel₀ (2 : ℝ) hH.ne'
  have hl0 : airStrikeValue v * (1 / v 0) < 1 := by rw [mul_one_div, div_lt_one h0]; exact hV0
  have hl1 : airStrikeValue v * (1 / v 1) < 1 := by rw [mul_one_div, div_lt_one h1]; exact hV1
  have hl2 : airStrikeValue v * (1 / v 2) < 1 := by rw [mul_one_div, div_lt_one h2]; exact hV2
  have hpos : ∀ k, 0 < v k := forall_fin_three_iff.mpr ⟨h0, h1, h2⟩
  have hA : IsMixedStrategy (airStrikeHighA v) := by
    refine ⟨fun k => div_nonneg (div_nonneg zero_le_one (hpos k).le) hH.le, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [airStrikeHighA]
    rw [← add_div, ← add_div]
    exact div_self hH.ne'
  have hB : IsMixedStrategy (airStrikeHighB v) := by
    refine ⟨forall_fin_three_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact sub_nonneg.mpr ((div_le_one h0).mpr hV0.le)
    · exact sub_nonneg.mpr ((div_le_one h1).mpr hV1.le)
    · exact sub_nonneg.mpr ((div_le_one h2).mpr hV2.le)
    · rw [Fin.sum_univ_three]
      simp only [airStrikeHighB]
      rw [← mul_one_div (airStrikeValue v) (v 0), ← mul_one_div (airStrikeValue v) (v 1),
        ← mul_one_div (airStrikeValue v) (v 2)]
      linear_combination (-1 : ℝ) * hV
  have hps : ∀ b, airStrikeValue v ≤ airStrikeHighA v 0 * v 0 + airStrikeHighA v 1 * v 1 +
      airStrikeHighA v 2 * v 2 - airStrikeHighA v b * v b :=
    forall_fin_three_iff.mpr ((airStrike_high_p h0 h1 h2 hw0 hw1 hw2 hV hl0 hl1 hl2
      (mixedStrategy_fin_three_sum ⟨_, hA⟩)).mpr ⟨rfl, rfl, rfl⟩)
  have hqs : ∀ a, v a * (1 - airStrikeHighB v a) ≤ airStrikeValue v :=
    forall_fin_three_iff.mpr ((airStrike_high_q h0 h1 h2 hw0 hw1 hw2 hV
      (mixedStrategy_fin_three_sum ⟨_, hB⟩)).mpr
        (by simp [airStrikeHighB, div_eq_mul_inv]))
  exact ⟨hA, hB, hps, hqs⟩

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ > θ`. The air strike game has a unique mixed
strategy Nash equilibrium: A attacks target `k` with probability `(1/vₖ)/H`
(`H = 1/v₁ + 1/v₂ + 1/v₃`) and B defends it with probability `1 - V/vₖ`, `V = 2/H`. -/
theorem exercise_36_2_b {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1) (h01 : v 1 < v 0)
    (hθ : airStrikeTheta v < v 2) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (airStrike v) α ↔ (α 0).1 = airStrikeHighA v ∧ (α 1).1 = airStrikeHighB v := by
  have h1 : 0 < v 1 := by linarith
  have h0 : 0 < v 0 := by linarith
  have hH : 0 < airStrikeH v := by rw [airStrikeH]; positivity
  obtain ⟨hV0, hV1, hV2⟩ := airStrikeValue_lt h2 h12 h01 hθ
  have hw0 : 1 / v 0 * v 0 = 1 := one_div_mul_cancel h0.ne'
  have hw1 : 1 / v 1 * v 1 = 1 := one_div_mul_cancel h1.ne'
  have hw2 : 1 / v 2 * v 2 = 1 := one_div_mul_cancel h2.ne'
  have hV : airStrikeValue v * (1 / v 0 + 1 / v 1 + 1 / v 2) = 2 :=
    div_mul_cancel₀ (2 : ℝ) hH.ne'
  have hl0 : airStrikeValue v * (1 / v 0) < 1 := by rw [mul_one_div, div_lt_one h0]; exact hV0
  have hl1 : airStrikeValue v * (1 / v 1) < 1 := by rw [mul_one_div, div_lt_one h1]; exact hV1
  have hl2 : airStrikeValue v * (1 / v 2) < 1 := by rw [mul_one_div, div_lt_one h2]; exact hV2
  obtain ⟨hA, hB, hps, hqs⟩ := airStrike_high_guarantee h2 h12 h01 hθ
  rw [airStrike_isMixedNE_iff v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs α, forall_fin_three_iff,
    forall_fin_three_iff, airStrike_high_p h0 h1 h2 hw0 hw1 hw2 hV hl0 hl1 hl2
    (mixedStrategy_fin_three_sum (α 0)), airStrike_high_q h0 h1 h2 hw0 hw1 hw2 hV
    (mixedStrategy_fin_three_sum (α 1)), fin_three_funext_iff, fin_three_funext_iff]
  simp only [airStrikeHighA, airStrikeHighB, airStrikeH, mul_one_div]

/-- **Exercise 36.2** (O&R, p. 36), regime `v₃ > θ`: the value of the game is
`V = 2/(1/v₁ + 1/v₂ + 1/v₃)`. -/
theorem exercise_36_2_b_value {v : Fin 3 → ℝ} (h2 : 0 < v 2) (h12 : v 2 < v 1)
    (h01 : v 1 < v 0) (hθ : airStrikeTheta v < v 2) {α : MixedProfile fun _ : Fin 2 => Fin 3}
    (h : IsMixedNE (airStrike v) α) : expectedPayoff (airStrike v) α 0 = airStrikeValue v := by
  obtain ⟨hA, hB, hps, hqs⟩ := airStrike_high_guarantee h2 h12 h01 hθ
  exact airStrike_value v ⟨_, hA⟩ ⟨_, hB⟩ hps hqs h

end OR.MixedCorrelatedEvolutionary
