/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.IndependentTypes

/-!
# Imperfectly correlated types

Laffont and Martimort, Section 8.2.3 (pp. 297-300): Proposition 8.2. The agent is infinitely risk
averse below zero wealth (8.6), so his payoff must be nonnegative in every period and state.

* `proposition_8_2`: an upper bound on the profit of **every** long-term mechanism, and the
  mechanisms that reach it.
* `proposition_8_2_attained`, `proposition_8_2_condition`: the bound is reached iff the first-period
  rent `Δθ qSB` covers the differential of the second-period rents, the condition that the text
  assumes on p. 300.
* `claim_8_11_slack`, `claim_8_11_iff`, `claim_8_11_can_bind`: the neglected constraint (8.11) is
  slack under positive correlation and for an agent with utility (8.6), but not for a merely
  risk-neutral agent when the correlation is negative enough.
* `equation_8_16`, `equation_8_16_printed_false`: the expected rent.
* `claim_8_period2_rents`: constraints (8.7)-(8.8) need not bind after an efficient report.
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

namespace DynModel

variable {A B : Type*} {D : DynModel}

variable (D) in
/-- The virtual cost of the second-period output after two inefficient draws, the right-hand side
of (8.15). -/
noncomputable def c2 : ℝ :=
  D.M.θH + (D.p false / (1 - D.p false) +
    D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ

variable (D) in
/-- The second-period output after two inefficient draws, the book's `q̄₂ᴰ(θ̄)`. -/
noncomputable def q2D : ℝ := output D.M.S D.c2

theorem θH_le_c2 (h : D.p false < 1) : D.M.θH ≤ D.c2 := by
  have h1 := D.p_nonneg false
  have h2 := D.p_nonneg true
  have h3 := sub_pos.2 h
  have h4 := D.M.one_sub_ν_pos
  have h5 := D.M.ν_pos.le
  have h6 := D.M.Δθ_pos.le
  have : 0 ≤ (D.p false / (1 - D.p false) +
    D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ := by positivity
  unfold c2; linarith

theorem q2D_spec (h : D.p false < 1) : OutputMax (fun x => D.M.S x - D.c2 * x) D.q2D :=
  D.M.surplus.output_spec (D.M.attain_of_le (D.M.θ_lt.le.trans (θH_le_c2 h)))

theorem q2D_nonneg (h : D.p false < 1) : 0 ≤ D.q2D := (q2D_spec h).1

theorem q2D_le (h : D.p false < 1) : D.q2D ≤ D.M.qH :=
  D.M.surplus.output_anti (θH_le_c2 h) D.M.qH_spec (q2D_spec h)

variable (D) in
/-- The value of the optimal long-term contract of Proposition 8.2. -/
noncomputable def value82 : ℝ :=
  D.M.ν * (D.M.S D.M.qL - D.M.θL * D.M.qL + D.δ * (D.p true * (D.M.S D.M.qL - D.M.θL * D.M.qL) +
      (1 - D.p true) * (D.M.S D.M.qH - D.M.θH * D.M.qH))) +
  (1 - D.M.ν) * (D.M.S D.M.qSB - D.M.cV * D.M.qSB +
    D.δ * (D.p false * (D.M.S D.M.qL - D.M.θL * D.M.qL) +
      (1 - D.p false) * (D.M.S D.q2D - D.c2 * D.q2D)))

/-- The profit falls short of the value by losses of social value and slacks. The mimicking
strategies are: report as an inefficient type in both periods. -/
theorem correlated_profit (hp : D.p false < 1) (c : Mechanism A B) (σ : Play A B) :
    D.value82 - D.profit c σ =
      D.M.ν * D.loss D.M.θL (out1 c σ true) + (1 - D.M.ν) * D.loss D.M.cV (out1 c σ false) +
      D.δ * (D.M.ν * (D.p true * D.loss D.M.θL (out2 c σ true true) +
          (1 - D.p true) * D.loss D.M.θH (out2 c σ true false)) +
        (1 - D.M.ν) * (D.p false * D.loss D.M.θL (out2 c σ false true) +
          (1 - D.p false) * D.loss D.c2 (out2 c σ false false))) +
      D.M.ν * (D.utility c true (σ.first true) (σ.second true) -
        D.utility c true (σ.first false) fun _ => σ.second false false) +
      (1 - D.M.ν) * (D.utility c false (σ.first false) (σ.second false) -
        D.utility c false (σ.first false) fun _ => σ.second false false) +
      (D.pay1 c false (σ.first false) +
        D.δ * D.pay2 c false (σ.first false) (σ.second false false)) := by
  have := D.M.one_sub_ν_pos.ne'
  have := (sub_pos.2 hp).ne'
  simp only [value82, utility, cont, profit, loss, pay1, pay2, cost_true, cost_false, out1,
    out2, BasicModel.qL, BasicModel.qH, BasicModel.qSB, q2D, c2, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- The payoffs from reporting an inefficient type in both periods. -/
theorem mimic_utility (c : Mechanism A B) (σ : Play A B) :
    (D.utility c true (σ.first false) fun _ => σ.second false false) =
      D.pay1 c false (σ.first false) +
        D.δ * D.pay2 c false (σ.first false) (σ.second false false) +
        D.M.Δθ * (out1 c σ false + D.δ * D.p true * out2 c σ false false) ∧
    (D.utility c false (σ.first false) fun _ => σ.second false false) =
      D.pay1 c false (σ.first false) +
        D.δ * D.pay2 c false (σ.first false) (σ.second false false) +
        D.M.Δθ * (D.δ * D.p false * out2 c σ false false) := by
  constructor <;>
    simp only [utility, cont, pay1, pay2, cost_true, cost_false, out1, out2, BasicModel.Δθ] <;> ring

/-- **Proposition 8.2** (Laffont-Martimort, pp. 299-300), against **all** long-term mechanisms and
for the weakest equilibrium condition, that of an agent with the utility function (8.6). No
mechanism earns more than `value82`. An accepted mechanism earns that iff

* efficient draws produce the first-best output `qL` in both periods;
* in period 1 the inefficient type produces `qSB`, the solution of (8.14);
* in period 2 the inefficient type produces the first best `qH` after an efficient first draw and
  `q2D`, the solution of (8.15), after an inefficient one;
* the efficient first type has the intertemporal rent `Δθ (qSB + δ ν₂(θL) q2D)`, that is, (8.10)
  binds; the inefficient first type has `δ ν₂(θH) Δθ q2D`, and his payoffs of period 1 (8.13) and of
  a second inefficient draw (8.7) are zero.

The statements about second-period outputs are for draws of positive probability. -/
theorem proposition_8_2 (hp : D.p false < 1) {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : D.RiskAverseEquilibrium c σ) (hpart : D.EveryPeriod c σ) :
    D.profit c σ ≤ D.value82 ∧
    (D.profit c σ = D.value82 ↔
      (out1 c σ true = D.M.qL ∧ out1 c σ false = D.M.qSB) ∧
      ((0 < D.p true → out2 c σ true true = D.M.qL) ∧
        (D.p true < 1 → out2 c σ true false = D.M.qH)) ∧
      ((0 < D.p false → out2 c σ false true = D.M.qL) ∧ out2 c σ false false = D.q2D) ∧
      D.utility c true (σ.first true) (σ.second true) =
        D.M.Δθ * (D.M.qSB + D.δ * D.p true * D.q2D) ∧
      D.utility c false (σ.first false) (σ.second false) = D.M.Δθ * (D.δ * D.p false * D.q2D) ∧
      D.pay1 c false (σ.first false) = 0 ∧
      D.pay2 c false (σ.first false) (σ.second false false) = 0) := by
  have hcV : D.M.θL ≤ D.M.cV := (D.M.θ_lt.trans D.M.θH_lt_cV).le
  have hH : D.M.θL ≤ D.M.θH := D.M.θ_lt.le
  have hc2 : D.M.θL ≤ D.c2 := hH.trans (θH_le_c2 hp)
  have hid := correlated_profit hp c σ
  obtain ⟨hm1, hm2⟩ := mimic_utility (D := D) c σ
  have hν := D.M.ν_pos
  have hν' := D.M.one_sub_ν_pos
  have hδ := D.δ_pos
  have p0 := D.p_nonneg true
  have p1 := sub_nonneg.2 (D.p_le_one true)
  have r0 := D.p_nonneg false
  have r1 := sub_pos.2 hp
  have hΔ := D.M.Δθ_pos
  have k1 := hpart.1 false
  have k2 := hpart.2 false false (by simpa [prob2] using hp)
  have k3 := mul_nonneg hδ.le k2
  -- the mimicking strategies never give a negative payoff
  have g1 : 0 ≤ D.pay1 c true (σ.first false) := by
    have : D.pay1 c true (σ.first false) = D.pay1 c false (σ.first false) +
        D.M.Δθ * c.q1 (σ.first false) := by
      simp only [pay1, cost_true, cost_false, BasicModel.Δθ]; ring
    rw [this]; exact add_nonneg k1 (mul_nonneg hΔ.le (hc.1 _))
  have g2 : 0 ≤ D.pay2 c true (σ.first false) (σ.second false false) := by
    have : D.pay2 c true (σ.first false) (σ.second false false) =
        D.pay2 c false (σ.first false) (σ.second false false) +
        D.M.Δθ * c.q2 (σ.first false) (σ.second false false) := by
      simp only [pay2, cost_true, cost_false, BasicModel.Δθ]; ring
    rw [this]; exact add_nonneg k2 (mul_nonneg hΔ.le (hc.2 _ _))
  have g3 : ∀ j, 0 ≤ D.pay2 c j (σ.first false) (σ.second false false) := by
    intro j; cases j; exacts [k2, g2]
  have h0 := he true (σ.first false) (fun _ => σ.second false false) g1 fun j _ => g3 j
  have h1 := he false (σ.first false) (fun _ => σ.second false false) k1 fun j _ => g3 j
  rw [hm1] at hid h0
  rw [hm2] at hid h1
  have n1 : 0 ≤ D.loss D.M.θL (out1 c σ true) := loss_nonneg le_rfl (hc.1 _)
  have n2 : 0 ≤ D.loss D.M.cV (out1 c σ false) := loss_nonneg hcV (hc.1 _)
  have m1 : ∀ i, 0 ≤ D.loss D.M.θL (out2 c σ i true) := fun i => loss_nonneg le_rfl (hc.2 _ _)
  have m2 : 0 ≤ D.loss D.M.θH (out2 c σ true false) := loss_nonneg hH (hc.2 _ _)
  have m3 : 0 ≤ D.loss D.c2 (out2 c σ false false) := loss_nonneg hc2 (hc.2 _ _)
  have d1 : D.loss D.M.θL (out1 c σ true) = 0 ↔ out1 c σ true = D.M.qL :=
    loss_eq_zero le_rfl (hc.1 _)
  have d2 : D.loss D.M.cV (out1 c σ false) = 0 ↔ out1 c σ false = D.M.qSB :=
    loss_eq_zero hcV (hc.1 _)
  have e1 : ∀ i, D.loss D.M.θL (out2 c σ i true) = 0 ↔ out2 c σ i true = D.M.qL := fun i =>
    loss_eq_zero le_rfl (hc.2 _ _)
  have e2 : D.loss D.M.θH (out2 c σ true false) = 0 ↔ out2 c σ true false = D.M.qH :=
    loss_eq_zero hH (hc.2 _ _)
  have e3 : D.loss D.c2 (out2 c σ false false) = 0 ↔ out2 c σ false false = D.q2D :=
    loss_eq_zero hc2 (hc.2 _ _)
  have t1 := mul_nonneg hν.le n1
  have t2 := mul_nonneg hν'.le n2
  have a1 := mul_nonneg p0 (m1 true)
  have a2 := mul_nonneg p1 m2
  have a3 := mul_nonneg r0 (m1 false)
  have a4 := mul_nonneg r1.le m3
  have b1 := mul_nonneg hν.le (add_nonneg a1 a2)
  have b2 := mul_nonneg hν'.le (add_nonneg a3 a4)
  have t3 := mul_nonneg hδ.le (add_nonneg b1 b2)
  have t4 := mul_nonneg hν.le (sub_nonneg.2 h0)
  have t5 := mul_nonneg hν'.le (sub_nonneg.2 h1)
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have z1 := d1.1 (weight_zero (le_antisymm (by linarith) t1) hν)
    have z2 := d2.1 (weight_zero (le_antisymm (by linarith) t2) hν')
    have z3 := weight_zero (le_antisymm (by linarith) t3) hδ
    have z4 := weight_zero (le_antisymm (by linarith) t4) hν
    have z5 := weight_zero (le_antisymm (by linarith) t5) hν'
    have y1 := weight_zero (le_antisymm (by linarith) b1) hν
    have y2 := weight_zero (le_antisymm (by linarith) b2) hν'
    have w0 : D.pay1 c false (σ.first false) = 0 := le_antisymm (by linarith) k1
    have w1 := weight_zero (le_antisymm (by linarith) k3) hδ
    have w2 := e3.1 (weight_zero (le_antisymm (by linarith) a4) r1)
    refine ⟨⟨z1, z2⟩, ⟨fun hp' => (e1 _).1 (weight_zero (le_antisymm (by linarith) a1) hp'),
      fun hp' => e2.1 (weight_zero (le_antisymm (by linarith) a2) (sub_pos.2 hp'))⟩,
      ⟨fun hp' => (e1 _).1 (weight_zero (le_antisymm (by linarith) a3) hp'), w2⟩, ?_, ?_, w0, w1⟩
    · rw [w0, w1, z2, w2] at z4; linarith
    · rw [w0, w1, w2] at z5; linarith
  · rintro ⟨⟨o1, o2⟩, ⟨o3, o4⟩, ⟨o5, o6⟩, o7, o8, o9, o10⟩
    have f1 : D.p true * D.loss D.M.θL (out2 c σ true true) = 0 := by
      rcases p0.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e1 _).2 (o3 h), mul_zero]
    have f2 : (1 - D.p true) * D.loss D.M.θH (out2 c σ true false) = 0 := by
      rcases p1.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [e2.2 (o4 (sub_pos.1 h)), mul_zero]
    have f3 : D.p false * D.loss D.M.θL (out2 c σ false true) = 0 := by
      rcases r0.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e1 _).2 (o5 h), mul_zero]
    rw [f1, f2, f3, d1.2 o1, d2.2 o2, e3.2 o6, o7, o8, o9, o10, o2, o6] at hid
    linarith

variable (D) in
/-- The first-period payoff of the efficient type when (8.10) and (8.13) bind (p. 300). The printed
expression lacks the factor `ν₂(θL)` in the second term. -/
noncomputable def rent1 : ℝ :=
  D.M.Δθ * D.M.qSB + D.δ * D.p true * (D.M.Δθ * (D.q2D - D.M.qH))

variable (D) in
/-- The direct mechanism of Proposition 8.2. After an efficient first report, the payment `y` is
moved from period 1 to period 2 (the book has `y = 0`). -/
noncomputable def screen (y : ℝ) : Mechanism Bool Bool where
  t1 i := if i then D.M.θL * D.M.qL + (D.rent1 - D.δ * y) else D.M.θH * D.M.qSB
  q1 i := if i then D.M.qL else D.M.qSB
  t2 i j := if i then (if j then D.M.θL * D.M.qL + D.M.Δθ * D.M.qH + y else D.M.θH * D.M.qH + y)
    else (if j then D.M.θL * D.M.qL + D.M.Δθ * D.q2D else D.M.θH * D.q2D)
  q2 i j := if j then D.M.qL else (if i then D.M.qH else D.q2D)

variable (D) in
/-- **The condition of p. 300**: the first-period rent `Δθ qSB` is at least the expected
differential of the second-period rents. -/
def RentCovers : Prop := D.δ * D.p true * (D.M.qH - D.q2D) ≤ D.M.qSB

theorem rent1_nonneg_iff : 0 ≤ D.rent1 ↔ D.RentCovers := by
  have : D.rent1 = D.M.Δθ * (D.M.qSB - D.δ * D.p true * (D.M.qH - D.q2D)) := by
    unfold rent1; ring
  rw [this, mul_nonneg_iff_of_pos_left D.M.Δθ_pos, sub_nonneg, RentCovers]

/-- The payoffs in the mechanism `screen y`. -/
theorem screen_pay (y : ℝ) :
    (∀ i, D.pay1 (D.screen y) i true =
      if i then D.rent1 - D.δ * y else D.rent1 - D.δ * y - D.M.Δθ * D.M.qL) ∧
    (∀ i, D.pay1 (D.screen y) i false = if i then D.M.Δθ * D.M.qSB else 0) ∧
    (∀ b, D.pay2 (D.screen y) true true b = D.M.Δθ * D.M.qH + y) ∧
    (∀ b, D.pay2 (D.screen y) true false b = D.M.Δθ * D.q2D) ∧
    (∀ b, D.pay2 (D.screen y) false true b =
      if b then D.M.Δθ * D.M.qH + y - D.M.Δθ * D.M.qL else y) ∧
    (∀ b, D.pay2 (D.screen y) false false b =
      if b then D.M.Δθ * D.q2D - D.M.Δθ * D.M.qL else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b <;> cases b <;>
    simp only [pay1, pay2, screen, cost_true, cost_false, Bool.false_eq_true, ↓reduceIte,
      BasicModel.Δθ] <;> ring

/-- In `screen y` the truth is the best second report after every first report, and the utilities
from truthful second reports are as stated. -/
theorem screen_second (hp : D.p false < 1) (y : ℝ) :
    (∀ j a b, D.pay2 (D.screen y) j a b ≤ D.pay2 (D.screen y) j a j) ∧
    (∀ i, D.utility (D.screen y) i true id = (if i then D.rent1 else D.rent1 - D.M.Δθ * D.M.qL) +
      D.δ * D.p i * (D.M.Δθ * D.M.qH)) ∧
    (∀ i, D.utility (D.screen y) i false id = (if i then D.M.Δθ * D.M.qSB else 0) +
      D.δ * D.p i * (D.M.Δθ * D.q2D)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := screen_pay (D := D) y
  have hΔ := D.M.Δθ_pos.le
  have k1 := mul_le_mul_of_nonneg_left (BasicModel.claim_2_firstBest_order (M := D.M)).1 hΔ
  have k2 := mul_le_mul_of_nonneg_left (q2D_le hp) hΔ
  refine ⟨fun j a b => ?_, fun i => ?_, fun i => ?_⟩
  · cases j <;> cases a <;> simp only [h3, h4, h5, h6, le_refl] <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, le_refl] <;> linarith
  · simp only [utility, cont, id, h1, h3, h5]
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  · simp only [utility, cont, id, h2, h4, h6]
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem screen_nonneg (hp : D.p false < 1) (y : ℝ) : (D.screen y).Nonneg := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · cases a <;> simp [screen, D.M.qL_nonneg, D.M.qSB_nonneg]
  · cases a <;> cases b <;> simp [screen, D.M.qL_nonneg, D.M.qH_nonneg, q2D_nonneg hp]

theorem rent1_le (hp : D.p false < 1) : D.rent1 ≤ D.M.Δθ * D.M.qSB := by
  have h1 := mul_nonneg D.δ_pos.le (D.p_nonneg true)
  have h2 := mul_nonneg D.M.Δθ_pos.le (sub_nonneg.2 (q2D_le hp))
  have := mul_nonneg h1 h2
  unfold rent1; linarith

/-- The mechanism `screen y` is truthful for an agent with the utility function (8.6), it is
accepted in every period, and it reaches the bound, for each `y` with `0 ≤ δ y ≤ rent1`. -/
theorem screen_optimal (hp : D.p false < 1) {y : ℝ} (hy : 0 ≤ y) (hy' : D.δ * y ≤ D.rent1) :
    D.RiskAverseEquilibrium (D.screen y) truth ∧ D.EveryPeriod (D.screen y) truth ∧
      D.profit (D.screen y) truth = D.value82 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := screen_pay (D := D) y
  obtain ⟨s1, s2, s3⟩ := screen_second (D := D) hp y
  have hΔ := D.M.Δθ_pos
  have hr := rent1_le hp
  have hδy := mul_nonneg D.δ_pos.le hy
  have hSL := BasicModel.qSB_lt_qL (M := D.M)
  have kq := mul_nonneg hΔ.le D.M.qH_nonneg
  have kd := mul_nonneg hΔ.le (q2D_nonneg hp)
  have ks := mul_nonneg hΔ.le D.M.qSB_nonneg
  have hle : ∀ i a ρ, D.utility (D.screen y) i a ρ ≤ D.utility (D.screen y) i a id := by
    intro i a ρ
    have e1 := mul_le_mul_of_nonneg_left (s1 true a (ρ true)) (D.p_nonneg i)
    have e2 := mul_le_mul_of_nonneg_left (s1 false a (ρ false)) (sub_nonneg.2 (D.p_le_one i))
    have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) D.δ_pos.le
    simp only [utility, cont, id]
    linarith
  have he : D.RiskAverseEquilibrium (D.screen y) truth := by
    intro i a ρ g1 _
    refine (hle i a ρ).trans ?_
    change _ ≤ D.utility (D.screen y) i i id
    cases i <;> cases a
    · exact le_rfl
    · -- an inefficient type who claims to be efficient loses money in period 1
      rw [h1] at g1
      simp only [Bool.false_eq_true, ↓reduceIte] at g1
      have hq : D.M.qL ≤ D.M.qSB := le_of_mul_le_mul_left (by linarith) hΔ
      have hL0 : D.M.qL = 0 := by
        by_contra hne
        exact absurd (hSL.2 (lt_of_le_of_ne D.M.qL_nonneg (Ne.symm hne))) (not_lt.2 hq)
      have hH0 : D.M.qH = 0 := le_antisymm
        ((BasicModel.claim_2_firstBest_order (M := D.M)).1.trans hL0.le) D.M.qH_nonneg
      have hS0 : D.M.qSB = 0 := le_antisymm (hSL.1.trans hL0.le) D.M.qSB_nonneg
      have hD0 : D.q2D = 0 := le_antisymm ((q2D_le hp).trans hH0.le) (q2D_nonneg hp)
      rw [s2, s3]
      simp [rent1, hL0, hH0, hS0, hD0]
    · rw [s2, s3]; simp only [↓reduceIte, rent1]; linarith
    · exact le_rfl
  have hq : D.EveryPeriod (D.screen y) truth := by
    refine ⟨fun i => ?_, fun i j _ => ?_⟩
    · cases i <;> simp only [truth, id, h1, h2, Bool.false_eq_true, ↓reduceIte, le_refl]
      linarith
    · cases i <;> cases j <;>
        simp only [truth, id, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte, le_refl] <;> linarith
  refine ⟨he, hq, ((proposition_8_2 hp (screen_nonneg hp y) he hq).2).2 ?_⟩
  refine ⟨⟨rfl, rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change D.utility (D.screen y) true true id = _
    rw [s2]; simp only [↓reduceIte, rent1]; ring
  · change D.utility (D.screen y) false false id = _
    rw [s3]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · change D.pay1 (D.screen y) false false = 0
    rw [h2]; simp
  · change D.pay2 (D.screen y) false false false = 0
    rw [h6]; simp

/-- **Proposition 8.2** (Laffont-Martimort, pp. 299-300), existence. Under the condition of p. 300,
which the text assumes, the contract with all of (8.7), (8.8), (8.10) and (8.13) binding is optimal
among all long-term mechanisms. -/
theorem proposition_8_2_attained (hp : D.p false < 1) (h : D.RentCovers) :
    D.RiskAverseEquilibrium (D.screen 0) truth ∧ D.EveryPeriod (D.screen 0) truth ∧
      D.profit (D.screen 0) truth = D.value82 :=
  screen_optimal hp le_rfl (by rw [mul_zero]; exact rent1_nonneg_iff.2 h)

/-- **The condition of p. 300 is necessary** (when the second draw of an efficient first type is
random): if some accepted mechanism reaches `value82`, the condition holds. So the solution printed
in Proposition 8.2 is the optimal one exactly under this condition. -/
theorem proposition_8_2_condition (hp : D.p false < 1) (hp' : D.p true < 1) {c : Mechanism A B}
    {σ : Play A B} (hc : c.Nonneg) (he : D.RiskAverseEquilibrium c σ) (hq : D.EveryPeriod c σ)
    (h : D.profit c σ = D.value82) : D.RentCovers := by
  obtain ⟨-, ⟨-, o4⟩, -, o7, -⟩ := ((proposition_8_2 hp hc he hq).2).1 h
  have k1 := hq.1 true
  have k2 := hq.2 true false (by simpa [prob2] using hp')
  have k3 : 0 ≤ D.pay2 c true (σ.first true) (σ.second true false) := by
    have : D.pay2 c true (σ.first true) (σ.second true false) =
        D.pay2 c false (σ.first true) (σ.second true false) +
        D.M.Δθ * c.q2 (σ.first true) (σ.second true false) := by
      simp only [pay2, cost_true, cost_false, BasicModel.Δθ]; ring
    rw [this]; exact add_nonneg k2 (mul_nonneg D.M.Δθ_pos.le (hc.2 _ _))
  have := he true (σ.first true) (fun _ => σ.second true false) k1
    fun j _ => by cases j; exacts [k2, k3]
  have e : (D.utility c true (σ.first true) fun _ => σ.second true false) =
      D.pay1 c true (σ.first true) +
        D.δ * (D.pay2 c false (σ.first true) (σ.second true false) +
          D.p true * (D.M.Δθ * out2 c σ true false)) := by
    simp only [utility, cont, pay1, pay2, cost_true, cost_false, out2, BasicModel.Δθ]; ring
  rw [e, o7, o4 hp'] at this
  have k4 := mul_nonneg D.δ_pos.le k2
  refine le_of_mul_le_mul_left ?_ D.M.Δθ_pos
  linarith

/-- **Footnote 6** (Laffont-Martimort, p. 300): the condition holds for every small enough discount
factor, when `qSB > 0`. The outputs do not depend on `δ`. -/
theorem footnote_8_6 (hp : D.p false < 1) (h : D.δ * D.M.qH ≤ D.M.qSB) : D.RentCovers := by
  refine le_trans ?_ h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ D.δ_pos.le
  have h1 := mul_le_mul_of_nonneg_right (D.p_le_one true) (sub_nonneg.2 (q2D_le hp))
  linarith [q2D_nonneg hp]

/-- **The neglected constraint (8.11)** (Laffont-Martimort, p. 299: the check is left to the
reader). For an agent who is risk neutral also after deviations, the contract of Proposition 8.2 is
truthful iff `δ (ν₂(θH) - ν₂(θL)) (qH - q2D) ≤ qL - qSB`. -/
theorem claim_8_11_iff (hp : D.p false < 1) :
    D.Equilibrium (D.screen 0) truth ↔
      D.δ * (D.p false - D.p true) * (D.M.qH - D.q2D) ≤ D.M.qL - D.M.qSB := by
  obtain ⟨s1, s2, s3⟩ := screen_second (D := D) hp 0
  have hΔ := D.M.Δθ_pos
  constructor
  · intro h
    have := h false true id
    change D.utility (D.screen 0) false true id ≤ D.utility (D.screen 0) false false id at this
    rw [s2, s3] at this
    simp only [Bool.false_eq_true, ↓reduceIte, rent1] at this
    refine le_of_mul_le_mul_left ?_ hΔ
    linarith
  · intro h
    refine equilibrium_of_truth D s1 fun i a => ?_
    have h' := mul_le_mul_of_nonneg_left h hΔ.le
    cases i <;> cases a <;> simp only [le_refl, s2, s3, Bool.false_eq_true, ↓reduceIte, rent1] <;>
      linarith

/-- **(8.11) is slack under nonnegative correlation** (Laffont-Martimort, pp. 297 and 299), the case
`ν₂(θL) ≥ ν₂(θH)` that includes independent types. -/
theorem claim_8_11_slack (hp : D.p false < 1) (h : D.p false ≤ D.p true) :
    D.Equilibrium (D.screen 0) truth := by
  rw [claim_8_11_iff hp]
  have h1 := mul_nonneg (mul_nonneg D.δ_pos.le (sub_nonneg.2 h)) (sub_nonneg.2 (q2D_le hp))
  have := (BasicModel.qSB_lt_qL (M := D.M)).1
  linarith

/-- For a risk-neutral agent the condition of `claim_8_11_iff` is necessary for **any** mechanism to
reach the value of Proposition 8.2: when it fails (which requires negative correlation) the
constraint (8.11) is relevant and the printed solution is not available. -/
theorem claim_8_11_necessary (hp : D.p false < 1) (hp' : D.p true < 1) {c : Mechanism A B}
    {σ : Play A B} (hc : c.Nonneg) (he : D.Equilibrium c σ) (hq : D.EveryPeriod c σ)
    (h : D.profit c σ = D.value82) :
    D.δ * (D.p false - D.p true) * (D.M.qH - D.q2D) ≤ D.M.qL - D.M.qSB := by
  have hΔ := D.M.Δθ_pos
  rcases le_or_gt (D.p false) (D.p true) with hle | hlt
  · have h1 := mul_nonneg (mul_nonneg D.δ_pos.le (sub_nonneg.2 hle)) (sub_nonneg.2 (q2D_le hp))
    have := (BasicModel.qSB_lt_qL (M := D.M)).1
    linarith
  obtain ⟨⟨o1, -⟩, ⟨-, o4⟩, -, o7, o8, -⟩ := ((proposition_8_2 hp hc he.riskAverse hq).2).1 h
  -- the inefficient type mimics the efficient one and then always reports an inefficient draw
  have h1 := he false (σ.first true) (σ.second true)
  have h2 := he true (σ.first true) fun _ => σ.second true false
  rw [o7] at h2
  rw [o8] at h1
  have o1' : c.q1 (σ.first true) = D.M.qL := o1
  have o4' : c.q2 (σ.first true) (σ.second true false) = D.M.qH := o4 hp'
  set x := D.pay2 c true (σ.first true) (σ.second true true) with hx
  set z := D.pay2 c false (σ.first true) (σ.second true false) with hz
  have e1 : D.utility c false (σ.first true) (σ.second true) =
      D.pay1 c true (σ.first true) - D.M.Δθ * D.M.qL +
        D.δ * (D.p false * x + (1 - D.p false) * z) := by
    simp only [utility, cont, pay1, cost_true, cost_false, BasicModel.Δθ, o1', hx, hz]; ring
  have e2 : D.pay1 c true (σ.first true) + D.δ * (D.p true * x + (1 - D.p true) * z) =
      D.M.Δθ * (D.M.qSB + D.δ * D.p true * D.q2D) := o7
  -- period 2 incentive compatibility after an efficient report
  have e3 : D.δ * D.p true * (z + D.M.Δθ * D.M.qH) ≤ D.δ * D.p true * x := by
    have : (D.utility c true (σ.first true) fun _ => σ.second true false) =
        D.pay1 c true (σ.first true) + D.δ * (D.p true * (z + D.M.Δθ * D.M.qH) +
          (1 - D.p true) * z) := by
      simp only [utility, cont, pay2, cost_true, cost_false, BasicModel.Δθ, hz, o4']; ring
    rw [this] at h2; linarith
  refine le_of_mul_le_mul_left ?_ hΔ
  rcases (D.p_nonneg true).eq_or_lt with h0 | h0
  · have h3 := he false (σ.first true) fun _ => σ.second true false
    have : (D.utility c false (σ.first true) fun _ => σ.second true false) =
        D.pay1 c true (σ.first true) - D.M.Δθ * D.M.qL +
          D.δ * (D.p false * (z + D.M.Δθ * D.M.qH) + (1 - D.p false) * z) := by
      simp only [utility, cont, pay1, pay2, cost_true, cost_false, BasicModel.Δθ, hz, o1', o4']
      ring
    rw [this, o8] at h3
    rw [← h0] at e2 ⊢
    linarith
  · have e4 : z + D.M.Δθ * D.M.qH ≤ x := le_of_mul_le_mul_left e3 (mul_pos D.δ_pos h0)
    have e5 := mul_le_mul_of_nonneg_left e4 (mul_nonneg D.δ_pos.le (sub_nonneg.2 hlt.le))
    linarith

/-- **(8.14)-(8.15)** (Laffont-Martimort, p. 299) and `S'(qH) = θH`: the first-order conditions at
positive outputs, and the comparison with the first best. -/
theorem equation_8_14_8_15 (hp : D.p false < 1) :
    (0 < D.M.qSB → D.M.S' D.M.qSB = D.M.θH + D.M.ν / (1 - D.M.ν) * D.M.Δθ) ∧
    (0 < D.q2D → D.M.S' D.q2D = D.M.θH + (D.p false / (1 - D.p false) +
      D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ) ∧
    (0 < D.M.qH → D.M.S' D.M.qH = D.M.θH ∧ D.M.qSB < D.M.qH) ∧
    (0 < D.M.qH → 0 < D.p true ∨ 0 < D.p false → D.q2D < D.M.qH) := by
  refine ⟨fun h => BasicModel.equation_2_28 h,
    fun h => (D.M.surplus.output_iff_foc h).1 (q2D_spec hp),
    fun h => ⟨(BasicModel.equation_2_5 h).1 rfl, BasicModel.claim_2_downward.2 h⟩, fun h h' => ?_⟩
  refine D.M.surplus.output_strictAnti ?_ D.M.qH_spec (q2D_spec hp) h
  have h1 := D.p_nonneg false
  have h2 := D.p_nonneg true
  have h3 := sub_pos.2 hp
  have h4 := D.M.one_sub_ν_pos
  have h5 := D.M.ν_pos
  have h6 := D.M.Δθ_pos
  have : 0 < (D.p false / (1 - D.p false) +
      D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ := by
    refine mul_pos ?_ h6
    rcases h' with h' | h'
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  unfold c2; linarith

/-- **(8.10)-(8.13)** (Laffont-Martimort, pp. 298-299). In a direct mechanism with (8.7) and (8.8)
binding the first-period incentive constraints for truthful second reports are (8.10) and (8.11),
and participation in period 1 is (8.12) and (8.13). -/
theorem equation_8_10_8_13 {t1 q1 : Bool → ℝ} {q2 : Bool → Bool → ℝ} {c : Mechanism Bool Bool}
    (hc : c = ⟨t1, q1, fun i j => if j then D.M.θL * q2 i true + D.M.Δθ * q2 i false
      else D.M.θH * q2 i false, q2⟩) :
    (D.utility c true false id ≤ D.utility c true true id ↔
      D.pay1 c false false + D.M.Δθ * q1 false + D.δ * D.p true * D.M.Δθ * q2 false false ≤
        D.pay1 c true true + D.δ * D.p true * D.M.Δθ * q2 true false) ∧
    (D.utility c false true id ≤ D.utility c false false id ↔
      D.pay1 c true true - D.M.Δθ * q1 true + D.δ * D.p false * D.M.Δθ * q2 true false ≤
        D.pay1 c false false + D.δ * D.p false * D.M.Δθ * q2 false false) := by
  subst hc
  simp only [utility, cont, pay1, pay2, id, cost_true, cost_false, Bool.false_eq_true, ↓reduceIte,
    BasicModel.Δθ]
  constructor <;> constructor <;> intro h <;> linarith

variable (D) in
/-- **(8.9)** (Laffont-Martimort, p. 298): the principal's profit of period 2 when (8.7) and (8.8)
bind, as a function of the outputs. -/
def V2 (i : Bool) (x y : ℝ) : ℝ :=
  D.p i * (D.M.S x - D.M.θL * x) + (1 - D.p i) * (D.M.S y - D.M.θH * y) - D.p i * (D.M.Δθ * y)

/-- **(8.9)** (Laffont-Martimort, p. 298): in period 2 after the report `i`, whatever the transfers
that satisfy (8.7) and (8.8), the principal's profit is at most `V2`, with equality iff the
constraints bind (for draws of positive probability). -/
theorem equation_8_9 (i : Bool) {x y U2L U2H : ℝ} (h7 : 0 ≤ U2H) (h8 : U2H + D.M.Δθ * y ≤ U2L) :
    D.p i * (D.M.S x - D.M.θL * x - U2L) + (1 - D.p i) * (D.M.S y - D.M.θH * y - U2H) ≤
      D.V2 i x y ∧
    (U2H = 0 → U2L = D.M.Δθ * y →
      D.p i * (D.M.S x - D.M.θL * x - U2L) + (1 - D.p i) * (D.M.S y - D.M.θH * y - U2H) =
        D.V2 i x y) := by
  have h1 := mul_le_mul_of_nonneg_left h8 (D.p_nonneg i)
  unfold V2
  refine ⟨by linarith, ?_⟩
  rintro rfl rfl; ring

/-- **(8.16)** (Laffont-Martimort, p. 300), corrected. In every optimal mechanism the agent's
expected rent over both periods is
`Δθ (ν₁ qSB + δ (ν₁ ν₂(θL) q2D + (1 - ν₁) ν₂(θH) q2D))`, with the **distorted** output
`q2D = q̄₂(θ̄)` in both terms of period 2. -/
theorem equation_8_16 (hp : D.p false < 1) {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : D.RiskAverseEquilibrium c σ) (hq : D.EveryPeriod c σ) (h : D.profit c σ = D.value82) :
    D.M.ν * D.utility c true (σ.first true) (σ.second true) +
        (1 - D.M.ν) * D.utility c false (σ.first false) (σ.second false) =
      D.M.Δθ * (D.M.ν * D.M.qSB + D.δ * (D.M.ν * D.p true * D.q2D +
        (1 - D.M.ν) * D.p false * D.q2D)) := by
  obtain ⟨-, -, -, o7, o8, -⟩ := ((proposition_8_2 hp hc he hq).2).1 h
  rw [o7, o8]; ring

/-- **(8.16) as printed is false** (Laffont-Martimort, p. 300). It has the first-best output
`q̄₂(θ) = qH` in the first term of period 2. This exceeds the rent of every optimal mechanism,
because the first-period payment takes back the difference. -/
theorem equation_8_16_printed_false (hp : D.p false < 1) (hp' : 0 < D.p true) (hH : 0 < D.M.qH)
    {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg) (he : D.RiskAverseEquilibrium c σ)
    (hq : D.EveryPeriod c σ) (h : D.profit c σ = D.value82) :
    D.M.ν * D.utility c true (σ.first true) (σ.second true) +
        (1 - D.M.ν) * D.utility c false (σ.first false) (σ.second false) <
      D.M.Δθ * (D.M.ν * D.M.qSB + D.δ * (D.M.ν * D.p true * D.M.qH +
        (1 - D.M.ν) * D.p false * D.q2D)) := by
  rw [equation_8_16 hp hc he hq h]
  have h1 := (equation_8_14_8_15 hp).2.2.2 hH (Or.inl hp')
  have h2 := mul_lt_mul_of_pos_left h1
    (mul_pos (mul_pos D.M.Δθ_pos D.δ_pos) (mul_pos D.M.ν_pos hp'))
  linarith

/-- **(8.7)-(8.8) need not bind after an efficient first report** (Laffont-Martimort, p. 298). The
text says that they bind for every first report. When the condition of p. 300 holds strictly, the
principal can pay some of the efficient type's rent in period 2 instead of period 1: another optimal
mechanism gives a positive payoff to a second inefficient draw. After an inefficient first report
they do bind, by `proposition_8_2`. -/
theorem claim_8_period2_rents (hp : D.p false < 1)
    (h : D.δ * D.p true * (D.M.qH - D.q2D) < D.M.qSB) :
    ∃ c : Mechanism Bool Bool, c.Nonneg ∧ D.RiskAverseEquilibrium c truth ∧ D.EveryPeriod c truth ∧
      D.profit c truth = D.value82 ∧ 0 < D.pay2 c false true false := by
  have hr : 0 < D.rent1 := by
    have : D.rent1 = D.M.Δθ * (D.M.qSB - D.δ * D.p true * (D.M.qH - D.q2D)) := by
      unfold rent1; ring
    rw [this]; exact mul_pos D.M.Δθ_pos (sub_pos.2 h)
  have hy := div_pos hr D.δ_pos
  obtain ⟨h1, h2, h3⟩ := screen_optimal (D := D) hp (y := D.rent1 / D.δ) hy.le
    (by rw [mul_div_cancel₀ _ D.δ_pos.ne'])
  refine ⟨_, screen_nonneg hp _, h1, h2, h3, ?_⟩
  rw [(screen_pay (D := D) _).2.2.2.2.1]; simpa using hy

/-- **Independent draws** (Laffont-Martimort, p. 300): with `ν₂(θL) = ν₂(θH) = ν₁` the average of
the marginal surplus over the first report is that of the static second best, `θH + ν₁/(1 - ν₁)
Δθ`. -/
theorem claim_8_average_marginal_surplus (h1 : D.p true = D.M.ν) (h2 : D.p false = D.M.ν)
    (hH : 0 < D.M.qH) (h : 0 < D.q2D) :
    D.M.ν * D.M.S' D.M.qH + (1 - D.M.ν) * D.M.S' D.q2D =
      D.M.θH + D.M.ν / (1 - D.M.ν) * D.M.Δθ := by
  have hν := D.M.one_sub_ν_pos.ne'
  have hp : D.p false < 1 := h2 ▸ D.M.ν_lt
  rw [((equation_8_14_8_15 hp).2.2.1 hH).1, (equation_8_14_8_15 hp).2.1 h, h1, h2]
  field_simp; ring

/-- **Perfect correlation** (Laffont-Martimort, p. 300): with `ν₂(θH) = 0` and `ν₂(θL) = 1` the
second-period output after two inefficient draws is the static second best, as in Section 8.2.1. -/
theorem claim_8_perfect_limit (h1 : D.p true = 1) (h2 : D.p false = 0) : D.q2D = D.M.qSB := by
  have : D.c2 = D.M.cV := by
    unfold c2 BasicModel.cV; rw [h1, h2]; simp
  unfold q2D BasicModel.qSB; rw [this]

variable (D) in
/-- The smallest rent of period 1 that satisfies (8.10) with (8.13) binding. -/
def neededRent (x yL yH : ℝ) : ℝ := D.M.Δθ * x + D.δ * D.p true * D.M.Δθ * (yH - yL)

/-- **p. 300** (Laffont-Martimort): lowering the second-period output `yH = q̄₂(θ̄)` or raising
`yL = q̄₂(θ)` relaxes the incentive constraint (8.10) of the efficient type. -/
theorem claim_8_relax (h : 0 < D.p true) (x : ℝ) {yL yL' yH yH' : ℝ} (h1 : yL ≤ yL')
    (h2 : yH' ≤ yH) (h3 : yL < yL' ∨ yH' < yH) :
    D.neededRent x yL' yH' < D.neededRent x yL yH := by
  have k := mul_pos (mul_pos D.δ_pos h) D.M.Δθ_pos
  have : yH' - yL' < yH - yL := by rcases h3 with h3 | h3 <;> linarith
  have := mul_lt_mul_of_pos_left this k
  unfold neededRent; linarith

/-- The model with `S(q) = 2√q`, costs 1 and 2 and `ν₁ = 1/2`. -/
noncomputable def sqrtDyn (δ pL pH : ℝ) (h : 0 < δ) (h1 : 0 ≤ pL ∧ pL ≤ 1) (h2 : 0 ≤ pH ∧ pH ≤ 1) :
    DynModel :=
  ⟨BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num), δ, fun i => if i then pL else pH, h,
    fun i => by cases i <;> simp [h1.1, h2.1], fun i => by cases i <;> simp [h1.2, h2.2]⟩

/-- The outputs of `sqrtDyn`: `qL = 1`, `qH = 1/4`, `qSB = 1/9` and `q2D = 1/c²` with the virtual
cost `c` of (8.15). -/
theorem sqrtDyn_outputs {δ pL pH : ℝ} (h : 0 < δ) (h1 : 0 ≤ pL ∧ pL ≤ 1) (h2 : 0 ≤ pH ∧ pH ≤ 1)
    (h3 : pH < 1) :
    (sqrtDyn δ pL pH h h1 h2).M.qL = 1 ∧ (sqrtDyn δ pL pH h h1 h2).M.qH = 1 / 4 ∧
      (sqrtDyn δ pL pH h h1 h2).M.qSB = 1 / 9 ∧
      (sqrtDyn δ pL pH h h1 h2).c2 = 2 + (pH + pL) / (1 - pH) ∧
      (sqrtDyn δ pL pH h h1 h2).q2D = 1 / (2 + (pH + pL) / (1 - pH)) ^ 2 := by
  have key : ∀ {c : ℝ}, 0 < c → output (fun q => 2 * √q) c = 1 / c ^ 2 := fun hc =>
    (sqrtSurplus.1).output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have hc : (sqrtDyn δ pL pH h h1 h2).c2 = 2 + (pH + pL) / (1 - pH) := by
    have := (sub_pos.2 h3).ne'
    norm_num [c2, sqrtDyn, BasicModel.sqrtModel, BasicModel.Δθ]
    field_simp
  have hcV : (sqrtDyn δ pL pH h h1 h2).M.cV = 3 := by
    norm_num [BasicModel.cV, BasicModel.Δθ, sqrtDyn, BasicModel.sqrtModel]
  refine ⟨(key one_pos).trans (by norm_num), (key (c := 2) (by norm_num)).trans (by norm_num), ?_,
    hc, ?_⟩
  · unfold BasicModel.qSB; rw [hcV]; exact (key (c := 3) (by norm_num)).trans (by norm_num)
  · unfold q2D; rw [hc]
    exact key (add_pos_of_pos_of_nonneg two_pos
      (div_nonneg (add_nonneg h2.1 h1.1) (sub_nonneg.2 h2.2)))

/-- An instance of Proposition 8.2 with positive correlation: `ν₂(θL) = 3/4 > ν₂(θH) = 1/2`,
`δ = 1/2`. The condition of p. 300 and (8.11) hold. -/
theorem proposition_8_2_instance : ∃ D : DynModel, 0 < D.p false ∧ D.p false < D.p true ∧
    D.p true < 1 ∧ 0 < D.q2D ∧ D.RentCovers ∧ D.Equilibrium (D.screen 0) truth ∧
    D.profit (D.screen 0) truth = D.value82 := by
  set D := sqrtDyn (1 / 2) (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) with hD
  obtain ⟨-, e2, e3, -, e5⟩ := sqrtDyn_outputs (δ := 1 / 2) (pL := 3 / 4) (pH := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hD] at e2 e3 e5
  have p1 : D.p false = 1 / 2 := rfl
  have p2 : D.p true = 3 / 4 := rfl
  have p3 : D.δ = 1 / 2 := rfl
  have hr : D.RentCovers := by
    unfold RentCovers; rw [p2, p3, e2, e3, e5]; norm_num
  exact ⟨D, by rw [p1]; norm_num, by rw [p1, p2]; norm_num, by rw [p2]; norm_num,
    by rw [e5]; norm_num, hr, claim_8_11_slack (by rw [p1]; norm_num) (by rw [p1, p2]; norm_num),
    (proposition_8_2_attained (by rw [p1]; norm_num) hr).2.2⟩

/-- **(8.11) can bind** (Laffont-Martimort, p. 299: "we let the reader check"). With negative
correlation, `ν₂(θL) = 1/100 < ν₂(θH) = 1/2`, and `δ = 20`, the condition of p. 300 holds but the
contract of Proposition 8.2 violates (8.11), and no mechanism that is incentive compatible for a
risk-neutral agent reaches its value. -/
theorem claim_8_11_can_bind : ∃ D : DynModel, D.RentCovers ∧ ¬ D.Equilibrium (D.screen 0) truth ∧
    ∀ c : Mechanism Bool Bool, ∀ σ, c.Nonneg → D.Equilibrium c σ → D.EveryPeriod c σ →
      D.profit c σ < D.value82 := by
  set D := sqrtDyn 20 (1 / 100) (1 / 2) (by norm_num) (by norm_num) (by norm_num) with hD
  obtain ⟨e1, e2, e3, -, e5⟩ := sqrtDyn_outputs (δ := 20) (pL := 1 / 100) (pH := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hD] at e1 e2 e3 e5
  have p1 : D.p false = 1 / 2 := rfl
  have p2 : D.p true = 1 / 100 := rfl
  have p3 : D.δ = 20 := rfl
  have hp : D.p false < 1 := by rw [p1]; norm_num
  have hno : ¬ D.δ * (D.p false - D.p true) * (D.M.qH - D.q2D) ≤ D.M.qL - D.M.qSB := by
    rw [p1, p2, p3, e1, e2, e3, e5]; norm_num
  refine ⟨D, ?_, fun h => hno ((claim_8_11_iff hp).1 h), fun c σ hc he hq => ?_⟩
  · unfold RentCovers; rw [p2, p3, e2, e3, e5]; norm_num
  · refine lt_of_le_of_ne (proposition_8_2 hp hc he.riskAverse hq).1 fun h => hno ?_
    exact claim_8_11_necessary hp (by rw [p2]; norm_num) hc he hq h

end DynModel

end Incentives.FullCommitment
