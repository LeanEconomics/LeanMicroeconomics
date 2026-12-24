/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.RepeatedScreening

/-!
# Independent types

Laffont and Martimort, Section 8.2.2 (pp. 296-297). The costs of the two periods are independent
and the risk-neutral agent accepts the contract when he knows the first one.

* `claim_8_independent`: against all long-term mechanisms, period 1 has the outputs of interim
  contracting (`qL`, `qSB`) and period 2 those of ex ante contracting, the first best (`qL`, `qH`).
  The expected rent is `ν Δθ qSB`.
* `claim_8_independent_attained`: the optimum exists, also when the agent may leave before period 2
  if the continuation gives him a negative expected payoff (the Remark on p. 296).
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

namespace DynModel

variable {A B : Type*} {D : DynModel}

theorem cost_true (D : DynModel) : D.cost true = D.M.θL := rfl

theorem cost_false (D : DynModel) : D.cost false = D.M.θH := rfl

variable (D) in
/-- The value of the optimal contract with independent types: interim contracting in period 1 and
ex ante contracting in period 2. -/
noncomputable def valueIndep : ℝ :=
  D.M.ν * (D.M.S D.M.qL - D.M.θL * D.M.qL) + (1 - D.M.ν) * (D.M.S D.M.qSB - D.M.cV * D.M.qSB) +
    D.δ * (D.p true * (D.M.S D.M.qL - D.M.θL * D.M.qL) +
      (1 - D.p true) * (D.M.S D.M.qH - D.M.θH * D.M.qH))

/-- The profit falls short of the value by losses of social value and slacks. -/
theorem independent_profit (hind : D.p false = D.p true) (c : Mechanism A B) (σ : Play A B) :
    D.valueIndep - D.profit c σ =
      D.M.ν * D.loss D.M.θL (out1 c σ true) + (1 - D.M.ν) * D.loss D.M.cV (out1 c σ false) +
      D.δ * (D.M.ν * (D.p true * D.loss D.M.θL (out2 c σ true true) +
          (1 - D.p true) * D.loss D.M.θH (out2 c σ true false)) +
        (1 - D.M.ν) * (D.p true * D.loss D.M.θL (out2 c σ false true) +
          (1 - D.p true) * D.loss D.M.θH (out2 c σ false false))) +
      D.M.ν * (D.utility c true (σ.first true) (σ.second true) -
        D.utility c true (σ.first false) (σ.second false)) +
      D.utility c false (σ.first false) (σ.second false) := by
  have := D.M.one_sub_ν_pos.ne'
  simp only [valueIndep, utility, cont, profit, loss, pay1, pay2, cost_true, cost_false, hind, out1,
    out2, BasicModel.qL, BasicModel.qH, BasicModel.qSB, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- A product of nonnegative factors vanishes; the factor vanishes if the weight is positive. -/
theorem weight_zero {w x : ℝ} (h : w * x = 0) (hw : 0 < w) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left hw.ne'

/-- **Section 8.2.2** (Laffont-Martimort, p. 296), against **all** long-term mechanisms. With
independent types no mechanism with nonnegative outputs that the agent accepts at the interim stage
earns more than `valueIndep`. It earns that iff period 1 has the outputs `qL` and `qSB` of the
static interim contract, period 2 has the first-best outputs `qL` and `qH` after either first type
(where they have positive probability), the efficient first type has the expected rent `Δθ qSB` and
the inefficient first type none. The expected rent is then `ν Δθ qSB`. -/
theorem claim_8_independent (hind : D.p false = D.p true) {c : Mechanism A B} {σ : Play A B}
    (hc : c.Nonneg) (he : D.Equilibrium c σ) (hp : D.Interim c σ) :
    D.profit c σ ≤ D.valueIndep ∧
    (D.profit c σ = D.valueIndep ↔
      (out1 c σ true = D.M.qL ∧ out1 c σ false = D.M.qSB) ∧
      (0 < D.p true → ∀ i, out2 c σ i true = D.M.qL) ∧
      (D.p true < 1 → ∀ i, out2 c σ i false = D.M.qH) ∧
      D.utility c true (σ.first true) (σ.second true) = D.M.Δθ * D.M.qSB ∧
      D.utility c false (σ.first false) (σ.second false) = 0) := by
  have hcV : D.M.θL ≤ D.M.cV := (D.M.θ_lt.trans D.M.θH_lt_cV).le
  have hH : D.M.θL ≤ D.M.θH := D.M.θ_lt.le
  have hid := independent_profit hind c σ
  have h0 := he true (σ.first false) (σ.second false)
  have hF := hp false
  have hm : D.utility c true (σ.first false) (σ.second false) =
      D.utility c false (σ.first false) (σ.second false) + D.M.Δθ * out1 c σ false := by
    simp only [utility, cont, pay1, pay2, cost_true, cost_false, hind, out1, BasicModel.Δθ]
    ring
  rw [hm] at hid h0
  have hν := D.M.ν_pos
  have hν' := D.M.one_sub_ν_pos
  have hδ := D.δ_pos
  have p0 := D.p_nonneg true
  have p1 := sub_nonneg.2 (D.p_le_one true)
  have n1 : 0 ≤ D.loss D.M.θL (out1 c σ true) := loss_nonneg le_rfl (hc.1 _)
  have n2 : 0 ≤ D.loss D.M.cV (out1 c σ false) := loss_nonneg hcV (hc.1 _)
  have m1 : ∀ i, 0 ≤ D.loss D.M.θL (out2 c σ i true) := fun i => loss_nonneg le_rfl (hc.2 _ _)
  have m2 : ∀ i, 0 ≤ D.loss D.M.θH (out2 c σ i false) := fun i => loss_nonneg hH (hc.2 _ _)
  have e1 : ∀ i, D.loss D.M.θL (out2 c σ i true) = 0 ↔ out2 c σ i true = D.M.qL := fun i =>
    loss_eq_zero le_rfl (hc.2 _ _)
  have e2 : ∀ i, D.loss D.M.θH (out2 c σ i false) = 0 ↔ out2 c σ i false = D.M.qH := fun i =>
    loss_eq_zero hH (hc.2 _ _)
  have t1 := mul_nonneg hν.le n1
  have t2 := mul_nonneg hν'.le n2
  have a1 := mul_nonneg p0 (m1 true)
  have a2 := mul_nonneg p1 (m2 true)
  have a3 := mul_nonneg p0 (m1 false)
  have a4 := mul_nonneg p1 (m2 false)
  have t3 := mul_nonneg hδ.le (add_nonneg (mul_nonneg hν.le (add_nonneg a1 a2))
    (mul_nonneg hν'.le (add_nonneg a3 a4)))
  have t4 := mul_nonneg hν.le (sub_nonneg.2 h0)
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have z1 := weight_zero (by linarith) hν (x := D.loss D.M.θL (out1 c σ true))
    have z2 := weight_zero (by linarith) hν' (x := D.loss D.M.cV (out1 c σ false))
    have z3 := weight_zero (le_antisymm (by linarith) t3) hδ
    have z4 := weight_zero (le_antisymm (by linarith) t4) hν
    have b1 := mul_nonneg hν.le (add_nonneg a1 a2)
    have b2 := mul_nonneg hν'.le (add_nonneg a3 a4)
    have y1 := weight_zero (le_antisymm (by linarith) b1) hν
    have y2 := weight_zero (le_antisymm (by linarith) b2) hν'
    have o1 := (loss_eq_zero le_rfl (hc.1 _)).1 z1
    have o2 := (loss_eq_zero hcV (hc.1 _)).1 z2
    refine ⟨⟨o1, o2⟩, fun hp' i => ?_, fun hp' i => ?_, ?_, by linarith⟩
    · cases i
      · exact (e1 _).1 (weight_zero (by linarith) hp')
      · exact (e1 _).1 (weight_zero (by linarith) hp')
    · cases i
      · exact (e2 _).1 (weight_zero (by linarith) (sub_pos.2 hp'))
      · exact (e2 _).1 (weight_zero (by linarith) (sub_pos.2 hp'))
    · have : out1 c σ false = D.M.qSB := o2
      rw [this] at z4; linarith
  · rintro ⟨⟨o1, o2⟩, o3, o4, o5, o6⟩
    have k1 : ∀ i, D.p true * D.loss D.M.θL (out2 c σ i true) = 0 := fun i => by
      rcases p0.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e1 _).2 (o3 h i), mul_zero]
    have k2 : ∀ i, (1 - D.p true) * D.loss D.M.θH (out2 c σ i false) = 0 := fun i => by
      rcases p1.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e2 _).2 (o4 (sub_pos.1 h) i), mul_zero]
    have k3 := (loss_eq_zero (D := D) le_rfl (hc.1 _)).2 o1
    have k4 := (loss_eq_zero (D := D) hcV (hc.1 _)).2 o2
    change D.loss D.M.θL (out1 c σ true) = 0 at k3
    change D.loss D.M.cV (out1 c σ false) = 0 at k4
    rw [k1, k1, k2, k2, k3, k4, o5, o6, o2] at hid
    linarith

variable (D) in
/-- The static second-best menu in period 1, followed in period 2 by the first-best outputs with
transfers whose expected rent is zero. -/
noncomputable def sellSecond : Mechanism Bool Bool where
  t1 i := if i then D.M.θL * D.M.qL + D.M.Δθ * D.M.qSB else D.M.θH * D.M.qSB
  q1 i := if i then D.M.qL else D.M.qSB
  t2 _ j := if j then D.M.θL * D.M.qL + (1 - D.p true) * (D.M.Δθ * D.M.qH)
    else D.M.θH * D.M.qH - D.p true * (D.M.Δθ * D.M.qH)
  q2 _ j := if j then D.M.qL else D.M.qH

/-- **Section 8.2.2** (Laffont-Martimort, p. 296), existence, and the Remark on the same page. The
contract `sellSecond` is truthful and optimal. The agent's expected payoff of period 2 is zero after
every report, so the result is the same when a risk-neutral agent can leave before period 2. -/
theorem claim_8_independent_attained (hind : D.p false = D.p true) :
    D.sellSecond.Nonneg ∧ D.Equilibrium D.sellSecond truth ∧ D.Interim D.sellSecond truth ∧
      (∀ i, D.cont D.sellSecond i i id = 0) ∧ D.profit D.sellSecond truth = D.valueIndep := by
  have hΔ := D.M.Δθ_pos
  have hsL := mul_nonneg hΔ.le (sub_nonneg.2 (BasicModel.qSB_lt_qL (M := D.M)).1)
  have hHL := mul_nonneg hΔ.le (sub_nonneg.2 (BasicModel.claim_2_firstBest_order (M := D.M)).1)
  have hs := mul_nonneg hΔ.le D.M.qSB_nonneg
  have hθ : D.M.Δθ = D.M.θH - D.M.θL := rfl
  have hHL' := hHL
  rw [hθ] at hHL'
  have hn : D.sellSecond.Nonneg := by
    refine ⟨fun a => ?_, fun a b => ?_⟩
    · cases a <;> simp [sellSecond, D.M.qL_nonneg, D.M.qSB_nonneg]
    · cases b <;> simp [sellSecond, D.M.qL_nonneg, D.M.qH_nonneg]
  have hcont : ∀ i a, D.cont D.sellSecond i a id = 0 := by
    intro i a
    have : D.p i = D.p true := by cases i; exacts [hind, rfl]
    simp only [cont, pay2, sellSecond, id, this, cost_true, cost_false,
      Bool.false_eq_true, ↓reduceIte]
    ring
  have h1 : ∀ i a, D.pay1 D.sellSecond i a = if i then (if a then D.M.Δθ * D.M.qSB
      else D.M.Δθ * D.M.qSB) else (if a then D.M.Δθ * D.M.qSB - D.M.Δθ * D.M.qL else 0) := by
    intro i a
    cases i <;> cases a <;> simp only [pay1, sellSecond, cost_true, cost_false,
      Bool.false_eq_true, ↓reduceIte, hθ] <;> ring
  have he : D.Equilibrium D.sellSecond truth := by
    refine equilibrium_of_truth D (fun j a b => ?_) fun i a => ?_
    · cases j <;> cases b <;> simp only [pay2, sellSecond, cost_true, cost_false,
        Bool.false_eq_true, ↓reduceIte, hθ] <;> linarith
    · simp only [utility, hcont, mul_zero, add_zero, h1]
      cases i <;> cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hu : ∀ i, D.utility D.sellSecond i (truth.first i) (truth.second i) =
      if i then D.M.Δθ * D.M.qSB else 0 := by
    intro i
    have : D.utility D.sellSecond i (truth.first i) (truth.second i) =
      D.pay1 D.sellSecond i i + D.δ * D.cont D.sellSecond i i id := rfl
    rw [this, hcont, h1]; cases i <;> simp
  have hi : D.Interim D.sellSecond truth := by
    intro i; rw [hu]; cases i <;> simp [hs]
  refine ⟨hn, he, hi, fun i => hcont i i, ((claim_8_independent hind hn he hi).2).2 ?_⟩
  refine ⟨⟨by simp [out1, sellSecond, truth], by simp [out1, sellSecond, truth]⟩,
    fun _ i => by simp [out2, sellSecond, truth], fun _ i => by simp [out2, sellSecond, truth],
    ?_, ?_⟩
  · simpa using hu true
  · simpa using hu false

end DynModel

end Incentives.FullCommitment
