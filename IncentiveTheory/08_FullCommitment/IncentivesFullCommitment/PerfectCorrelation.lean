/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.RepeatedScreening

/-!
# Perfectly correlated types

Laffont and Martimort, Section 8.2.1 (pp. 293-295). The type is the same in both periods.

* `proposition_8_1`: no mechanism, however it uses the history, earns more than twice the static
  optimum (`1 + δ` times), and the mechanisms that reach this value are characterised.
* `proposition_8_1_attained`, `claim_8_repeated_tariff`: the static contract repeated twice reaches
  it, as a direct mechanism and as a nonlinear tariff `t₁(q₁), t₂(q₁, q₂)`.
* `equation_8_1_8_2`: the incentive constraints (8.1)-(8.2).
* `claim_8_rent_timing`: Remark 1, the timing of the rents is not determined.
* `claim_8_remark_2`, `claim_8_remark_2_printed_false`: Remark 2. With participation in every
  period the outputs are the same. The inefficient type's rents are then determined, but, against
  the text, those of the efficient type are not.
* `claim_8_commitment`: the contract is not sequentially optimal, and undoing it would destroy
  incentives.
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

/-- **Section 8.2.1** (Laffont-Martimort, p. 293): the second cost equals the first one. -/
def perfect (M : BasicModel) (δ : ℝ) (hδ : 0 < δ) : DynModel :=
  ⟨M, δ, fun i => if i then 1 else 0, hδ, fun i => by cases i <;> simp,
    fun i => by cases i <;> simp⟩

namespace DynModel

variable {A B : Type*} {M : BasicModel} {δ : ℝ} {hδ : 0 < δ}

@[simp] theorem perfect_cost_true : (perfect M δ hδ).cost true = M.θL := rfl
@[simp] theorem perfect_cost_false : (perfect M δ hδ).cost false = M.θH := rfl
@[simp] theorem perfect_M : (perfect M δ hδ).M = M := rfl
@[simp] theorem perfect_δ : (perfect M δ hδ).δ = δ := rfl
@[simp] theorem perfect_p_true : (perfect M δ hδ).p true = 1 := rfl
@[simp] theorem perfect_p_false : (perfect M δ hδ).p false = 0 := rfl

/-- With perfect correlation the payoff of type `i` from `a`, `b` is
`t₁ - θ q₁ + δ (t₂ - θ q₂)` (p. 293). -/
theorem perfect_utility (c : Mechanism A B) (i : Bool) (a : A) (ρ : Bool → B) :
    (perfect M δ hδ).utility c i a ρ =
      (perfect M δ hδ).pay1 c i a + δ * (perfect M δ hδ).pay2 c i a (ρ i) := by
  cases i <;> simp [utility, cont, perfect]

/-- **(8.1)-(8.2)** (Laffont-Martimort, p. 294). In a direct mechanism that does not use the second
report, truth-telling is optimal iff the rents satisfy the two printed constraints. -/
theorem equation_8_1_8_2 (t1 q1 t2 q2 : Bool → ℝ) :
    (perfect M δ hδ).Equilibrium (⟨t1, q1, fun i _ => t2 i, fun i _ => q2 i⟩ : Mechanism Bool Bool)
        truth ↔
      (t1 false - M.θH * q1 false + δ * (t2 false - M.θH * q2 false)) +
          M.Δθ * (q1 false + δ * q2 false) ≤
        t1 true - M.θL * q1 true + δ * (t2 true - M.θL * q2 true) ∧
      (t1 true - M.θL * q1 true + δ * (t2 true - M.θL * q2 true)) -
          M.Δθ * (q1 true + δ * q2 true) ≤
        t1 false - M.θH * q1 false + δ * (t2 false - M.θH * q2 false) := by
  constructor
  · intro h
    have h1 := h true false id
    have h2 := h false true id
    simp only [perfect_utility, pay1, pay2, perfect_cost_true, perfect_cost_false,
      truth, id] at h1 h2
    unfold BasicModel.Δθ
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ i a ρ
    unfold BasicModel.Δθ at h1 h2
    simp only [perfect_utility, pay1, pay2, truth, id]
    cases i <;> cases a <;> simp only [perfect_cost_true, perfect_cost_false] <;>
      linarith

variable (M δ) in
/-- `(1 + δ)` times the value of the optimal static contract (Proposition 2.1). -/
noncomputable def value81 : ℝ :=
  (1 + δ) * (M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB))

/-- The value is `1 + δ` times the payoff of the static optimum of Chapter 2. -/
theorem value81_eq {m : Menu ℝ} (hm : M.Optimal m) : value81 M δ = (1 + δ) * M.payoff m := by
  rw [BasicModel.proposition_2_1_optimal_iff.1 hm, BasicModel.equation_2_19]
  have := M.one_sub_ν_pos.ne'
  simp only [value81, BasicModel.sbMenu, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- The profit falls short of the static value by losses of social value and slacks. -/
theorem perfect_profit (c : Mechanism A B) (σ : Play A B) :
    value81 M δ - (perfect M δ hδ).profit c σ =
      M.ν * ((perfect M δ hδ).loss M.θL (out1 c σ true) +
        δ * (perfect M δ hδ).loss M.θL (out2 c σ true true)) +
      (1 - M.ν) * ((perfect M δ hδ).loss M.cV (out1 c σ false) +
        δ * (perfect M δ hδ).loss M.cV (out2 c σ false false)) +
      M.ν * ((perfect M δ hδ).utility c true (σ.first true) (σ.second true) -
        (perfect M δ hδ).utility c true (σ.first false) fun _ => σ.second false false) +
      (perfect M δ hδ).utility c false (σ.first false) (σ.second false) := by
  have := M.one_sub_ν_pos.ne'
  simp only [perfect_utility, value81, profit, loss, pay1, pay2, perfect_cost_true,
    perfect_cost_false, perfect_M, perfect_δ, perfect_p_true, perfect_p_false, out1, out2,
    BasicModel.qL, BasicModel.qSB, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- **Proposition 8.1** (Laffont-Martimort, pp. 294-295), against **all** long-term mechanisms. With
perfectly correlated types no mechanism with nonnegative outputs that the agent accepts gives more
than `1 + δ` times the static optimum. It gives exactly that iff the efficient type produces `qL`
in both periods, the inefficient type `qSB` in both periods, the efficient type is indifferent to
mimicking, that is, has the rent `Δθ (1 + δ) qSB`, and the inefficient type has no rent. -/
theorem proposition_8_1 {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : (perfect M δ hδ).Equilibrium c σ) (hp : (perfect M δ hδ).Interim c σ) :
    (perfect M δ hδ).profit c σ ≤ value81 M δ ∧
    ((perfect M δ hδ).profit c σ = value81 M δ ↔
      (out1 c σ true = M.qL ∧ out2 c σ true true = M.qL) ∧
      (out1 c σ false = M.qSB ∧ out2 c σ false false = M.qSB) ∧
      (perfect M δ hδ).utility c true (σ.first true) (σ.second true) =
        M.Δθ * ((1 + δ) * M.qSB) ∧
      (perfect M δ hδ).utility c false (σ.first false) (σ.second false) = 0) := by
  set D := perfect M δ hδ with hD
  have hcV : M.θL ≤ M.cV := (M.θ_lt.trans M.θH_lt_cV).le
  have n1 : 0 ≤ D.loss M.θL (out1 c σ true) := loss_nonneg le_rfl (hc.1 _)
  have n2 : 0 ≤ D.loss M.θL (out2 c σ true true) := loss_nonneg le_rfl (hc.2 _ _)
  have n3 : 0 ≤ D.loss M.cV (out1 c σ false) := loss_nonneg hcV (hc.1 _)
  have n4 : 0 ≤ D.loss M.cV (out2 c σ false false) := loss_nonneg hcV (hc.2 _ _)
  have e1 : D.loss M.θL (out1 c σ true) = 0 ↔ out1 c σ true = M.qL := loss_eq_zero le_rfl (hc.1 _)
  have e2 : D.loss M.θL (out2 c σ true true) = 0 ↔ out2 c σ true true = M.qL :=
    loss_eq_zero le_rfl (hc.2 _ _)
  have e3 : D.loss M.cV (out1 c σ false) = 0 ↔ out1 c σ false = M.qSB :=
    loss_eq_zero hcV (hc.1 _)
  have e4 : D.loss M.cV (out2 c σ false false) = 0 ↔ out2 c σ false false = M.qSB :=
    loss_eq_zero hcV (hc.2 _ _)
  have h0 := he true (σ.first false) fun _ => σ.second false false
  have hH := hp false
  have hid := perfect_profit (M := M) (hδ := hδ) c σ
  rw [← hD] at hid
  -- the payoff from mimicking
  have hm : (D.utility c true (σ.first false) fun _ => σ.second false false) =
      D.utility c false (σ.first false) (σ.second false) +
        M.Δθ * (out1 c σ false + δ * out2 c σ false false) := by
    simp only [hD, perfect_utility, pay1, pay2, perfect_cost_true, perfect_cost_false, out1, out2,
      BasicModel.Δθ]
    ring
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  set s := D.utility c true (σ.first true) (σ.second true) with hs
  set u := D.utility c false (σ.first false) (σ.second false) with hu
  rw [hm] at hid h0
  set l1 := D.loss M.θL (out1 c σ true)
  set l2 := D.loss M.θL (out2 c σ true true)
  set l3 := D.loss M.cV (out1 c σ false)
  set l4 := D.loss M.cV (out2 c σ false false)
  have t1 := mul_nonneg hν.le (add_nonneg n1 (mul_nonneg hδ.le n2))
  have t2 := mul_nonneg hν'.le (add_nonneg n3 (mul_nonneg hδ.le n4))
  have t3 := mul_nonneg hν.le (sub_nonneg.2 h0)
  refine ⟨by linarith, ⟨fun h => ?_, ?_⟩⟩
  · have z1 : l1 + δ * l2 = 0 := by
      have : M.ν * (l1 + δ * l2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hν.ne'
    have z2 : l3 + δ * l4 = 0 := by
      have : (1 - M.ν) * (l3 + δ * l4) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hν'.ne'
    have z3 : s - (u + M.Δθ * (out1 c σ false + δ * out2 c σ false false)) = 0 := by
      have : M.ν * (s - (u + M.Δθ * (out1 c σ false + δ * out2 c σ false false))) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left hν.ne'
    have z4 : u = 0 := by linarith
    have k2 := mul_nonneg hδ.le n2
    have k4 := mul_nonneg hδ.le n4
    have w2 : l2 = 0 := (mul_eq_zero.1 (by linarith : δ * l2 = 0)).resolve_left hδ.ne'
    have w4 : l4 = 0 := (mul_eq_zero.1 (by linarith : δ * l4 = 0)).resolve_left hδ.ne'
    have o3 := e3.1 (by linarith)
    have o4 := e4.1 w4
    refine ⟨⟨e1.1 (by linarith), e2.1 w2⟩, ⟨o3, o4⟩, ?_, z4⟩
    rw [z4, o3, o4] at z3; linarith
  · rintro ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5, o6⟩
    have : value81 M δ - D.profit c σ = 0 := by
      rw [hid, e1.2 o1, e2.2 o2, e3.2 o3, e4.2 o4, o5, o6, o3, o4]; ring
    linarith

variable (M) in
/-- The direct mechanism that repeats the static optimal menu, with the efficient type's rent
`x` in period 1 and `y` in period 2. -/
noncomputable def repeated (x y : ℝ) : Mechanism Bool Bool where
  t1 i := if i then M.θL * M.qL + x else M.θH * M.qSB
  q1 i := if i then M.qL else M.qSB
  t2 i _ := if i then M.θL * M.qL + y else M.θH * M.qSB
  q2 i _ := if i then M.qL else M.qSB

theorem repeated_nonneg (x y : ℝ) : (repeated M x y).Nonneg := by
  refine ⟨fun a => ?_, fun a b => ?_⟩ <;> cases a <;>
    simp [repeated, M.qL_nonneg, M.qSB_nonneg]

/-- Any split `x + δ y = Δθ (1 + δ) qSB` of the efficient type's rent over the periods gives an
optimal contract. -/
theorem repeated_optimal {x y : ℝ} (hxy : x + δ * y = M.Δθ * ((1 + δ) * M.qSB)) :
    (perfect M δ hδ).Equilibrium (repeated M x y) truth ∧
      (perfect M δ hδ).Interim (repeated M x y) truth ∧
      (perfect M δ hδ).profit (repeated M x y) truth = value81 M δ := by
  have hord : M.qSB ≤ M.qL := M.qSB_lt_qL.1
  have hΔ := M.Δθ_pos
  have he : (perfect M δ hδ).Equilibrium (repeated M x y) truth := by
    refine (equation_8_1_8_2 (fun i => if i then M.θL * M.qL + x else M.θH * M.qSB)
      (fun i => if i then M.qL else M.qSB) (fun i => if i then M.θL * M.qL + y else M.θH * M.qSB)
      (fun i => if i then M.qL else M.qSB)).2 ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := mul_nonneg hΔ.le (mul_nonneg (by linarith : 0 ≤ 1 + δ) (sub_nonneg.2 hord))
    constructor <;> nlinarith
  have hu : ∀ i, (perfect M δ hδ).utility (repeated M x y) i (truth.first i) (truth.second i) =
      if i then M.Δθ * ((1 + δ) * M.qSB) else 0 := by
    intro i
    cases i <;> simp only [perfect_utility, pay1, pay2, truth, id, repeated,
      perfect_cost_true, perfect_cost_false, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hi : (perfect M δ hδ).Interim (repeated M x y) truth := by
    intro i
    rw [hu i]
    cases i
    · simp
    · simp only [ite_true]
      exact mul_nonneg hΔ.le (mul_nonneg (by linarith) M.qSB_nonneg)
  refine ⟨he, hi, ((proposition_8_1 (repeated_nonneg x y) he hi).2).2 ?_⟩
  refine ⟨by simp [out1, out2, repeated, truth], by simp [out1, out2, repeated, truth], ?_, ?_⟩
  · simpa using hu true
  · simpa using hu false

/-- **Proposition 8.1** (Laffont-Martimort, p. 294), existence: the optimal static contract of
Proposition 2.1 repeated in each period is accepted, truthful and optimal. -/
theorem proposition_8_1_attained :
    (perfect M δ hδ).Equilibrium (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth ∧
      (perfect M δ hδ).Interim (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth ∧
      (perfect M δ hδ).profit (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth = value81 M δ ∧
      (∀ i j, (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)).t1 i =
          (if i then M.sbMenu.te else M.sbMenu.ti) ∧
        (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)).t2 i j =
          (if i then M.sbMenu.te else M.sbMenu.ti)) := by
  obtain ⟨h1, h2, h3⟩ := repeated_optimal (M := M) (hδ := hδ) (x := M.Δθ * M.qSB)
    (y := M.Δθ * M.qSB) (by ring)
  exact ⟨h1, h2, h3, fun i j => ⟨rfl, rfl⟩⟩

/-- **(8.5)** (Laffont-Martimort, p. 295): at a positive output the common output of both periods
solves `S'(q) = θH + ν/(1 - ν) Δθ`, and it is below the first best. -/
theorem equation_8_5 (h : 0 < M.qSB) :
    M.S' M.qSB = M.θH + M.ν / (1 - M.ν) * M.Δθ ∧ M.qSB < M.qH ∧ M.S' M.qL = M.θL := by
  have h2 : 0 < M.qH := h.trans_le BasicModel.claim_2_downward.1
  have h3 : 0 < M.qL := h.trans_le BasicModel.qSB_lt_qL.1
  exact ⟨BasicModel.equation_2_28 h, BasicModel.claim_2_downward.2 h2,
    (BasicModel.equation_2_4 h3).1 rfl⟩

variable (M) in
open Classical in
/-- The static nonlinear tariff: the transfers of the optimal menu at its two outputs and no
payment for any other output. -/
noncomputable def tariff (q : ℝ) : ℝ :=
  if q = M.qL then M.sbMenu.te else if q = M.qSB then M.sbMenu.ti else 0

/-- Facing the static tariff each type's best output is the one intended for it. -/
theorem tariff_best {q : ℝ} (hq : 0 ≤ q) :
    tariff M q - M.θL * q ≤ tariff M M.qL - M.θL * M.qL ∧
      tariff M q - M.θH * q ≤ tariff M M.qSB - M.θH * M.qSB ∧
      tariff M M.qL = M.sbMenu.te ∧ tariff M M.qSB = M.sbMenu.ti := by
  have hΔ := M.Δθ_pos
  have hs := M.qSB_nonneg
  have hL := M.qL_nonneg
  have k := mul_nonneg hΔ.le hs
  have o := mul_nonneg hΔ.le (sub_nonneg.2 M.qSB_lt_qL.1)
  have e1 : tariff M M.qL = M.sbMenu.te := by simp [tariff]
  have e2 : tariff M M.qSB = M.sbMenu.ti := by
    by_cases h : M.qSB = M.qL
    · have h0 : M.qL = 0 := by
        by_contra hne
        exact (M.qSB_lt_qL.2 (lt_of_le_of_ne hL (Ne.symm hne))).ne h
      rw [h, e1]; simp [BasicModel.sbMenu, h, h0]
    · simp [tariff, h]
  refine ⟨?_, ?_, e1, e2⟩
  · rw [e1]
    unfold tariff
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]; simp only [BasicModel.sbMenu, BasicModel.Δθ] at *; linarith
    · have := mul_nonneg M.θL_pos.le hq
      simp only [BasicModel.sbMenu]; linarith
  · rw [e2]
    unfold tariff
    split_ifs with h1 h2
    · rw [h1]; simp only [BasicModel.sbMenu, BasicModel.Δθ] at *; linarith
    · rw [h2]
    · have := mul_nonneg M.θH_pos.le hq
      simp only [BasicModel.sbMenu]; linarith

/-- **The nonlinear tariffs of p. 293** (Laffont-Martimort). The optimum is also reached when the
principal offers the same static tariff in each period and the agent chooses any nonnegative
outputs `q₁` and `q₂`: messages are outputs. -/
theorem claim_8_repeated_tariff :
    ∃ (c : Mechanism {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q})
      (σ : Play {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q}),
      (∀ a b, c.q1 a = a ∧ c.q2 a b = b ∧ c.t1 a = tariff M a ∧ c.t2 a b = tariff M b) ∧
      (perfect M δ hδ).Equilibrium c σ ∧ (perfect M δ hδ).Interim c σ ∧
      (perfect M δ hδ).profit c σ = value81 M δ := by
  set c : Mechanism {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q} :=
    ⟨fun a => tariff M a, fun a => a, fun _ b => tariff M b, fun _ b => b⟩ with hc
  set qq : Bool → {q : ℝ // 0 ≤ q} := fun i =>
    if i then ⟨M.qL, M.qL_nonneg⟩ else ⟨M.qSB, M.qSB_nonneg⟩ with hqq
  set σ : Play {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q} := ⟨qq, fun i _ => qq i⟩ with hσ
  obtain ⟨-, -, e1, e2⟩ := tariff_best (M := M) M.qL_nonneg
  have he : (perfect M δ hδ).Equilibrium c σ := by
    intro i a ρ
    have k1 := tariff_best (M := M) a.2
    have k2 := tariff_best (M := M) (ρ i).2
    simp only [perfect_utility, pay1, pay2, hc, hσ, hqq]
    cases i <;> simp only [perfect_cost_true, perfect_cost_false]
    · exact add_le_add k1.2.1 (mul_le_mul_of_nonneg_left k2.2.1 hδ.le)
    · exact add_le_add k1.1 (mul_le_mul_of_nonneg_left k2.1 hδ.le)
  have hu : ∀ i, (perfect M δ hδ).utility c i (σ.first i) (σ.second i) =
      if i then M.Δθ * ((1 + δ) * M.qSB) else 0 := by
    intro i
    cases i <;> simp only [perfect_utility, pay1, pay2, hc, hσ, hqq,
      perfect_cost_true, perfect_cost_false, Bool.false_eq_true, ↓reduceIte, e1, e2,
      BasicModel.sbMenu] <;> ring
  have hi : (perfect M δ hδ).Interim c σ := by
    intro i
    rw [hu i]
    cases i
    · simp
    · simp only [ite_true]
      exact mul_nonneg M.Δθ_pos.le (mul_nonneg (by linarith) M.qSB_nonneg)
  refine ⟨c, σ, fun a b => ⟨rfl, rfl, rfl, rfl⟩, he, hi, ?_⟩
  refine ((proposition_8_1 ⟨fun a => a.2, fun _ b => b.2⟩ he hi).2).2
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simpa using hu true
  · simpa using hu false

/-- **Remark 1** (Laffont-Martimort, p. 295): the intertemporal distribution of the rents is not
determined. For every number `x` there is an optimal contract that gives the efficient type the
rent `x` in period 1. -/
theorem claim_8_rent_timing (x : ℝ) : ∃ c : Mechanism Bool Bool, c.Nonneg ∧
    (perfect M δ hδ).Equilibrium c truth ∧ (perfect M δ hδ).Interim c truth ∧
    (perfect M δ hδ).profit c truth = value81 M δ ∧ (perfect M δ hδ).pay1 c true true = x := by
  obtain ⟨h1, h2, h3⟩ := repeated_optimal (M := M) (hδ := hδ) (x := x)
    (y := (M.Δθ * ((1 + δ) * M.qSB) - x) / δ) (by field_simp; ring)
  exact ⟨_, repeated_nonneg _ _, h1, h2, h3, by simp [pay1, repeated]⟩

/-- **Remark 2** (Laffont-Martimort, p. 295), corrected. When the agent's payoff must be nonnegative
in each period, the value and the outputs are those of Proposition 8.1. An accepted contract is
optimal iff its outputs are those of Proposition 8.1, the inefficient type gets zero in **each**
period, and the efficient type's payoffs `U₁`, `U₂` satisfy `U₁ + δ U₂ = Δθ (1 + δ) qSB`. Only this
sum is determined for the efficient type. -/
theorem claim_8_remark_2 {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : (perfect M δ hδ).Equilibrium c σ) (hp : (perfect M δ hδ).EveryPeriod c σ) :
    (perfect M δ hδ).profit c σ ≤ value81 M δ ∧
    ((perfect M δ hδ).profit c σ = value81 M δ ↔
      (out1 c σ true = M.qL ∧ out2 c σ true true = M.qL) ∧
      (out1 c σ false = M.qSB ∧ out2 c σ false false = M.qSB) ∧
      (perfect M δ hδ).pay1 c true (σ.first true) +
          δ * (perfect M δ hδ).pay2 c true (σ.first true) (σ.second true true) =
        M.Δθ * ((1 + δ) * M.qSB) ∧
      (perfect M δ hδ).pay1 c false (σ.first false) = 0 ∧
      (perfect M δ hδ).pay2 c false (σ.first false) (σ.second false false) = 0) := by
  have hi : (perfect M δ hδ).Interim c σ := fun i => by
    rw [perfect_utility]
    exact add_nonneg (hp.1 i) (mul_nonneg hδ.le (hp.2 i i (by cases i <;> simp [prob2])))
  obtain ⟨h1, h2⟩ := proposition_8_1 hc he hi
  refine ⟨h1, h2.trans ?_⟩
  rw [perfect_utility, perfect_utility]
  have a1 := hp.1 false
  have a2 := hp.2 false false (by simp [prob2])
  have a3 := mul_nonneg hδ.le a2
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨by linarith, (mul_eq_zero.1 (by linarith :
      δ * (perfect M δ hδ).pay2 c false (σ.first false) (σ.second false false) = 0)).resolve_left
      hδ.ne'⟩
  · rintro ⟨h, h'⟩; rw [h, h']; ring

/-- A split of the efficient type's rent with nonnegative parts gives nonnegative payoffs in every
period. -/
theorem repeated_everyPeriod {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (perfect M δ hδ).EveryPeriod (repeated M x y) truth := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · cases i <;> simp [pay1, repeated, truth, hx]
  · cases i <;> cases j <;> simp [prob2] at h <;> simp [pay2, repeated, truth, hy]

/-- The contract of Remark 2: the rent `Δθ qSB` in each period for the efficient type and
nothing for the inefficient type is optimal and never gives the agent a negative payoff. -/
theorem claim_8_remark_2_attained :
    (perfect M δ hδ).EveryPeriod (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth ∧
      (∀ i, (perfect M δ hδ).pay1 (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) i i =
        if i then M.Δθ * M.qSB else 0) ∧
      ∀ i, (perfect M δ hδ).pay2 (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) i i i =
        if i then M.Δθ * M.qSB else 0 := by
  have h := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  refine ⟨repeated_everyPeriod h h, fun i => ?_, fun i => ?_⟩ <;> cases i <;>
    simp [pay1, pay2, repeated]

/-- **Remark 2 as printed is false** (Laffont-Martimort, p. 295): the text says that with
participation in each period the distribution of the rents over time is completely determined, with
`Δθ qSB` for the efficient type in each period. Paying the whole rent in period 1 is accepted in
every period, truthful and optimal too. -/
theorem claim_8_remark_2_printed_false (h : 0 < M.qSB) :
    ∃ c : Mechanism Bool Bool, c.Nonneg ∧ (perfect M δ hδ).Equilibrium c truth ∧
      (perfect M δ hδ).EveryPeriod c truth ∧
      (perfect M δ hδ).profit c truth = value81 M δ ∧
      (perfect M δ hδ).pay1 c true true ≠ M.Δθ * M.qSB := by
  have k := mul_pos M.Δθ_pos h
  obtain ⟨h1, -, h3⟩ := repeated_optimal (M := M) (hδ := hδ) (x := M.Δθ * ((1 + δ) * M.qSB))
    (y := 0) (by ring)
  refine ⟨_, repeated_nonneg _ _, h1, repeated_everyPeriod ?_ le_rfl, h3, ?_⟩
  · exact mul_nonneg M.Δθ_pos.le (mul_nonneg (by linarith) h.le)
  · have e : (perfect M δ hδ).pay1 (repeated M (M.Δθ * ((1 + δ) * M.qSB)) 0) true true =
        M.Δθ * ((1 + δ) * M.qSB) := by simp [pay1, repeated]
    rw [e]
    intro h'
    have := mul_pos hδ k
    nlinarith

include hδ in
/-- **The role of commitment** (Laffont-Martimort, p. 295). After an inefficient type's first period
both parties know the type. Moving to the first-best output `qH` at a transfer that leaves the
agent indifferent would raise the principal's profit of period 2, so the optimal contract is not
sequentially optimal. But a contract that will be revised in this way gives the efficient type
strictly more than his rent for pretending to be inefficient, so it is not incentive compatible
at the rents of Proposition 8.1. -/
theorem claim_8_commitment (h : 0 < M.qH) :
    M.S M.qSB - M.θH * M.qSB < M.S M.qH - M.θH * M.qH ∧
      M.Δθ * ((1 + δ) * M.qSB) < M.Δθ * (M.qSB + δ * M.qH) := by
  have h1 := BasicModel.claim_2_renegotiation h
  have h2 := BasicModel.claim_2_downward.2 h
  refine ⟨h1.1, mul_lt_mul_of_pos_left ?_ M.Δθ_pos⟩
  have := mul_lt_mul_of_pos_left h2 hδ
  linarith

/-- A concrete instance: `S(q) = 2√q`, costs 1 and 2, `ν = 1/2`, `δ = 1`. The outputs are positive:
`qL = 1` and `qSB = 1/9`. -/
theorem perfect_instance : ∃ M : BasicModel, 0 < M.qSB ∧ M.qL = 1 ∧ M.qSB = 1 / 9 := by
  refine ⟨BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num), ?_⟩
  have h1 := (sqrtSurplus.1).output_eq_of_foc (sqrtSurplus_output (c := 1) one_pos).1
    (sqrtSurplus_output one_pos).2
  have h2 := (sqrtSurplus.1).output_eq_of_foc (sqrtSurplus_output (c := 3) (by norm_num)).1
    (sqrtSurplus_output (by norm_num)).2
  have e : (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)).qSB = 1 / 9 := by
    have : (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)).cV = 3 := by
      norm_num [BasicModel.cV, BasicModel.Δθ, BasicModel.sqrtModel]
    unfold BasicModel.qSB
    rw [this]
    exact h2.trans (by norm_num)
  exact ⟨by rw [e]; norm_num, h1.trans (by norm_num), e⟩

end DynModel

end Incentives.FullCommitment
