/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.EffortCost
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The procurement model (Section 7.2.4, Example 1)

Laffont and Martimort, pp. 275-278. One unit is produced at the observable cost `C = θ - e`. A
contract is a net transfer and a cost target; the disutility of type `θ` is `ψ(θ - C)`.

* `procurement_optimal_iff`: the unique optimum among all menus that satisfy (7.48)-(7.51), with
  (7.52), (7.53) derived, existence of the efforts, and `ē^SB < e*`;
* `procurement_random`: random contracts do not help (footnote 11). The proof does not use
  `ψ''' ≥ 0`;
* the nonlinear schedule of p. 278: `claim_7_tariff`.

Corrections.
* (7.49): the last expression should be `U - Φ(θ̄ - C)`, with the inefficient type's `θ̄`.
* pp. 277-278: the transfer net of cost falls with the cost, so the slopes of the schedule are
  `-ψ'(e*)` and `-ψ'(ē^SB)`; and its middle part is the efficient type's indifference curve
  `Φ(ē^SB) + ψ(θ - C)`. The printed schedule does not implement the optimum
  (`claim_7_tariff_printed_false`).
* No schedule that implements the optimum is differentiable at `C̄^SB` (`footnote_7_12`).
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction

/-- **The procurement model** (Laffont-Martimort, p. 275): the value `S` of the unit, two types, and
a disutility of effort. `eStar` is the first-best effort, `ψ'(e*) = 1`; it is not the least marginal
disutility. -/
structure ProcurementModel where
  /-- The value of the unit. -/
  S : ℝ
  /-- The efficient type. -/
  θL : ℝ
  /-- The inefficient type. -/
  θH : ℝ
  /-- The probability of the efficient type. -/
  ν : ℝ
  /-- The disutility of effort. -/
  ψ : ℝ → ℝ
  /-- The marginal disutility of effort. -/
  ψ' : ℝ → ℝ
  /-- The first-best effort. -/
  eStar : ℝ
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  effort : EffortCost ψ ψ'
  first : ψ' eStar = 1
  below : ∃ e, ψ' e < 1

/-- The book's assumptions hold for the exponential disutility, with `e* = 0`. -/
noncomputable def expProcurement : ProcurementModel where
  S := 10
  θL := 1
  θH := 2
  ν := 1 / 2
  ψ := fun e => Real.exp e - 1
  ψ' := Real.exp
  eStar := 0
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  effort := expEffort
  first := Real.exp_zero
  below := ⟨-1, by rw [Real.exp_lt_one_iff]; norm_num⟩

/-- The quadratic disutility `e²/2` for `e ≥ 0`, with `e* = 1`. -/
noncomputable def quadraticProcurement : ProcurementModel where
  S := 10
  θL := 2
  θH := 3
  ν := 1 / 2
  ψ := fun e => max e 0 ^ 2 / 2
  ψ' := fun e => max e 0
  eStar := 1
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  effort := quadraticEffort
  first := max_eq_left zero_le_one
  below := ⟨0, by simp⟩

namespace ProcurementModel

variable (M : ProcurementModel)

/-- The difference `Δθ` between the types. -/
def Δθ : ℝ := M.θH - M.θL

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

/-- `Φ(e) = ψ(e) - ψ(e - Δθ)`: what the efficient type saves by reaching the cost of an inefficient
type who exerts effort `e`. -/
def Phi (e : ℝ) : ℝ := M.ψ e - M.ψ (e - M.Δθ)

/-- The derivative of `Φ`. -/
def Phi' (e : ℝ) : ℝ := M.ψ' e - M.ψ' (e - M.Δθ)

/-- **p. 275.** `Φ` is differentiable, nonnegative, increasing and convex. -/
theorem claim_7_Phi : (∀ e, HasDerivAt M.Phi (M.Phi' e) e) ∧ (∀ e, 0 ≤ M.Phi e) ∧
    Monotone M.Phi ∧ ConvexOn ℝ Set.univ M.Phi := by
  have hd : ∀ e, HasDerivAt M.Phi (M.Phi' e) e := fun e => by
    have h1 : HasDerivAt (fun e => M.ψ (e - M.Δθ)) (M.ψ' (e - M.Δθ)) e :=
      (M.effort.deriv (e - M.Δθ)).comp_sub_const e M.Δθ
    exact (M.effort.deriv e).sub h1
  have h0 : ∀ e, 0 ≤ M.Phi' e := fun e =>
    sub_nonneg.2 (M.effort.mono (by linarith [M.Δθ_pos]))
  refine ⟨hd, fun e => sub_nonneg.2 (M.effort.monotone (by linarith [M.Δθ_pos])),
    monotone_of_hasDerivAt_nonneg hd h0, ?_⟩
  refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
  rw [show deriv M.Phi = M.Phi' from funext fun x => (hd x).deriv]
  exact M.effort.increment_mono M.Δθ_pos.le

/-! ### Menus -/

/-- **(7.48)-(7.51)** (Laffont-Martimort, p. 275). A menu gives each type a net transfer (`te`,
`ti`) and a cost target (`qe`, `qi`); it is feasible when both types are truthful and participate.
-/
def Feasible (m : Menu ℝ) : Prop :=
  m.Feasible Set.univ (fun C => M.ψ (M.θL - C)) (fun C => M.ψ (M.θH - C)) (exPost 0 0)

/-- The principal's expected payoff `S - t - C`. -/
def payoff (m : Menu ℝ) : ℝ := m.payoff (fun C => M.S - C) (fun C => M.S - C) M.ν

/-- An optimal menu does at least as well as every feasible menu. -/
def Optimal (m : Menu ℝ) : Prop := IsBest M.Feasible M.payoff m

/-- **(7.48)-(7.51) in rents** (Laffont-Martimort, p. 275), corrected: the mimicking rent in (7.49)
is `Φ(θ̄ - C)`, not `Φ(θ - C)`. -/
theorem equation_7_48_7_51 (m : Menu ℝ) :
    let UL := m.te - M.ψ (M.θL - m.qe)
    let UH := m.ti - M.ψ (M.θH - m.qi)
    m.ti - M.ψ (M.θL - m.qi) = UH + M.Phi (M.θH - m.qi) ∧
      m.te - M.ψ (M.θH - m.qe) = UL - M.Phi (M.θH - m.qe) ∧
      (M.Feasible m ↔ UL ≥ UH + M.Phi (M.θH - m.qi) ∧ UH ≥ UL - M.Phi (M.θH - m.qe) ∧
        UL ≥ 0 ∧ UH ≥ 0) := by
  have e : ∀ C, M.Phi (M.θH - C) = M.ψ (M.θH - C) - M.ψ (M.θL - C) := fun C => by
    rw [Phi, show M.θH - C - M.Δθ = M.θL - C by simp only [Δθ]; ring]
  simp only [e]
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨trivial, trivial⟩, ⟨by linarith, by linarith⟩, h3, h4⟩

/-- **(7.49) as printed is false** (Laffont-Martimort, p. 275): the inefficient type's payoff from
the efficient type's contract is not `U - Φ(θ - C)`. -/
theorem equation_7_49_printed_false : ∃ M : ProcurementModel, ∃ m : Menu ℝ,
    m.te - M.ψ (M.θH - m.qe) ≠ (m.te - M.ψ (M.θL - m.qe)) - M.Phi (M.θL - m.qe) := by
  refine ⟨expProcurement, ⟨0, 0, 0, 0⟩, ?_⟩
  have h1 : Real.exp 0 = 1 := Real.exp_zero
  have h2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h4 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero)
    linarith
  simp only [expProcurement, Phi, Δθ]
  norm_num
  intro h
  nlinarith

/-- **The Spence-Mirrlees property** (Laffont-Martimort, p. 276). In the plane of cost and transfer
the indifference curve `t = U + ψ(θ - C)` has the slope `-ψ'(θ - C)`. At every cost the efficient
type's curve is at most as steep, and strictly less steep where the inefficient type's marginal
disutility is not minimal. -/
theorem claim_7_procurement_single_crossing (θ U C : ℝ) :
    HasDerivAt (fun C => U + M.ψ (θ - C)) (-M.ψ' (θ - C)) C ∧
      M.ψ' (M.θL - C) ≤ M.ψ' (M.θH - C) ∧
      ((∃ e, M.ψ' e < M.ψ' (M.θH - C)) → M.ψ' (M.θL - C) < M.ψ' (M.θH - C)) :=
  ⟨((M.effort.deriv (θ - C)).comp_const_sub θ C).const_add U,
    M.effort.mono (sub_le_sub_right M.θ_lt.le C),
    fun h => M.effort.lt_of_exists h (sub_lt_sub_right M.θ_lt C)⟩

/-- **Complete information** (Laffont-Martimort, p. 276). For a type `θ` that receives his
reservation utility, the cost target is optimal iff the effort is `e*`, the same for all types. -/
theorem claim_7_procurement_firstBest (θ C : ℝ) :
    (∀ x, M.S - x - M.ψ (θ - x) ≤ M.S - C - M.ψ (θ - C)) ↔ θ - C = M.eStar := by
  have hd : ∀ e, HasDerivAt (fun e => M.ψ e - e) (M.ψ' e - 1) e := fun e =>
    (M.effort.deriv e).sub (hasDerivAt_id e)
  have hm : Monotone fun e => M.ψ' e - 1 := fun _ _ h => sub_le_sub_right (M.effort.mono h) 1
  have key := min_iff_deriv_zero hd hm (θ - C)
  have h1 : (∀ x, M.S - x - M.ψ (θ - x) ≤ M.S - C - M.ψ (θ - C)) ↔
      ∀ y, M.ψ (θ - C) - (θ - C) ≤ M.ψ y - y := by
    constructor
    · intro h y
      have := h (θ - y)
      rw [sub_sub_cancel] at this
      linarith
    · intro h x
      have := h (θ - x)
      linarith
  rw [h1, key, sub_eq_zero]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := M.effort.lt_of_exists (b := M.eStar) (by rw [M.first]; exact M.below) hl
      rw [h, M.first] at this; exact lt_irrefl _ this
    · have := M.effort.lt_of_exists (b := θ - C) (by rw [h]; exact M.below) hl
      rw [h, M.first] at this; exact lt_irrefl _ this
  · intro h; rw [h, M.first]

/-! ### The effort of the inefficient type -/

/-- The virtual cost of the inefficient type's effort. -/
def virtualCost (e : ℝ) : ℝ := (1 - M.ν) * (M.ψ e - e) + M.ν * M.Phi e

/-- Its derivative. -/
def virtualCost' (e : ℝ) : ℝ := (1 - M.ν) * (M.ψ' e - 1) + M.ν * M.Phi' e

theorem virtualCost_deriv (e : ℝ) : HasDerivAt M.virtualCost (M.virtualCost' e) e :=
  (((M.effort.deriv e).sub (hasDerivAt_id e)).const_mul _).add ((M.claim_7_Phi.1 e).const_mul _)

theorem virtualCost'_mono : Monotone M.virtualCost' := fun _ _ h =>
  add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (M.effort.mono h) 1) M.one_sub_ν_pos.le)
    (mul_le_mul_of_nonneg_left (M.effort.increment_mono M.Δθ_pos.le h) M.ν_pos.le)

/-- At a solution of (7.53) the marginal disutility is not minimal. -/
theorem below_of_zero {e : ℝ} (h : M.virtualCost' e = 0) : ∃ a, M.ψ' a < M.ψ' e := by
  by_contra hc
  have hc' : ∀ a, M.ψ' e ≤ M.ψ' a := fun a => not_lt.1 fun ha => hc ⟨a, ha⟩
  obtain ⟨b, hb⟩ := M.below
  have h1 : M.Phi' e ≤ 0 := sub_nonpos.2 (hc' _)
  have h2 : M.ψ' e < 1 := (hc' b).trans_lt hb
  have h3 := mul_neg_of_pos_of_neg M.one_sub_ν_pos (sub_neg.2 h2)
  have h4 := mul_nonpos_of_nonneg_of_nonpos M.ν_pos.le h1
  rw [virtualCost'] at h
  linarith

/-- **Existence and uniqueness of `ē^SB`**, the solution of (7.53). -/
theorem effort_existsUnique : ∃! e, M.virtualCost' e = 0 := by
  have hν := M.one_sub_ν_pos
  have hcont : Continuous M.virtualCost' :=
    ((M.effort.continuous_deriv.sub continuous_const).const_smul (1 - M.ν)).add
      ((M.effort.continuous_deriv.sub
        (M.effort.continuous_deriv.comp (continuous_id.sub continuous_const))).const_smul M.ν)
  obtain ⟨b, hb⟩ := M.below
  have hhi : 0 ≤ M.virtualCost' M.eStar := by
    have h1 : 0 ≤ M.Phi' M.eStar := sub_nonneg.2 (M.effort.mono (by linarith [M.Δθ_pos]))
    rw [virtualCost', M.first, sub_self, mul_zero, zero_add]
    exact mul_nonneg M.ν_pos.le h1
  have hlo : ∃ a, M.virtualCost' a < 0 := by
    by_contra hc
    have hc' : ∀ a, 0 ≤ M.virtualCost' a := fun a => not_lt.1 fun ha => hc ⟨a, ha⟩
    set c := (1 - M.ν) * (1 - M.ψ' b) / M.ν with hcdef
    have hcpos : 0 < c := div_pos (mul_pos hν (sub_pos.2 hb)) M.ν_pos
    have step : ∀ e ≤ b, c ≤ M.ψ' e - M.ψ' (e - M.Δθ) := by
      intro e he
      have h1 := hc' e
      have h2 := M.effort.mono he
      rw [hcdef, div_le_iff₀ M.ν_pos]
      have h3 := mul_le_mul_of_nonneg_left h2 hν.le
      simp only [virtualCost', Phi'] at h1
      nlinarith
    have iter : ∀ n : ℕ, M.ψ' (b - n * M.Δθ) ≤ M.ψ' b - n * c := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := step (b - n * M.Δθ) (by nlinarith [M.Δθ_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        have h2 : b - n * M.Δθ - M.Δθ = b - ((n + 1 : ℕ) : ℝ) * M.Δθ := by push_cast; ring
        rw [h2] at h1
        push_cast at h1 ⊢
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (M.ψ' b / c)
    rw [div_lt_iff₀ hcpos] at hn
    linarith [iter n, M.effort.nonneg (b - n * M.Δθ)]
  obtain ⟨a, ha⟩ := hlo
  have hle : a ≤ M.eStar := by
    by_contra h
    linarith [M.virtualCost'_mono (not_le.1 h).le]
  obtain ⟨e, -, he⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨ha.le, hhi⟩
  have strict : ∀ x y, M.virtualCost' x = 0 → M.virtualCost' y = 0 → ¬ x < y := by
    intro x y hx hy hlt
    have h1 := M.effort.lt_of_exists (M.below_of_zero hy) hlt
    have h2 := M.effort.increment_mono M.Δθ_pos.le hlt.le
    have h3 := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 1) hν
    have h4 := mul_le_mul_of_nonneg_left h2 M.ν_pos.le
    simp only [virtualCost', Phi'] at hx hy h4
    linarith
  exact ⟨e, he, fun y hy => by
    rcases lt_trichotomy y e with h | h | h
    · exact absurd h (strict _ _ hy he)
    · exact h
    · exact absurd h (strict _ _ he hy)⟩

/-- The second-best effort of the inefficient type. -/
noncomputable def eSB : ℝ := M.effort_existsUnique.exists.choose

theorem eSB_spec : M.virtualCost' M.eSB = 0 := M.effort_existsUnique.exists.choose_spec

theorem eSB_eq {e : ℝ} (h : M.virtualCost' e = 0) : e = M.eSB :=
  M.effort_existsUnique.unique h M.eSB_spec

/-- **(7.53)** (Laffont-Martimort, p. 276). -/
theorem equation_7_53 : M.ψ' M.eSB = 1 - M.ν / (1 - M.ν) * M.Phi' M.eSB := by
  have h := M.eSB_spec
  have := M.one_sub_ν_pos.ne'
  rw [virtualCost'] at h
  field_simp
  linarith

/-- **`ē^SB < e*`** (Laffont-Martimort, p. 276), and the marginal disutility lies strictly between
zero and one; `Φ'(ē^SB) > 0`. -/
theorem claim_7_effort_below : M.eSB < M.eStar ∧ 0 < M.Phi' M.eSB ∧ 0 < M.ψ' M.eSB ∧
    M.ψ' M.eSB < 1 := by
  have hb := M.below_of_zero M.eSB_spec
  have h1 : 0 < M.Phi' M.eSB :=
    sub_pos.2 (M.effort.lt_of_exists hb (by linarith [M.Δθ_pos]))
  have h2 : M.ψ' M.eSB < 1 := by
    rw [M.equation_7_53]
    linarith [mul_pos (div_pos M.ν_pos M.one_sub_ν_pos) h1]
  refine ⟨?_, h1, ?_, h2⟩
  · by_contra hc
    have := M.effort.mono (not_lt.1 hc)
    rw [M.first] at this
    linarith
  · obtain ⟨a, ha⟩ := hb
    exact (M.effort.nonneg a).trans_lt ha

/-- If effort has no marginal cost at zero, the inefficient type's effort is positive. -/
theorem eSB_pos (h : M.ψ' 0 = 0) : 0 < M.eSB := by
  by_contra hc
  have := M.effort.mono (not_lt.1 hc)
  linarith [M.claim_7_effort_below.2.2.1]

/-! ### The optimal menu -/

/-- The two-type program of the model, with cost targets as outputs. -/
def prog : Program ℝ :=
  Menu.program Set.univ (fun C => M.S - C) (fun C => M.S - C) (fun C => M.ψ (M.θL - C))
    (fun C => M.ψ (M.θH - C)) M.ν

/-- The second-best menu: `C = θ - e*`, `C̄ = θ̄ - ē^SB`, `U = Φ(ē^SB)`, `Ū = 0`. -/
noncomputable def sbMenu : Menu ℝ :=
  ⟨M.ψ M.eStar + M.Phi M.eSB, M.θL - M.eStar, M.ψ M.eSB, M.θH - M.eSB⟩

/-- **The optimum of the procurement model** (Laffont-Martimort, p. 276). Among all menus that
satisfy (7.48)-(7.51), the second-best menu is the only optimal one. In particular (7.48) and (7.51)
bind and the other two constraints hold. -/
theorem procurement_optimal_iff (m : Menu ℝ) : M.Optimal m ↔ m = M.sbMenu := by
  have hpv : M.prog.PrivateValues 1 :=
    ⟨zero_le_one, fun q _ => by simp only [prog, Menu.program]; ring⟩
  have hdom : ∀ q ∈ M.prog.X, (0 : ℝ) ≤ 0 + M.prog.Φ q := fun q _ => by
    have := M.effort.monotone (sub_le_sub_right M.θ_lt.le q)
    simp only [prog, Menu.program]
    linarith
  have h1 : M.Optimal m ↔ M.prog.IsOptimal (exPost 0 0)
      (m.toRent (fun C => M.ψ (M.θL - C)) (fun C => M.ψ (M.θH - C))) :=
    Menu.isOptimal_iff ..
  rw [h1, Program.optimal_iff (P := M.prog) M.ν_pos M.ν_lt hpv hdom]
  have a1 : M.prog.ArgMax M.prog.We m.qe ↔ M.θL - m.qe = M.eStar := by
    rw [← M.claim_7_procurement_firstBest M.θL m.qe]
    exact ⟨fun h x => h.2 x trivial, fun h => ⟨trivial, fun x _ => h x⟩⟩
  have hv : ∀ C, M.prog.virtual C = (1 - M.ν) * (M.S - M.θH) - M.virtualCost (M.θH - C) := by
    intro C
    simp only [Program.virtual, Program.virtualWith, prog, Menu.program, virtualCost, Phi]
    rw [show M.θH - C - M.Δθ = M.θL - C by simp only [Δθ]; ring]
    ring
  have a2 : M.prog.ArgMax M.prog.virtual m.qi ↔ M.θH - m.qi = M.eSB := by
    have key := min_iff_deriv_zero M.virtualCost_deriv M.virtualCost'_mono (M.θH - m.qi)
    have : M.prog.ArgMax M.prog.virtual m.qi ↔
        ∀ y, M.virtualCost (M.θH - m.qi) ≤ M.virtualCost y := by
      constructor
      · intro h y
        have := h.2 (M.θH - y) trivial
        rw [hv, hv, sub_sub_cancel] at this
        linarith
      · intro h
        exact ⟨trivial, fun x _ => by rw [hv, hv]; linarith [h (M.θH - x)]⟩
    rw [this, key]
    exact ⟨M.eSB_eq, fun h => h ▸ M.eSB_spec⟩
  change M.prog.ArgMax M.prog.We m.qe ∧ M.prog.ArgMax M.prog.virtual m.qi ∧ _ ∧ _ ↔ _
  rw [a1, a2]
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only [Menu.toRent, sbMenu, prog, Menu.program, Menu.mk.injEq]
  constructor
  · rintro ⟨h3, h4, h5, h6⟩
    have e1 : M.θL - qi = M.eSB - M.Δθ := by simp only [Δθ]; linarith
    rw [h3, h4, e1] at h5
    rw [h4] at h6
    simp only [Phi]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have e1 : M.θL - (M.θH - M.eSB) = M.eSB - M.Δθ := by simp only [Δθ]; ring
    rw [e1, sub_sub_cancel, sub_sub_cancel]
    simp only [Phi]
    exact ⟨trivial, trivial, by ring, by ring⟩

/-- Existence and uniqueness of the optimal menu. -/
theorem procurement_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, (M.procurement_optimal_iff _).2 rfl, fun _ h => (M.procurement_optimal_iff _).1 h⟩

/-- **(7.52), (7.53) and the rents** (Laffont-Martimort, p. 276), at every optimal menu: the efforts
`e = θ - C` and `ē = θ̄ - C̄` satisfy the first-order conditions, `U = Φ(ē)`, `Ū = 0`. -/
theorem equation_7_52_7_53 {m : Menu ℝ} (h : M.Optimal m) :
    M.ψ' (M.θL - m.qe) = 1 ∧
      M.ψ' (M.θH - m.qi) = 1 - M.ν / (1 - M.ν) * M.Phi' (M.θH - m.qi) ∧
      M.θH - m.qi < M.θL - m.qe ∧
      m.te - M.ψ (M.θL - m.qe) = M.Phi (M.θH - m.qi) ∧ m.ti - M.ψ (M.θH - m.qi) = 0 := by
  rw [(M.procurement_optimal_iff m).1 h]
  simp only [sbMenu, sub_sub_cancel]
  exact ⟨M.first, M.equation_7_53, M.claim_7_effort_below.1, by ring, by ring⟩

theorem sbMenu_payoff : M.payoff M.sbMenu =
    M.S - M.ν * (M.θL - M.eStar + M.ψ M.eStar + M.Phi M.eSB) -
      (1 - M.ν) * (M.θH - M.eSB + M.ψ M.eSB) := by
  simp only [payoff, Menu.payoff, sbMenu]
  ring

/-! ### Random contracts -/

/-- **Random contracts do not help, whatever the sign of `ψ'''`.** The costs assigned to the two
types are random, with laws `μL` and `μH`; `tL`, `tH` are the expected transfers. If the efficient
type does not gain by taking the other lottery and the inefficient type participates, the principal
gets at most the payoff computed from efforts `eL` and `eH` that minimise `ψ(e) - e` and
`(1 - ν)(ψ(e) - e) + ν Φ(e)`. No property of `ψ` is used. -/
theorem random_contracts_bound {S θL θH ν eL eH tL tH : ℝ} {ψ : ℝ → ℝ} (h0 : 0 < ν)
    (hL : ∀ e, ψ eL - eL ≤ ψ e - e)
    (hH : ∀ e, (1 - ν) * (ψ eH - eH) + ν * (ψ eH - ψ (eH - (θH - θL))) ≤
      (1 - ν) * (ψ e - e) + ν * (ψ e - ψ (e - (θH - θL))))
    {μL μH : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μL]
    [MeasureTheory.IsProbabilityMeasure μH]
    (iL : MeasureTheory.Integrable (fun C => C) μL)
    (iLψ : MeasureTheory.Integrable (fun C => ψ (θL - C)) μL)
    (iH : MeasureTheory.Integrable (fun C => C) μH)
    (iHL : MeasureTheory.Integrable (fun C => ψ (θL - C)) μH)
    (iHH : MeasureTheory.Integrable (fun C => ψ (θH - C)) μH)
    (ic : tH - ∫ C, ψ (θL - C) ∂μH ≤ tL - ∫ C, ψ (θL - C) ∂μL)
    (pc : 0 ≤ tH - ∫ C, ψ (θH - C) ∂μH) :
    ν * (S - tL - ∫ C, C ∂μL) + (1 - ν) * (S - tH - ∫ C, C ∂μH) ≤
      S - ν * (θL - eL + ψ eL + (ψ eH - ψ (eH - (θH - θL)))) - (1 - ν) * (θH - eH + ψ eH) := by
  have b1 : θL + (ψ eL - eL) ≤ (∫ C, C ∂μL) + ∫ C, ψ (θL - C) ∂μL := by
    rw [← MeasureTheory.integral_add iL iLψ]
    have := MeasureTheory.integral_mono (μ := μL)
      (MeasureTheory.integrable_const (θL + (ψ eL - eL))) (iL.add iLψ)
      (fun C => by simp only [Pi.add_apply]; linarith [hL (θL - C)])
    simpa using this
  have b2 : (1 - ν) * θH + ((1 - ν) * (ψ eH - eH) + ν * (ψ eH - ψ (eH - (θH - θL)))) ≤
      (1 - ν) * ((∫ C, C ∂μH) + ∫ C, ψ (θH - C) ∂μH) +
        ν * ((∫ C, ψ (θH - C) ∂μH) - ∫ C, ψ (θL - C) ∂μH) := by
    have f1 := (iH.add iHH).const_mul (1 - ν)
    have f2 := (iHH.sub iHL).const_mul ν
    have e : (∫ C, ((1 - ν) * (C + ψ (θH - C)) + ν * (ψ (θH - C) - ψ (θL - C))) ∂μH) =
        (1 - ν) * ((∫ C, C ∂μH) + ∫ C, ψ (θH - C) ∂μH) +
          ν * ((∫ C, ψ (θH - C) ∂μH) - ∫ C, ψ (θL - C) ∂μH) := by
      rw [← MeasureTheory.integral_add iH iHH, ← MeasureTheory.integral_sub iHH iHL,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_add f1 f2
    rw [← e]
    have := MeasureTheory.integral_mono (μ := μH)
      (MeasureTheory.integrable_const
        ((1 - ν) * θH + ((1 - ν) * (ψ eH - eH) + ν * (ψ eH - ψ (eH - (θH - θL))))))
      (f1.add f2)
      (fun C => by
        have := hH (θH - C)
        rw [show θH - C - (θH - θL) = θL - C by ring] at this
        simp only [Pi.add_apply, Pi.sub_apply]
        linarith)
    simpa using this
  have b3 := mul_le_mul_of_nonneg_left b1 h0.le
  have b4 := mul_le_mul_of_nonneg_left ic h0.le
  nlinarith

/-- **Footnote 11** (Laffont-Martimort, p. 275). Stochastic mechanisms are never better than the
optimal deterministic menu. By `random_contracts_bound` the condition `ψ''' ≥ 0` is not what this
needs; here it is used for the existence and uniqueness of `ē^SB`. -/
theorem procurement_random {tL tH : ℝ} {μL μH : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μL] [MeasureTheory.IsProbabilityMeasure μH]
    (iL : MeasureTheory.Integrable (fun C => C) μL)
    (iLψ : MeasureTheory.Integrable (fun C => M.ψ (M.θL - C)) μL)
    (iH : MeasureTheory.Integrable (fun C => C) μH)
    (iHL : MeasureTheory.Integrable (fun C => M.ψ (M.θL - C)) μH)
    (iHH : MeasureTheory.Integrable (fun C => M.ψ (M.θH - C)) μH)
    (ic : tH - ∫ C, M.ψ (M.θL - C) ∂μH ≤ tL - ∫ C, M.ψ (M.θL - C) ∂μL)
    (pc : 0 ≤ tH - ∫ C, M.ψ (M.θH - C) ∂μH) :
    M.ν * (M.S - tL - ∫ C, C ∂μL) + (1 - M.ν) * (M.S - tH - ∫ C, C ∂μH) ≤
      M.payoff M.sbMenu := by
  rw [sbMenu_payoff]
  refine random_contracts_bound M.ν_pos ?_
    ((min_iff_deriv_zero M.virtualCost_deriv M.virtualCost'_mono M.eSB).2 M.eSB_spec)
    iL iLψ iH iHL iHH ic pc
  refine (min_iff_deriv_zero (f := fun e => M.ψ e - e) (f' := fun e => M.ψ' e - 1)
    (fun e => (M.effort.deriv e).sub (hasDerivAt_id e))
    (fun _ _ h => sub_le_sub_right (M.effort.mono h) 1) M.eStar).2 ?_
  rw [M.first, sub_self]

/-! ### The nonlinear schedule -/

/-- A schedule `T(C)` of net transfers implements the second best when each type, free to choose any
cost, finds his cost target optimal and gets the transfer of the optimal menu. -/
def Implements (T : ℝ → ℝ) : Prop :=
  (T M.sbMenu.qe = M.sbMenu.te ∧ T M.sbMenu.qi = M.sbMenu.ti) ∧
    (∀ C, T C - M.ψ (M.θL - C) ≤ T M.sbMenu.qe - M.ψ (M.θL - M.sbMenu.qe)) ∧
    ∀ C, T C - M.ψ (M.θH - C) ≤ T M.sbMenu.qi - M.ψ (M.θH - M.sbMenu.qi)

/-- The schedule of p. 278 with the right signs: slope `-ψ'(e*) = -1` up to the efficient type's
target, then his indifference curve, then slope `-ψ'(ē^SB)`. -/
noncomputable def tariff (C : ℝ) : ℝ :=
  if C ≤ M.sbMenu.qe then M.sbMenu.te - M.ψ' M.eStar * (C - M.sbMenu.qe)
  else if C ≤ M.sbMenu.qi then M.Phi M.eSB + M.ψ (M.θL - C)
  else M.sbMenu.ti - M.ψ' M.eSB * (C - M.sbMenu.qi)

/-- `ψ` lies above its tangents. -/
theorem psi_tangent (e x : ℝ) : M.ψ e + M.ψ' e * (x - e) ≤ M.ψ x := by
  have hd : ∀ y, HasDerivAt (fun y => M.ψ y - M.ψ' e * y) (M.ψ' y - M.ψ' e) y := fun y =>
    ((M.effort.deriv y).sub ((hasDerivAt_id y).const_mul (M.ψ' e))).congr_deriv (by rw [mul_one])
  have := (min_iff_deriv_zero hd (fun _ _ h => sub_le_sub_right (M.effort.mono h) _) e).2
    (sub_self _) x
  linarith

theorem target_lt : M.sbMenu.qe < M.sbMenu.qi := by
  have := M.claim_7_effort_below.1
  have := M.θ_lt
  simp only [sbMenu]; linarith

/-- **The nonlinear schedule** (Laffont-Martimort, p. 278), corrected. The schedule `tariff`
implements the second best, and the efficient type is indifferent among all costs between the two
targets. -/
theorem claim_7_tariff : M.Implements M.tariff ∧
    ∀ C, M.sbMenu.qe ≤ C → C ≤ M.sbMenu.qi →
      M.tariff C - M.ψ (M.θL - C) = M.Phi M.eSB := by
  have hlt := M.target_lt
  have eL : M.θL - M.sbMenu.qe = M.eStar := by simp [sbMenu]
  have eH : M.θH - M.sbMenu.qi = M.eSB := by simp [sbMenu]
  have eHL : M.θL - M.sbMenu.qi = M.eSB - M.Δθ := by simp only [sbMenu, Δθ]; ring
  have tL : M.tariff M.sbMenu.qe = M.sbMenu.te := by simp [tariff]
  have tH : M.tariff M.sbMenu.qi = M.sbMenu.ti := by
    simp only [tariff, not_le.2 hlt, ↓reduceIte, le_refl, eHL, Phi]
    simp only [sbMenu]; ring
  have vL : M.sbMenu.te - M.ψ M.eStar = M.Phi M.eSB := by simp only [sbMenu]; ring
  have vH : M.sbMenu.ti - M.ψ M.eSB = 0 := by simp only [sbMenu]; ring
  have hΦ := M.claim_7_Phi
  have phiC : ∀ C, M.ψ (M.θH - C) = M.ψ (M.θL - C) + M.Phi (M.θH - C) := fun C => by
    rw [Phi, show M.θH - C - M.Δθ = M.θL - C by simp only [Δθ]; ring]; ring
  have bL : ∀ C, M.tariff C - M.ψ (M.θL - C) ≤ M.Phi M.eSB := by
    intro C
    unfold tariff
    split_ifs with h1 h2
    · have := M.psi_tangent M.eStar (M.θL - C)
      have e : M.θL - C - M.eStar = -(C - M.sbMenu.qe) := by rw [← eL]; ring
      rw [e] at this
      linarith
    · linarith
    · have h3 := not_le.1 h2
      have := M.psi_tangent (M.eSB - M.Δθ) (M.θL - C)
      have e : M.θL - C - (M.eSB - M.Δθ) = -(C - M.sbMenu.qi) := by rw [← eHL]; ring
      rw [e] at this
      have h4 := M.claim_7_effort_below.2.1
      have h5 := mul_pos h4 (sub_pos.2 h3)
      simp only [Phi', Phi] at h5 ⊢
      nlinarith
  refine ⟨⟨⟨tL, tH⟩, fun C => ?_, fun C => ?_⟩, fun C h1 h2 => ?_⟩
  · rw [tL, eL, vL]; exact bL C
  · rw [tH, eH, vH]
    by_cases h : C ≤ M.sbMenu.qi
    · have h1 := bL C
      have h2 := hΦ.2.2.1 (show M.eSB ≤ M.θH - C by rw [← eH]; linarith)
      rw [phiC]; linarith
    · have h0 : ¬ C ≤ M.sbMenu.qe := fun hc => h (hc.trans hlt.le)
      simp only [tariff, h, h0, ↓reduceIte]
      have := M.psi_tangent M.eSB (M.θH - C)
      have e : M.θH - C - M.eSB = -(C - M.sbMenu.qi) := by rw [← eH]; ring
      rw [e] at this
      linarith
  · rcases h1.eq_or_lt with h | h
    · rw [← h, tL, eL, vL]
    · simp only [tariff, not_le.2 h, h2, ↓reduceIte]; ring

/-- **Slopes of an implementing schedule** (Laffont-Martimort, p. 277), with the sign of a transfer
net of cost: if `T` implements the second best and is differentiable at the efficient type's target,
its slope there is `-1`, so this type bears the full cost of a cost overrun. The schedule `tariff`
has at the inefficient type's target the right-hand derivative `-ψ'(ē^SB)`, strictly between `-1`
and `0`. -/
theorem claim_7_tariff_slopes :
    (∀ T d, M.Implements T → HasDerivAt T d M.sbMenu.qe → d = -1) ∧
      HasDerivWithinAt M.tariff (-M.ψ' M.eSB) (Set.Ici M.sbMenu.qi) M.sbMenu.qi ∧
      -1 < -M.ψ' M.eSB ∧ -M.ψ' M.eSB < 0 := by
  have he := M.claim_7_effort_below.2.2
  refine ⟨fun T d hT hd => ?_, ?_, by linarith [he.2], by linarith [he.1]⟩
  · have h1 : HasDerivAt (fun C => M.ψ (M.θL - C)) (-M.ψ' (M.θL - M.sbMenu.qe)) M.sbMenu.qe :=
      (M.effort.deriv _).comp_const_sub M.θL M.sbMenu.qe
    have h2 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hT.2.1) (hd.sub h1)
    have h3 : M.θL - M.sbMenu.qe = M.eStar := by simp [sbMenu]
    rw [h3, M.first] at h2
    linarith
  · have h1 : HasDerivWithinAt (fun C => M.sbMenu.ti - M.ψ' M.eSB * (C - M.sbMenu.qi))
        (-M.ψ' M.eSB) (Set.Ici M.sbMenu.qi) M.sbMenu.qi := by
      have := (((hasDerivAt_id M.sbMenu.qi).sub_const M.sbMenu.qi).const_mul
        (M.ψ' M.eSB)).const_sub M.sbMenu.ti
      simpa using this.hasDerivWithinAt
    refine h1.congr (fun C hC => ?_) ?_
    · rcases (Set.mem_Ici.1 hC).eq_or_lt with h | h
      · rw [← h, M.claim_7_tariff.1.1.2]; simp
      · simp only [tariff, not_le.2 h, not_le.2 (M.target_lt.trans h), ↓reduceIte]
    · rw [M.claim_7_tariff.1.1.2]; simp

/-- **Footnote 12** (Laffont-Martimort, p. 277), sharpened: no schedule that implements the second
best is differentiable at the inefficient type's cost target, because the efficient type is
indifferent between the two contracts and his indifference curve is flatter there. -/
theorem footnote_7_12 {T : ℝ → ℝ} (hT : M.Implements T) :
    ¬ DifferentiableAt ℝ T M.sbMenu.qi := by
  intro h
  have hd := h.hasDerivAt
  have eH : M.θH - M.sbMenu.qi = M.eSB := by simp [sbMenu]
  have eHL : M.θL - M.sbMenu.qi = M.eSB - M.Δθ := by simp only [sbMenu, Δθ]; ring
  have key : ∀ θ, HasDerivAt (fun C => M.ψ (θ - C)) (-M.ψ' (θ - M.sbMenu.qi)) M.sbMenu.qi :=
    fun θ => (M.effort.deriv _).comp_const_sub θ M.sbMenu.qi
  have h1 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hT.2.2)
    (hd.sub (key M.θH))
  have hval : T M.sbMenu.qi - M.ψ (M.θL - M.sbMenu.qi) =
      T M.sbMenu.qe - M.ψ (M.θL - M.sbMenu.qe) := by
    rw [hT.1.1, hT.1.2, eHL]
    simp only [sbMenu, Phi, sub_sub_cancel]; ring
  have h2 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall
    (fun C => (hT.2.1 C).trans hval.ge)) (hd.sub (key M.θL))
  rw [eH] at h1
  rw [eHL] at h2
  have := M.claim_7_effort_below.2.1
  simp only [Phi'] at this
  linarith

/-- The schedule as printed on p. 278, with slopes `+ψ'(e*)` and `+ψ'(ē^SB)` and the middle part
`ψ(θ - C)`. -/
noncomputable def printedTariff (C : ℝ) : ℝ :=
  if C ≤ M.sbMenu.qe then M.sbMenu.te + M.ψ' M.eStar * (C - M.sbMenu.qe)
  else if C ≤ M.sbMenu.qi then M.ψ (M.θL - C)
  else M.sbMenu.ti + M.ψ' M.eSB * (C - M.sbMenu.qi)

/-- **The printed schedule never implements the second best** (Laffont-Martimort, p. 278): with it
the inefficient type strictly gains by a cost above his target. -/
theorem claim_7_tariff_printed_false : ¬ M.Implements M.printedTariff := by
  intro h
  have h1 := h.2.2 (M.sbMenu.qi + 1)
  rw [h.1.2] at h1
  have h2 : ¬ M.sbMenu.qi + 1 ≤ M.sbMenu.qi := by linarith
  have h3 : ¬ M.sbMenu.qi + 1 ≤ M.sbMenu.qe := by linarith [M.target_lt]
  simp only [printedTariff, h2, h3, ↓reduceIte, add_sub_cancel_left, mul_one] at h1
  have h4 := M.effort.monotone (show M.θH - (M.sbMenu.qi + 1) ≤ M.θH - M.sbMenu.qi by linarith)
  linarith [M.claim_7_effort_below.2.2.1]

end ProcurementModel

end Incentives.MixedModels
