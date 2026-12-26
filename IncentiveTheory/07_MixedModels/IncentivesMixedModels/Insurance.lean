/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.RiskAversion

/-!
# Insurance with adverse selection and moral hazard: the model (Section 7.2.3)

Laffont and Martimort, pp. 265-272. A monopoly insures agents who differ in their risk and who can
raise the probability of no accident by an effort. In the names, `p0`, `p1` are the low-risk agent's
probabilities of no accident (`π(θ, 0)`, `π(θ, 1)`) and `r0`, `r1` the high-risk agent's.

* contracts, all participation and incentive constraints (7.23)-(7.31) with joint deviations, and
  the same constraints in utility levels (7.33)-(7.37);
* the reduction of the full problem to one variable, the risk `g` borne by the low-risk agent:
  `insurance_lower`, `insurance_feasible`, `insurance_optimal_iff`;
* existence and uniqueness of the optimal menu: `insurance_existsUnique`.

Departures.
* The low-risk agent's adverse selection constraint, which the book leaves out, holds at the
  solution under the condition `π(θ̄, 1) ≤ π(θ, 0)` of p. 270. Without that condition it can fail,
  because the low-risk agent may lie and shirk: see the next module.
* The high-risk agent's participation constraint is not automatically slack: it is the upper bound
  `g ≤ u(w) - u(w - d)`.
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

/-- **Section 7.2.3** (Laffont-Martimort, pp. 265-267). The insurance model. `gap` is the book's
(7.32), `stake` is (7.27) for the low-risk agent; the high-risk half of (7.27) follows. -/
structure InsuranceModel where
  /-- The utility of wealth. -/
  U : Utility
  /-- Initial wealth. -/
  w : ℝ
  /-- The damage. -/
  d : ℝ
  /-- The disutility of effort. -/
  ψ : ℝ
  /-- The probability of a high-risk agent. -/
  ν : ℝ
  /-- Low risk, no effort: probability of no accident. -/
  p0 : ℝ
  /-- Low risk, effort. -/
  p1 : ℝ
  /-- High risk, no effort. -/
  r0 : ℝ
  /-- High risk, effort. -/
  r1 : ℝ
  riskAverse : U.RiskAverse
  w_mem : w ∈ U.transfers
  wd_mem : w - d ∈ U.transfers
  ψ_pos : 0 < ψ
  ν_pos : 0 < ν
  ν_lt : ν < 1
  r0_nonneg : 0 ≤ r0
  r_lt : r0 < r1
  p_lt : p0 < p1
  risk : r1 < p1
  p1_lt : p1 < 1
  gap : p1 - p0 < r1 - r0
  stake : ψ / (p1 - p0) ≤ U.u w - U.u (w - d)

/-- An insurance contract: the premium paid without an accident and the indemnity after one. -/
structure InsuranceContract where
  /-- The payment `t_n` requested when there is no accident. -/
  tn : ℝ
  /-- The payment `t_a` given after an accident. -/
  ta : ℝ

/-- A direct mechanism: one contract for each risk. -/
structure InsuranceMenu where
  /-- The contract of the high-risk agent. -/
  hi : InsuranceContract
  /-- The contract of the low-risk agent. -/
  lo : InsuranceContract

/-- A menu in ex post utility levels: `hi` and `lo` are the pairs `(u_n, u_a)` of the two risks. -/
structure LevelMenu where
  /-- The utility levels of the high-risk agent without and with an accident. -/
  H : Pair
  /-- The utility levels of the low-risk agent. -/
  L : Pair

/-- `g` minimises `f` on `[a, b]`. -/
def MinOn (f : ℝ → ℝ) (a b g : ℝ) : Prop := g ∈ Set.Icc a b ∧ ∀ y ∈ Set.Icc a b, f g ≤ f y

/-- A strictly convex continuous function has exactly one minimiser on a compact interval. -/
theorem minOn_existsUnique {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hs : StrictConvexOn ℝ (Set.Icc a b) f) :
    ∃! g, MinOn f a b g := by
  obtain ⟨g, hg, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hc
  exact ⟨g, ⟨hg, fun y hy => hm hy⟩, fun g' hg' =>
    hs.eq_of_isMinOn (fun y hy => hg'.2 y hy) hm hg'.1 hg⟩

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The final wealth without and with an accident. -/
def wealth (c : InsuranceContract) : Pair := ⟨M.w - c.tn, M.w - M.d + c.ta⟩

/-- The ex post utility levels of a contract. -/
def levels (c : InsuranceContract) : Pair := (M.wealth c).map M.U.u

/-- The ex post utility levels of a menu. -/
def levelMenu (m : InsuranceMenu) : LevelMenu := ⟨M.levels m.hi, M.levels m.lo⟩

/-- The low-risk agent's probability of no accident. -/
def pLow (e : Bool) : ℝ := if e then M.p1 else M.p0

/-- The high-risk agent's probability of no accident. -/
def pHigh (e : Bool) : ℝ := if e then M.r1 else M.r0

/-- The disutility of effort. -/
def cost (e : Bool) : ℝ := if e then M.ψ else 0

/-- The low-risk agent's utility from utility levels `x` and effort `e`. -/
def vLow (x : Pair) (e : Bool) : ℝ := x.mean (M.pLow e) - M.cost e

/-- The high-risk agent's utility from utility levels `x` and effort `e`. -/
def vHigh (x : Pair) (e : Bool) : ℝ := x.mean (M.pHigh e) - M.cost e

/-- The levels without insurance. -/
def autarky : Pair := ⟨M.U.u M.w, M.U.u (M.w - M.d)⟩

/-- **(7.25)**: the high-risk agent's utility without insurance, at his best effort. -/
def reserveHigh : ℝ := max (M.vHigh M.autarky false) (M.vHigh M.autarky true)

/-- **(7.26)**: the low-risk agent's utility without insurance, at his best effort. -/
def reserveLow : ℝ := max (M.vLow M.autarky false) (M.vLow M.autarky true)

/-- **All the constraints** (7.23)-(7.31) in utility levels: participation of both risks, and for
each risk truth with effort is at least as good as every pair (announcement, effort). -/
def LevelFeasible (x : LevelMenu) : Prop :=
  (x.H.InSet M.U.levels ∧ x.L.InSet M.U.levels) ∧
    (M.reserveHigh ≤ M.vHigh x.H true ∧ M.reserveLow ≤ M.vLow x.L true) ∧
    ((∀ e, M.vHigh x.H e ≤ M.vHigh x.H true) ∧ ∀ e, M.vLow x.L e ≤ M.vLow x.L true) ∧
    (∀ e, M.vHigh x.L e ≤ M.vHigh x.H true) ∧ ∀ e, M.vLow x.H e ≤ M.vLow x.L true

/-- Feasible menus of contracts. -/
def Feasible (m : InsuranceMenu) : Prop :=
  ((M.wealth m.hi).InSet M.U.transfers ∧ (M.wealth m.lo).InSet M.U.transfers) ∧
    M.LevelFeasible (M.levelMenu m)

/-- The insurer's expected profit when both risks exert effort. -/
def profit (m : InsuranceMenu) : ℝ :=
  M.ν * (M.r1 * m.hi.tn - (1 - M.r1) * m.hi.ta) +
    (1 - M.ν) * (M.p1 * m.lo.tn - (1 - M.p1) * m.lo.ta)

/-- An optimal menu does at least as well as every feasible menu. -/
def Optimal (m : InsuranceMenu) : Prop :=
  M.Feasible m ∧ ∀ m', M.Feasible m' → M.profit m' ≤ M.profit m

/-- The expected wealth left to the agents, as a function of utility levels. -/
def levelCost (x : LevelMenu) : ℝ :=
  M.ν * (x.H.map M.U.h).mean M.r1 + (1 - M.ν) * (x.L.map M.U.h).mean M.p1

/-- A menu of utility levels solves the insurer's problem when it is feasible and leaves the least
expected wealth to the agents. -/
def LevelOptimal (x : LevelMenu) : Prop :=
  M.LevelFeasible x ∧ ∀ y, M.LevelFeasible y → M.levelCost x ≤ M.levelCost y

/-- The menu of contracts with given utility levels. -/
def ofLevels (x : LevelMenu) : InsuranceMenu :=
  ⟨⟨M.w - M.U.h x.H.hi, M.U.h x.H.lo - (M.w - M.d)⟩,
    ⟨M.w - M.U.h x.L.hi, M.U.h x.L.lo - (M.w - M.d)⟩⟩

theorem levelMenu_ofLevels {x : LevelMenu} (hH : x.H.InSet M.U.levels)
    (hL : x.L.InSet M.U.levels) : M.levelMenu (M.ofLevels x) = x := by
  obtain ⟨⟨a, b⟩, c, d⟩ := x
  simp only [levelMenu, levels, wealth, ofLevels, Pair.map, sub_sub_cancel, add_sub_cancel]
  rw [M.U.u_h a hH.1, M.U.u_h b hH.2, M.U.u_h c hL.1, M.U.u_h d hL.2]

theorem ofLevels_feasible {x : LevelMenu} (h : M.LevelFeasible x) :
    M.Feasible (M.ofLevels x) := by
  refine ⟨?_, by rw [M.levelMenu_ofLevels h.1.1 h.1.2]; exact h⟩
  simp only [Pair.InSet, wealth, ofLevels, sub_sub_cancel, add_sub_cancel]
  exact ⟨⟨M.U.h_mem _ h.1.1.1, M.U.h_mem _ h.1.1.2⟩, M.U.h_mem _ h.1.2.1, M.U.h_mem _ h.1.2.2⟩

/-- **p. 268, corrected.** The insurer's expected profit is the initial wealth, less the expected
damage, less the expected wealth left to the agents. (In the first display of p. 268 the signs
inside the brackets are wrong; those of problem (P') are right.) -/
theorem profit_eq {m : InsuranceMenu} (h : M.Feasible m) :
    M.profit m = M.w - M.ν * (M.d * (1 - M.r1)) - (1 - M.ν) * (M.d * (1 - M.p1)) -
      M.levelCost (M.levelMenu m) := by
  simp only [profit, levelCost, levelMenu, levels, wealth, Pair.map, Pair.mean]
  have e1 : M.U.h (M.U.u (M.w - m.hi.tn)) = _ := M.U.h_u _ h.1.1.1
  have e2 : M.U.h (M.U.u (M.w - M.d + m.hi.ta)) = _ := M.U.h_u _ h.1.1.2
  have e3 : M.U.h (M.U.u (M.w - m.lo.tn)) = _ := M.U.h_u _ h.1.2.1
  have e4 : M.U.h (M.U.u (M.w - M.d + m.lo.ta)) = _ := M.U.h_u _ h.1.2.2
  rw [e1, e2, e3, e4]
  ring

/-- **The change of variables** (Laffont-Martimort, p. 267): a menu is optimal iff its utility
levels solve the problem in levels. -/
theorem optimal_iff_levels (m : InsuranceMenu) : M.Optimal m ↔
    M.Feasible m ∧ M.LevelOptimal (M.levelMenu m) := by
  constructor
  · rintro ⟨hf, hm⟩
    refine ⟨hf, hf.2, fun y hy => ?_⟩
    have h1 := hm _ (M.ofLevels_feasible hy)
    rw [M.profit_eq hf, M.profit_eq (M.ofLevels_feasible hy),
      M.levelMenu_ofLevels hy.1.1 hy.1.2] at h1
    linarith
  · rintro ⟨hf, -, hm⟩
    refine ⟨hf, fun m' hm' => ?_⟩
    have h1 := hm _ hm'.2
    rw [M.profit_eq hf, M.profit_eq hm']
    linarith

/-! ### Elementary facts -/

theorem dp_pos : 0 < M.p1 - M.p0 := sub_pos.2 M.p_lt

theorem dr_pos : 0 < M.r1 - M.r0 := sub_pos.2 M.r_lt

/-- The low-risk agent is the better risk also without effort: `π(θ̄, 0) < π(θ, 0)`. -/
theorem r0_lt_p0 : M.r0 < M.p0 := by linarith [M.gap, M.risk]

theorem r1_pos : 0 < M.r1 := M.r0_nonneg.trans_lt M.r_lt

theorem p1_pos : 0 < M.p1 := M.r1_pos.trans M.risk

theorem r1_lt : M.r1 < 1 := M.risk.trans M.p1_lt

/-- The least differential of utilities that induces effort from the low-risk agent. -/
noncomputable def kLow : ℝ := M.ψ / (M.p1 - M.p0)

/-- The least differential of utilities that induces effort from the high-risk agent. -/
noncomputable def kHigh : ℝ := M.ψ / (M.r1 - M.r0)

/-- The differential of utilities without insurance, `u(w) - u(w - d)`. -/
def stakeGap : ℝ := M.U.u M.w - M.U.u (M.w - M.d)

theorem kHigh_pos : 0 < M.kHigh := div_pos M.ψ_pos M.dr_pos

/-- **p. 267.** Under (7.32) effort is easier to induce from the high-risk agent. -/
theorem kHigh_lt_kLow : M.kHigh < M.kLow := div_lt_div_of_pos_left M.ψ_pos M.dp_pos M.gap

theorem kLow_pos : 0 < M.kLow := M.kHigh_pos.trans M.kHigh_lt_kLow

theorem kLow_le_stake : M.kLow ≤ M.stakeGap := M.stake

theorem stakeGap_pos : 0 < M.stakeGap := M.kLow_pos.trans_le M.kLow_le_stake

theorem kLow_mul : M.kLow * (M.p1 - M.p0) = M.ψ := div_mul_cancel₀ _ M.dp_pos.ne'

theorem kHigh_mul : M.kHigh * (M.r1 - M.r0) = M.ψ := div_mul_cancel₀ _ M.dr_pos.ne'

/-- **(7.29), (7.36)**: the low-risk agent exerts effort iff the differential is at least
`ψ/Δπ(θ)`. -/
theorem low_effort_iff (x : Pair) : M.vLow x false ≤ M.vLow x true ↔ M.kLow ≤ x.hi - x.lo := by
  rw [kLow, div_le_iff₀ M.dp_pos]
  simp only [vLow, pLow, cost, Pair.mean, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- **(7.28), (7.35)**: the high-risk agent exerts effort iff the differential is at least
`ψ/Δπ(θ̄)`. -/
theorem high_effort_iff (x : Pair) : M.vHigh x false ≤ M.vHigh x true ↔ M.kHigh ≤ x.hi - x.lo := by
  rw [kHigh, div_le_iff₀ M.dr_pos]
  simp only [vHigh, pHigh, cost, Pair.mean, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- **p. 266.** Both risks exert effort without insurance, so (7.25) and (7.26) are the payoffs with
effort; and the low-risk agent's reservation utility is higher. -/
theorem claim_7_reservation : M.reserveHigh = M.vHigh M.autarky true ∧
    M.reserveLow = M.vLow M.autarky true ∧ M.reserveHigh < M.reserveLow := by
  have hg : M.autarky.hi - M.autarky.lo = M.stakeGap := rfl
  have h1 : M.reserveHigh = M.vHigh M.autarky true :=
    max_eq_right ((M.high_effort_iff _).2 (hg ▸ (M.kHigh_lt_kLow.le.trans M.kLow_le_stake)))
  have h2 : M.reserveLow = M.vLow M.autarky true :=
    max_eq_right ((M.low_effort_iff _).2 (hg ▸ M.kLow_le_stake))
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have := mul_pos (sub_pos.2 M.risk) M.stakeGap_pos
  simp only [vHigh, vLow, pHigh, pLow, cost, Pair.mean, ↓reduceIte, stakeGap, autarky] at this ⊢
  nlinarith

/-- The expected utility of consumption of the low-risk agent without insurance, `U₀ + ψ`. -/
def base : ℝ := M.autarky.mean M.p1

theorem base_eq : M.base = M.reserveLow + M.ψ := by
  rw [M.claim_7_reservation.2.1]; simp [vLow, pLow, cost, base]

theorem reserveHigh_eq :
    M.reserveHigh + M.ψ = M.base - (M.p1 - M.r1) * M.stakeGap := by
  rw [M.claim_7_reservation.1]
  simp only [vHigh, pHigh, cost, base, stakeGap, Pair.mean, autarky, ↓reduceIte]
  ring

/-- **(7.39)-(7.42)** (Laffont-Martimort, pp. 272-273). The menu in which the low-risk agent bears
the risk `g`: he gets his reservation utility, the high-risk agent bears the least risk that induces
effort, and he is indifferent between the two contracts. -/
noncomputable def menuAt (g : ℝ) : LevelMenu :=
  ⟨⟨M.base - (M.p1 - M.r1) * g + (1 - M.r1) * M.kHigh, M.base - (M.p1 - M.r1) * g - M.r1 * M.kHigh⟩,
    ⟨M.base + (1 - M.p1) * g, M.base - M.p1 * g⟩⟩

/-- The formulas (7.39)-(7.42) in the book's notation. -/
theorem equation_7_39_7_42 (g : ℝ) :
    (M.menuAt g).L.hi = M.reserveLow + M.ψ + (1 - M.p1) * g ∧
      (M.menuAt g).L.lo = M.reserveLow + M.ψ - M.p1 * g ∧
      (M.menuAt g).H.hi = M.reserveLow + M.ψ + (1 - M.r1) * (M.ψ / (M.r1 - M.r0)) -
        (M.p1 - M.r1) * g ∧
      (M.menuAt g).H.lo = M.reserveLow + M.ψ - M.r1 * (M.ψ / (M.r1 - M.r0)) -
        (M.p1 - M.r1) * g := by
  simp only [menuAt, base_eq, kHigh]
  refine ⟨trivial, trivial, by ring, by ring⟩

theorem menuAt_mean (g : ℝ) : (M.menuAt g).L.mean M.p1 = M.base ∧
    (M.menuAt g).H.mean M.r1 = M.base - (M.p1 - M.r1) * g ∧
    (M.menuAt g).L.mean M.r1 = M.base - (M.p1 - M.r1) * g ∧
    (M.menuAt g).L.hi - (M.menuAt g).L.lo = g ∧
    (M.menuAt g).H.hi - (M.menuAt g).H.lo = M.kHigh := by
  simp only [menuAt, Pair.mean]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- For `g` between `ψ/Δπ(θ)` and `u(w) - u(w - d)` all utility levels lie between those without
insurance; hence they are in the domain. -/
theorem menuAt_between {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    (M.autarky.lo ≤ (M.menuAt g).L.lo ∧ (M.menuAt g).L.lo ≤ (M.menuAt g).L.hi ∧
      (M.menuAt g).L.hi ≤ M.autarky.hi) ∧
    M.autarky.lo ≤ (M.menuAt g).H.lo ∧ (M.menuAt g).H.lo ≤ (M.menuAt g).H.hi ∧
      (M.menuAt g).H.hi ≤ (M.menuAt g).L.hi := by
  have hp := M.p1_pos
  have hr := M.r1_pos
  have hp1 : 0 < 1 - M.p1 := sub_pos.2 M.p1_lt
  have hr1 : 0 < 1 - M.r1 := sub_pos.2 M.r1_lt
  have hk := M.kHigh_pos
  have hkk : M.kHigh ≤ g := M.kHigh_lt_kLow.le.trans h1
  have hpr := sub_pos.2 M.risk
  have hb : M.base = M.autarky.lo + M.p1 * M.stakeGap ∧
      M.base = M.autarky.hi - (1 - M.p1) * M.stakeGap := by
    simp only [base, stakeGap, Pair.mean, autarky]; constructor <;> ring
  have e1 := mul_le_mul_of_nonneg_left h2 hp.le
  have e2 := mul_le_mul_of_nonneg_left h2 hp1.le
  have e3 := mul_le_mul_of_nonneg_left hkk hr.le
  have e4 := mul_le_mul_of_nonneg_left hkk hr1.le
  have e5 := mul_le_mul_of_nonneg_left h2 hpr.le
  have e6 := mul_le_mul_of_nonneg_left (hkk.trans h2) hr.le
  simp only [menuAt]
  refine ⟨⟨by linarith [hb.1], by linarith, by linarith [hb.2]⟩, ?_, by linarith, by linarith⟩
  linarith [hb.1]

theorem autarky_mem : M.autarky.InSet M.U.levels := ⟨M.U.u_mem _ M.w_mem, M.U.u_mem _ M.wd_mem⟩

theorem menuAt_mem {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    (M.menuAt g).H.InSet M.U.levels ∧ (M.menuAt g).L.InSet M.U.levels := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := M.menuAt_between h1 h2
  have hm := M.autarky_mem
  have key : ∀ v, M.autarky.lo ≤ v → v ≤ M.autarky.hi → v ∈ M.U.levels :=
    fun v h h' => M.U.mem_of_between hm.2 hm.1 h h'
  exact ⟨⟨key _ (b1.trans b2) (b3.trans a3), key _ b1 (b2.trans (b3.trans a3))⟩,
    key _ (a1.trans a2) a3, key _ a1 (a2.trans a3)⟩

/-- **Feasibility of the menus (7.39)-(7.42) in the full problem.** For
`ψ/Δπ(θ) ≤ g ≤ u(w) - u(w - d)` the menu satisfies every constraint, joint deviations included,
provided
`(π(θ, 0) - π(θ̄, 1)) ψ/Δπ(θ̄) + ψ ≤ (π(θ, 1) - π(θ̄, 1)) g`, which is the statement that the
low-risk agent does not gain by lying and shirking. -/
theorem insurance_feasible_iff {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    M.LevelFeasible (M.menuAt g) ↔
      M.ψ + (M.p0 - M.r1) * M.kHigh ≤ (M.p1 - M.r1) * g := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := M.menuAt_mean g
  have hs := mul_le_mul_of_nonneg_left h2 (sub_pos.2 M.risk).le
  have e : (M.menuAt g).H.mean M.p0 = M.base - (M.p1 - M.r1) * g + (M.p0 - M.r1) * M.kHigh := by
    rw [← m5, ← m2]; simp only [Pair.mean]; ring
  have e' : (M.menuAt g).H.mean M.p1 = M.base - (M.p1 - M.r1) * g + (M.p1 - M.r1) * M.kHigh := by
    rw [← m5, ← m2]; simp only [Pair.mean]; ring
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have := h false
    simp only [vLow, pLow, cost, ↓reduceIte, Bool.false_eq_true, m1, e] at this
    linarith
  · intro h
    have hL := (M.low_effort_iff (M.menuAt g).L).2 (by rw [m4]; exact h1)
    have hH := (M.high_effort_iff (M.menuAt g).H).2 (by rw [m5])
    have hHL := (M.high_effort_iff (M.menuAt g).L).2
      (by rw [m4]; exact M.kHigh_lt_kLow.le.trans h1)
    have htr : M.vHigh (M.menuAt g).L true = M.vHigh (M.menuAt g).H true := by
      simp only [vHigh, pHigh, ↓reduceIte, m2, m3]
    refine ⟨M.menuAt_mem h1 h2, ⟨?_, ?_⟩, ⟨Bool.forall_bool.2 ⟨hH, le_rfl⟩,
      Bool.forall_bool.2 ⟨hL, le_rfl⟩⟩, Bool.forall_bool.2 ⟨hHL.trans htr.le, htr.le⟩,
      Bool.forall_bool.2 ⟨?_, ?_⟩⟩
    · have := M.reserveHigh_eq
      simp only [vHigh, pHigh, cost, ↓reduceIte, m2]
      linarith
    · have := M.base_eq
      simp only [vLow, pLow, cost, ↓reduceIte, m1]
      linarith
    · simp only [vLow, pLow, cost, ↓reduceIte, Bool.false_eq_true, m1, e]
      linarith
    · have := mul_le_mul_of_nonneg_left (M.kHigh_lt_kLow.le.trans h1) (sub_pos.2 M.risk).le
      simp only [vLow, pLow, cost, ↓reduceIte, m1, e']
      linarith

/-- **The omitted constraint (7.31)** holds at all the menus (7.39)-(7.42) when
`π(θ̄, 1) ≤ π(θ, 0)`, the condition of p. 270. -/
theorem insurance_feasible (hsc : M.r1 ≤ M.p0) {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    M.LevelFeasible (M.menuAt g) := by
  refine (M.insurance_feasible_iff h1 h2).2 ?_
  have e1 := M.kLow_mul
  have e2 := mul_le_mul_of_nonneg_left M.kHigh_lt_kLow.le (sub_nonneg.2 hsc)
  have e3 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 M.risk).le
  nlinarith

/-- The expected wealth left to the agents by the menu (7.39)-(7.42). -/
noncomputable def riskCost (g : ℝ) : ℝ := M.levelCost (M.menuAt g)

/-- The cheapest way to leave a mean utility of at least `m` and a differential of at least `g > 0`:
the pair with exactly this mean and differential. -/
theorem cheapest_pair {U : Utility} (hU : U.RiskAverse) {p m g : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hg : 0 < g) (hb : (⟨m + (1 - p) * g, m - p * g⟩ : Pair).InSet U.levels) {v : Pair}
    (hv : v.InSet U.levels) (h1 : g ≤ v.hi - v.lo) (h2 : m ≤ v.mean p) :
    ((⟨m + (1 - p) * g, m - p * g⟩ : Pair).map U.h).mean p ≤ (v.map U.h).mean p ∧
      ((v.map U.h).mean p ≤ ((⟨m + (1 - p) * g, m - p * g⟩ : Pair).map U.h).mean p →
        v = ⟨m + (1 - p) * g, m - p * g⟩) := by
  let B : Binary := ⟨0, p, p * g, le_rfl, hp0, hp1, mul_pos hp0 hg⟩
  have hd : B.psi / B.dp = g := by
    change p * g / (p - 0) = g
    rw [sub_zero, mul_div_cancel_left₀ _ hp0.ne']
  have hbind : B.binding (m - p * g) = ⟨m + (1 - p) * g, m - p * g⟩ := by
    simp only [Binary.binding, hd]
    change (⟨m - p * g + p * g + (1 - p) * g, m - p * g + p * g - p * g⟩ : Pair) = _
    congr 1 <;> ring
  have hf : B.LevelFeasible U (m - p * g) v := by
    refine ⟨hv, B.level_ic_iff.2 (hd.symm ▸ h1), ?_⟩
    change m - p * g ≤ v.mean p - p * g
    linarith
  have h := Binary.binding_cheapest (B := B) (U := U) (U0 := m - p * g) (by rw [hbind]; exact hb) hf
  have hc : B.secondBestCost U (m - p * g) =
      ((⟨m + (1 - p) * g, m - p * g⟩ : Pair).map U.h).mean p := by
    rw [B.secondBestCost_eq, Binary.bindingContract, hbind]
  rw [hc, hbind] at h
  exact ⟨h.1, h.2 hU⟩

/-- The constraints of the reduced problem (P') of p. 268, (7.34)-(7.37), with the high-risk agent's
participation constraint (7.25). The low-risk agent's adverse selection constraint is left out. -/
def ReducedFeasible (x : LevelMenu) : Prop :=
  (x.H.InSet M.U.levels ∧ x.L.InSet M.U.levels) ∧
    (M.reserveHigh ≤ M.vHigh x.H true ∧ M.reserveLow ≤ M.vLow x.L true) ∧
    (M.kHigh ≤ x.H.hi - x.H.lo ∧ M.kLow ≤ x.L.hi - x.L.lo) ∧
    x.L.mean M.r1 ≤ x.H.mean M.r1

/-- **(7.33)-(7.37)** (Laffont-Martimort, pp. 267-268). The full constraints imply the reduced ones.
By (7.32) the high-risk agent exerts effort also when he takes the other contract, so (7.30) is
exactly (7.34): the full constraints are the reduced ones and the low-risk agent's constraint
(7.31). -/
theorem equation_7_33_7_37 (x : LevelMenu) : M.LevelFeasible x ↔
    M.ReducedFeasible x ∧ ∀ e, M.vLow x.H e ≤ M.vLow x.L true := by
  have key : M.vHigh x.L true ≤ M.vHigh x.H true ↔ x.L.mean M.r1 ≤ x.H.mean M.r1 := by
    simp only [vHigh, pHigh, cost, ↓reduceIte]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨m, p, ⟨eH, eL⟩, iH, iL⟩
    exact ⟨⟨m, p, ⟨(M.high_effort_iff _).1 (eH false), (M.low_effort_iff _).1 (eL false)⟩,
      key.1 (iH true)⟩, iL⟩
  · rintro ⟨⟨m, p, ⟨gH, gL⟩, i⟩, iL⟩
    have h1 := (M.high_effort_iff x.L).2 (M.kHigh_lt_kLow.le.trans gL)
    exact ⟨m, p, ⟨Bool.forall_bool.2 ⟨(M.high_effort_iff _).2 gH, le_rfl⟩,
      Bool.forall_bool.2 ⟨(M.low_effort_iff _).2 gL, le_rfl⟩⟩,
      Bool.forall_bool.2 ⟨h1.trans (key.2 i), key.2 i⟩, iL⟩

/-- The menus (7.39)-(7.42) satisfy the reduced constraints. -/
theorem menuAt_reduced {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    M.ReducedFeasible (M.menuAt g) := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := M.menuAt_mean g
  have hs := mul_le_mul_of_nonneg_left h2 (sub_pos.2 M.risk).le
  have hr := M.reserveHigh_eq
  have hb := M.base_eq
  refine ⟨M.menuAt_mem h1 h2, ⟨?_, ?_⟩, ⟨m5.ge, by rw [m4]; exact h1⟩, by rw [m2, m3]⟩
  · simp only [vHigh, pHigh, cost, ↓reduceIte, m2]; linarith
  · simp only [vLow, pLow, cost, ↓reduceIte, m1]; linarith

/-- **The lower bound.** Every menu that satisfies the reduced constraints costs at least as much as
one of the menus (7.39)-(7.42) with `ψ/Δπ(θ) ≤ g ≤ u(w) - u(w - d)`, and strictly more unless it is
that menu. -/
theorem insurance_lower {x : LevelMenu} (hx : M.ReducedFeasible x) :
    ∃ g, M.kLow ≤ g ∧ g ≤ M.stakeGap ∧ M.riskCost g ≤ M.levelCost x ∧
      (M.levelCost x ≤ M.riskCost g → x = M.menuAt g) := by
  obtain ⟨⟨mH, mL⟩, ⟨pH, pL⟩, ⟨gH, gL⟩, hIH⟩ := hx
  have hpr := sub_pos.2 M.risk
  set y := x.L.hi - x.L.lo with hy
  have h1 : M.kLow ≤ min y M.stakeGap := le_min gL M.kLow_le_stake
  have h2 : min y M.stakeGap ≤ M.stakeGap := min_le_right _ _
  have hb := M.menuAt_mem h1 h2
  have hmL : M.base ≤ x.L.mean M.p1 := by
    have := M.base_eq
    simp only [vLow, pLow, cost, ↓reduceIte] at pL
    linarith
  have hrL : x.L.mean M.r1 = x.L.mean M.p1 - (M.p1 - M.r1) * y := by
    rw [hy]; simp only [Pair.mean]; ring
  have hmH : M.base - (M.p1 - M.r1) * min y M.stakeGap ≤ x.H.mean M.r1 := by
    have h3 := M.reserveHigh_eq
    simp only [vHigh, pHigh, cost, ↓reduceIte] at pH
    rcases le_total y M.stakeGap with hc | hc
    · rw [min_eq_left hc]; linarith
    · rw [min_eq_right hc]; linarith
  obtain ⟨cH, uH⟩ := cheapest_pair M.riskAverse M.r1_pos M.r1_lt M.kHigh_pos hb.1 mH gH hmH
  obtain ⟨cL, uL⟩ := cheapest_pair M.riskAverse M.p1_pos M.p1_lt (M.kLow_pos.trans_le h1) hb.2 mL
    (min_le_left _ _) hmL
  have hν := M.ν_pos
  have hν1 := sub_pos.2 M.ν_lt
  have cH' := mul_le_mul_of_nonneg_left cH hν.le
  have cL' := mul_le_mul_of_nonneg_left cL hν1.le
  refine ⟨min y M.stakeGap, h1, h2, add_le_add cH' cL', fun hle => ?_⟩
  have hle' : M.ν * (x.H.map M.U.h).mean M.r1 + (1 - M.ν) * (x.L.map M.U.h).mean M.p1 ≤
    M.ν * ((M.menuAt (min y M.stakeGap)).H.map M.U.h).mean M.r1 +
      (1 - M.ν) * ((M.menuAt (min y M.stakeGap)).L.map M.U.h).mean M.p1 := hle
  have h5 := uH (le_of_mul_le_mul_left (by
    change _ ≤ M.ν * ((M.menuAt (min y M.stakeGap)).H.map M.U.h).mean M.r1
    have : (1 - M.ν) * ((M.menuAt (min y M.stakeGap)).L.map M.U.h).mean M.p1 ≤ _ := cL'
    linarith) hν)
  have h6 := uL (le_of_mul_le_mul_left (by
    change _ ≤ (1 - M.ν) * ((M.menuAt (min y M.stakeGap)).L.map M.U.h).mean M.p1
    have : M.ν * ((M.menuAt (min y M.stakeGap)).H.map M.U.h).mean M.r1 ≤ _ := cH'
    linarith) hν1)
  obtain ⟨H, L⟩ := x
  exact congrArg₂ LevelMenu.mk h5 h6

/-- **The full problem is the one-variable problem** (Laffont-Martimort, p. 273). If
`π(θ̄, 1) ≤ π(θ, 0)`, a menu is optimal among all feasible menus iff it is the menu (7.39)-(7.42)
for a `g` that minimises the cost on `[ψ/Δπ(θ), u(w) - u(w - d)]`. The upper bound, absent from the
book, is the high-risk agent's participation constraint. -/
theorem insurance_optimal_iff (hsc : M.r1 ≤ M.p0) (x : LevelMenu) : M.LevelOptimal x ↔
    ∃ g, MinOn M.riskCost M.kLow M.stakeGap g ∧ x = M.menuAt g := by
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨g, h1, h2, -, h4⟩ := M.insurance_lower ((M.equation_7_33_7_37 _).1 hf).1
    have hg := h4 (hm _ (M.insurance_feasible hsc h1 h2))
    refine ⟨g, ⟨⟨h1, h2⟩, fun y hy => ?_⟩, hg⟩
    have := hm _ (M.insurance_feasible hsc hy.1 hy.2)
    rwa [hg] at this
  · rintro ⟨g, ⟨⟨h1, h2⟩, hm⟩, rfl⟩
    refine ⟨M.insurance_feasible hsc h1 h2, fun y hy => ?_⟩
    obtain ⟨g', h1', h2', h3, -⟩ := M.insurance_lower ((M.equation_7_33_7_37 _).1 hy).1
    exact (hm g' ⟨h1', h2'⟩).trans h3

/-- The solutions of the reduced problem (P'), for all parameters: the menus (7.39)-(7.42) at the
minimiser of the cost. -/
theorem reduced_optimal_iff (x : LevelMenu) :
    (M.ReducedFeasible x ∧ ∀ y, M.ReducedFeasible y → M.levelCost x ≤ M.levelCost y) ↔
      ∃ g, MinOn M.riskCost M.kLow M.stakeGap g ∧ x = M.menuAt g := by
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨g, h1, h2, -, h4⟩ := M.insurance_lower hf
    have hg := h4 (hm _ (M.menuAt_reduced h1 h2))
    refine ⟨g, ⟨⟨h1, h2⟩, fun y hy => ?_⟩, hg⟩
    have := hm _ (M.menuAt_reduced hy.1 hy.2)
    rwa [hg] at this
  · rintro ⟨g, ⟨⟨h1, h2⟩, hm⟩, rfl⟩
    refine ⟨M.menuAt_reduced h1 h2, fun y hy => ?_⟩
    obtain ⟨g', h1', h2', h3, -⟩ := M.insurance_lower hy
    exact (hm g' ⟨h1', h2'⟩).trans h3

/-! ### Existence and uniqueness -/

/-- The expected wealth `p h(m + (1-p) g) + (1-p) h(m - p g)` is strictly convex along two affine
functions of `g`, one of which is not constant. -/
theorem riskCost_strictConvex : StrictConvexOn ℝ (Set.Icc M.kLow M.stakeGap) M.riskCost := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have mx := M.menuAt_mem hx.1 hx.2
  have my := M.menuAt_mem hy.1 hy.2
  have hh := M.U.h_convex
  have hν := M.ν_pos
  have hν1 := sub_pos.2 M.ν_lt
  have hp := M.p1_pos
  have hp1 := sub_pos.2 M.p1_lt
  have hr := M.r1_pos
  have hr1 := sub_pos.2 M.r1_lt
  have c1 := hh.2 mx.1.1 my.1.1 ha.le hb.le hab
  have c2 := hh.2 mx.1.2 my.1.2 ha.le hb.le hab
  have c3 := M.riskAverse.2 mx.2.1 my.2.1 (by
    simp only [menuAt]; intro h; exact hxy (mul_left_cancel₀ hp1.ne' (by linarith))) ha hb hab
  have c4 := hh.2 mx.2.2 my.2.2 ha.le hb.le hab
  have hb' : b = 1 - a := by linarith
  have e1 : a • (M.menuAt x).H.hi + b • (M.menuAt y).H.hi = (M.menuAt (a • x + b • y)).H.hi := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  have e2 : a • (M.menuAt x).H.lo + b • (M.menuAt y).H.lo = (M.menuAt (a • x + b • y)).H.lo := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  have e3 : a • (M.menuAt x).L.hi + b • (M.menuAt y).L.hi = (M.menuAt (a • x + b • y)).L.hi := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  have e4 : a • (M.menuAt x).L.lo + b • (M.menuAt y).L.lo = (M.menuAt (a • x + b • y)).L.lo := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  rw [e1] at c1
  rw [e2] at c2
  rw [e3] at c3
  rw [e4] at c4
  simp only [riskCost, levelCost, Pair.map, Pair.mean, smul_eq_mul] at c1 c2 c3 c4 ⊢
  have d1 := mul_le_mul_of_nonneg_left c1 (mul_pos hν hr).le
  have d2 := mul_le_mul_of_nonneg_left c2 (mul_pos hν hr1).le
  have d3 := mul_lt_mul_of_pos_left c3 (mul_pos hν1 hp)
  have d4 := mul_le_mul_of_nonneg_left c4 (mul_pos hν1 hp1).le
  linarith

theorem riskCost_continuousOn : ContinuousOn M.riskCost (Set.Icc M.kLow M.stakeGap) := by
  have hc := M.U.h_continuousOn
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ g ∈ Set.Icc M.kLow M.stakeGap, f g ∈ M.U.levels) →
      ContinuousOn (fun g => M.U.h (f g)) (Set.Icc M.kLow M.stakeGap) :=
    fun f hf hm => hc.comp hf.continuousOn hm
  have k1 := key (fun g => (M.menuAt g).H.hi) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).1.1
  have k2 := key (fun g => (M.menuAt g).H.lo) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).1.2
  have k3 := key (fun g => (M.menuAt g).L.hi) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).2.1
  have k4 := key (fun g => (M.menuAt g).L.lo) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).2.2
  exact ((((k1.const_smul M.r1).add (k2.const_smul (1 - M.r1))).const_smul M.ν).add
    (((k3.const_smul M.p1).add (k4.const_smul (1 - M.p1))).const_smul (1 - M.ν)))

/-- The risk `Δu^SB` borne by the low-risk agent exists and is unique. No concavity assumption is
needed: the insurer's objective is always strictly concave in the risk. -/
theorem risk_existsUnique : ∃! g, MinOn M.riskCost M.kLow M.stakeGap g :=
  minOn_existsUnique M.kLow_le_stake M.riskCost_continuousOn M.riskCost_strictConvex

/-- **Existence and uniqueness of the optimal menu of insurance contracts** among all feasible
menus, when `π(θ̄, 1) ≤ π(θ, 0)`. -/
theorem insurance_existsUnique (hsc : M.r1 ≤ M.p0) : ∃! m, M.Optimal m := by
  obtain ⟨g, hg, huniq⟩ := M.risk_existsUnique
  have hx : M.LevelOptimal (M.menuAt g) := (M.insurance_optimal_iff hsc _).2 ⟨g, hg, rfl⟩
  have hf := M.ofLevels_feasible hx.1
  refine ⟨M.ofLevels (M.menuAt g), (M.optimal_iff_levels _).2 ⟨hf, ?_⟩, fun m hm => ?_⟩
  · rw [M.levelMenu_ofLevels hx.1.1.1 hx.1.1.2]; exact hx
  · obtain ⟨hf', ho⟩ := (M.optimal_iff_levels _).1 hm
    obtain ⟨g', hg', he⟩ := (M.insurance_optimal_iff hsc _).1 ho
    rw [huniq g' hg'] at he
    rw [← he]
    have e1 : M.U.h (M.U.u (M.w - m.hi.tn)) = _ := M.U.h_u _ hf'.1.1.1
    have e2 : M.U.h (M.U.u (M.w - M.d + m.hi.ta)) = _ := M.U.h_u _ hf'.1.1.2
    have e3 : M.U.h (M.U.u (M.w - m.lo.tn)) = _ := M.U.h_u _ hf'.1.2.1
    have e4 : M.U.h (M.U.u (M.w - M.d + m.lo.ta)) = _ := M.U.h_u _ hf'.1.2.2
    obtain ⟨⟨a, b⟩, c, d⟩ := m
    simp only [ofLevels, levelMenu, levels, wealth, Pair.map] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    simp

end InsuranceModel

end Incentives.MixedModels
