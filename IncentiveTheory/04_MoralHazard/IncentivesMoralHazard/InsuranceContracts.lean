/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.FinancialContracts
import IncentivesMoralHazard.Quadratic
import Mathlib.Analysis.Convex.Deriv

/-!
# Insurance contracts

Laffont and Martimort, Section 4.9.5 (pp. 177-179). The agent has wealth `w` and loses `d` with
probability `1 - π(e)`; the premiums are `z`, so the agent ends with `(w - z̄, w - d - z̲)`.

* Monopoly: `equation_4_76_4_79`, `equation_4_80` (the agency cost rises with the reservation
  wealth when `h'` is strictly convex; `equation_4_80_printed_false` for `h'` merely convex),
  `claim_4_prudence` (`pᵤ < 3 rᵤ` makes `h'` strictly convex), `footnote_4_16`, `footnote_4_17`.
* Competition: `equation_4_87` (the equilibrium contract exists, is unique and leaves the agent the
  utility `U^M` that solves (4.87)), `competitive_exists`, `equation_4_83_4_86`,
  `competitive_kt_sufficient`, `claim_4_competitive_loss` (`U^M < U*`),
  `claim_4_market_breakdown`, `claim_4_no_breakdown`, `claim_4_social_value_printed_false`.
-/

namespace Incentives.MoralHazard

open Binary

variable {B : Binary} {U : Utility}

/-- Wealth without insurance: `w` with no accident and `w - d` with one. -/
def uninsured (w d : ℝ) : Pair := ⟨w, w - d⟩

/-- The agent's utility without insurance, `Û = max_e {π(e) u(w) + (1 - π(e)) u(w - d) - ψ(e)}`
(p. 179). -/
noncomputable def noInsurance (B : Binary) (U : Utility) (w d : ℝ) : ℝ :=
  max (B.agentUtility U (uninsured w d) true) (B.agentUtility U (uninsured w d) false)

/-- **Footnote 16** (p. 177), corrected at equality: without insurance the agent (weakly) prefers
to exert effort exactly when `u(w) - u(w - d) ≥ ψ / Δπ`; the reservation utility is then
`π₁ u(w) + (1 - π₁) u(w - d) - ψ`, and otherwise `π₀ u(w) + (1 - π₀) u(w - d)`. -/
theorem footnote_4_16 (w d : ℝ) :
    (B.psi / B.dp ≤ U.u w - U.u (w - d) → noInsurance B U w d =
      B.p1 * U.u w + (1 - B.p1) * U.u (w - d) - B.psi) ∧
    (U.u w - U.u (w - d) ≤ B.psi / B.dp → noInsurance B U w d =
      B.p0 * U.u w + (1 - B.p0) * U.u (w - d)) := by
  have hd := B.dp_pos
  have e1 : B.agentUtility U (uninsured w d) true =
      B.p1 * U.u w + (1 - B.p1) * U.u (w - d) - B.psi := rfl
  have e0 : B.agentUtility U (uninsured w d) false =
      B.p0 * U.u w + (1 - B.p0) * U.u (w - d) := sub_zero _
  have e2 : B.agentUtility U (uninsured w d) true - B.agentUtility U (uninsured w d) false =
      (U.u w - U.u (w - d)) * B.dp - B.psi := by rw [e1, e0]; unfold dp; ring
  constructor
  · intro h
    rw [div_le_iff₀ hd] at h
    rw [← e1]; exact max_eq_left (by linarith)
  · intro h
    rw [le_div_iff₀ hd] at h
    rw [← e0]; exact max_eq_right (by linarith)

/-- **The monopolistic insurer, (4.76)-(4.79)** (pp. 177-178). Premiums maximize
`π₁ z̄ + (1 - π₁) z̲` subject to (4.76)-(4.77) exactly when the wealth they leave is the cheapest
way to induce effort with reservation utility `u(ŵ)`. The unique optimal contract makes both
constraints bind; its cost is (4.78), and the cost with verifiable effort is (4.79). -/
theorem equation_4_76_4_79 (hU : U.RiskAverse) {w d what : ℝ}
    (hb : (B.binding (U.u what)).InSet U.levels) :
    (∀ z, IsOptimalLoan B U (U.u what) (uninsured w d) 0 z ↔
      netPayment (uninsured w d) z = B.bindingContract U (U.u what)) ∧
    ((B.bindingContract U (U.u what)).map U.u).mean B.p0 =
      ((B.bindingContract U (U.u what)).map U.u).mean B.p1 - B.psi ∧
    ((B.bindingContract U (U.u what)).map U.u).mean B.p1 - B.psi = U.u what ∧
    (B.bindingContract U (U.u what)).mean B.p1 =
      B.p1 * U.h (U.u what + B.psi + (1 - B.p1) * (B.psi / B.dp)) +
        (1 - B.p1) * U.h (U.u what + B.psi - B.p1 * (B.psi / B.dp)) ∧
    (∀ c, B.Accepts U (U.u what) true c → U.h (U.u what + B.psi) ≤ c.mean B.p1) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := proposition_4_4 hU hb
  have hl : U.u what + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between (U.u what)
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  refine ⟨fun z => ?_, h3, h4, rfl, (claim_4_first_best_contract hl).2.1⟩
  rw [claim_4_financial_change_of_variables]
  exact ⟨h2 _, fun h => by rw [h]; exact h1⟩

/-- **The agency cost** `AC = C^SB - C^FB` (p. 178), as a function of the reservation utility. -/
noncomputable def agencyCost (B : Binary) (U : Utility) (R : ℝ) : ℝ :=
  B.secondBestCost U R - U.h (R + B.psi)

/-- **(4.80)** (p. 178). The derivative of the agency cost with respect to the certainty equivalent
`ŵ` is `u'(ŵ) (π₁ h'(·) + (1 - π₁) h'(·) - h'(ψ + u(ŵ)))`, where `h' = 1 / u'(h)`. It is nonnegative
when `h'` is convex and positive when `h'` is strictly convex. -/
theorem equation_4_80 {du : ℝ → ℝ} (hdu : U.HasMarginal du) {what : ℝ}
    (hw : what ∈ interior U.transfers)
    (hb : (B.binding (U.u what)).InSet (interior U.levels)) :
    let h' : ℝ → ℝ := fun v => 1 / du (U.h v)
    let D := du what * (B.p1 * h' (B.binding (U.u what)).hi +
      (1 - B.p1) * h' (B.binding (U.u what)).lo - h' (B.psi + U.u what))
    HasDerivAt (fun x => agencyCost B U (U.u x)) D what ∧
      (ConvexOn ℝ (interior U.levels) h' → 0 ≤ D) ∧
      (StrictConvexOn ℝ (interior U.levels) h' → 0 < D) := by
  intro h' D
  obtain ⟨hd, hpos⟩ := hdu what hw
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨b1, b2⟩ := B.binding_between (U.u what)
  have hm : B.psi + U.u what ∈ interior U.levels := by
    rw [add_comm]
    exact U.levels_convex.interior.ordConnected.out hb.2 hb.1 ⟨b1.le, b2.le⟩
  have hmean : B.p1 * (B.binding (U.u what)).hi + (1 - B.p1) * (B.binding (U.u what)).lo =
      B.psi + U.u what := by
    have := B.binding_mean (U.u what); unfold Pair.mean at this; linarith
  have hne := (B.binding_lt (U.u what)).ne'
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have k1 : HasDerivAt (fun x => U.u x + B.psi + (1 - B.p1) * (B.psi / B.dp)) (du what) what :=
      (hd.add_const _).add_const _
    have k2 : HasDerivAt (fun x => U.u x + B.psi - B.p1 * (B.psi / B.dp)) (du what) what :=
      (hd.add_const _).sub_const _
    have k3 : HasDerivAt (fun x => U.u x + B.psi) (du what) what := hd.add_const _
    have j1 := (U.hasDerivAt_h hdu hb.1).comp what k1
    have j2 := (U.hasDerivAt_h hdu hb.2).comp what k2
    have hm' := hm
    rw [add_comm] at hm'
    have j3 := (U.hasDerivAt_h hdu hm').comp what k3
    refine (((j1.const_mul B.p1).add (j2.const_mul (1 - B.p1))).sub j3).congr_deriv ?_
    simp only [D, h', add_comm B.psi]; ring
  · have := h.2 hb.1 hb.2 hp.le hq.le (by ring)
    simp only [smul_eq_mul, hmean] at this
    exact mul_nonneg hpos.le (by linarith)
  · have := h.2 hb.1 hb.2 hne hp hq (by ring)
    simp only [smul_eq_mul, hmean] at this
    exact mul_pos hpos (by linarith)

/-- **The strict inequality (4.80) needs `h'` strictly convex.** For the quadratic
`h(v) = v + r v² / 2` of p. 162, `h'(v) = 1 + r v` is convex, but the agency cost does not depend on
the agent's reservation utility at all. -/
theorem equation_4_80_printed_false {r : ℝ} (hr : 0 < r) :
    (∀ v, HasDerivAt (quadUtility r hr).h (1 + r * v) v) ∧
      ConvexOn ℝ Set.univ (fun v => 1 + r * v) ∧
      ∀ R R', agencyCost B (quadUtility r hr) R = agencyCost B (quadUtility r hr) R' := by
  refine ⟨fun v => ?_, ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩, fun R R' => ?_⟩
  · have h1 := (hasDerivAt_id' v).add ((((hasDerivAt_id' v).pow 2).const_mul r).div_const 2)
    refine h1.congr_deriv ?_
    simp; ring
  · simp only [smul_eq_mul]; apply le_of_eq; linear_combination -hab
  · have e : ∀ R, agencyCost B (quadUtility r hr) R =
        r * (B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2) / 2 := fun R => by
      simp only [agencyCost, secondBestCost, quadUtility]; ring
    rw [e, e]

/-- **Prudence and risk aversion** (p. 178). If `u' > 0`, `u'' < 0` and the degree of prudence
`-u''' / u''` is below three times the degree of risk aversion `-u'' / u'`, then `h' = 1 / u'(h)` is
strictly convex, so (4.80) applies. -/
theorem claim_4_prudence {du ddu dddu : ℝ → ℝ} (hdu : U.HasMarginal du)
    (h2 : ∀ x ∈ interior U.transfers, HasDerivAt du (ddu x) x ∧ ddu x < 0)
    (h3 : ∀ x ∈ interior U.transfers, HasDerivAt ddu (dddu x) x)
    (hpr : ∀ x ∈ interior U.transfers, -(dddu x / ddu x) < 3 * -(ddu x / du x)) :
    StrictConvexOn ℝ (interior U.levels) fun v => 1 / du (U.h v) := by
  have hconv := U.levels_convex.interior
  have hopen : IsOpen (interior U.levels) := isOpen_interior
  have hh := fun v hv => U.hasDerivAt_h hdu (v := v) hv
  -- the second derivative of `h`
  set g : ℝ → ℝ := fun v => -ddu (U.h v) / du (U.h v) ^ 3 with hg
  have d1 : ∀ v ∈ interior U.levels, HasDerivAt (fun v => 1 / du (U.h v)) (g v) v := by
    intro v hv
    have hx := U.h_mem_interior hv
    have hp := (hdu _ hx).2
    have := (((h2 _ hx).1.comp v (hh v hv)).inv hp.ne')
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [hg, Function.comp]; field_simp
    · simp only [Function.comp, one_div, Pi.inv_apply]
  -- and its derivative, which is positive
  have d2 : ∀ v ∈ interior U.levels, HasDerivAt g
      ((3 * ddu (U.h v) ^ 2 - du (U.h v) * dddu (U.h v)) / du (U.h v) ^ 5) v := by
    intro v hv
    have hx := U.h_mem_interior hv
    have hp := (hdu _ hx).2
    have k1 := ((h3 _ hx).comp v (hh v hv)).neg
    have k2 := ((h2 _ hx).1.comp v (hh v hv)).pow 3
    have := k1.div k2 (pow_pos hp 3).ne'
    refine this.congr_deriv ?_
    simp only [Function.comp, Pi.neg_apply, Pi.pow_apply]
    field_simp
    push_cast
    ring
  have hpos : ∀ v ∈ interior U.levels,
      0 < (3 * ddu (U.h v) ^ 2 - du (U.h v) * dddu (U.h v)) / du (U.h v) ^ 5 := by
    intro v hv
    have hx := U.h_mem_interior hv
    have hp := (hdu _ hx).2
    have hn := (h2 _ hx).2
    refine div_pos ?_ (pow_pos hp 5)
    have := mul_lt_mul_of_pos_right (hpr _ hx) (mul_pos hp (neg_pos.2 hn))
    have e1 : -(dddu (U.h v) / ddu (U.h v)) * (du (U.h v) * -ddu (U.h v)) =
        du (U.h v) * dddu (U.h v) := by field_simp [hn.ne]
    have e2 : 3 * -(ddu (U.h v) / du (U.h v)) * (du (U.h v) * -ddu (U.h v)) =
        3 * ddu (U.h v) ^ 2 := by field_simp
    rw [e1, e2] at this
    linarith
  have hmono : StrictMonoOn g (interior U.levels) := by
    refine strictMonoOn_of_deriv_pos hconv (fun v hv => (d2 v hv).continuousAt.continuousWithinAt)
      fun v hv => ?_
    rw [interior_interior] at hv
    rw [(d2 v hv).deriv]; exact hpos v hv
  refine StrictMonoOn.strictConvexOn_of_deriv hconv
    (fun v hv => (d1 v hv).continuousAt.continuousWithinAt) ?_
  rw [interior_interior]
  intro a ha b hb hab
  rw [(d1 a ha).deriv, (d1 b hb).deriv]
  exact hmono ha hb hab

/-- **Footnote 17** (p. 178): with constant absolute risk aversion `r` the condition `pᵤ < 3 rᵤ`
holds (both degrees equal `r`), so `h'` is strictly convex and the agency cost strictly increases
with the agent's reservation wealth. -/
theorem footnote_4_17 {r : ℝ} (hr : 0 < r) :
    StrictConvexOn ℝ (interior (caraUtility r hr).levels)
      fun v => 1 / Real.exp (-(r * (caraUtility r hr).h v)) := by
  have d : ∀ (a x : ℝ), HasDerivAt (fun t => a * Real.exp (-(r * t)))
      (-(r * a) * Real.exp (-(r * x))) x := by
    intro a x
    have h1 : HasDerivAt (fun t : ℝ => -(r * t)) (-(r * 1)) x :=
      ((hasDerivAt_id' x).const_mul r).neg
    refine (h1.exp.const_mul a).congr_deriv ?_
    ring
  refine claim_4_prudence (ddu := fun x => -(r * 1) * Real.exp (-(r * x)))
    (dddu := fun x => -(r * -(r * 1)) * Real.exp (-(r * x))) (caraUtility_marginal hr)
    (fun x _ => ⟨by simpa using d 1 x, ?_⟩) (fun x _ => d _ x) fun x _ => ?_
  · have := mul_pos hr (Real.exp_pos (-(r * x)))
    linarith
  · have he := (Real.exp_pos (-(r * x))).ne'
    have hr' := hr.ne'
    have e1 : -(-(r * -(r * 1)) * Real.exp (-(r * x)) / (-(r * 1) * Real.exp (-(r * x)))) = r := by
      field_simp
    have e2 : -(-(r * 1) * Real.exp (-(r * x)) / Real.exp (-(r * x))) = r := by field_simp
    rw [e1, e2]; linarith

/-- The insurance contracts, in utility levels, that satisfy the incentive constraint (4.81) and the
nonnegative-profit constraint (4.82) (p. 178). -/
def CompetitiveFeasible (B : Binary) (U : Utility) (w d : ℝ) (v : Pair) : Prop :=
  v.InSet U.levels ∧ B.psi / B.dp ≤ v.hi - v.lo ∧
    0 ≤ B.p1 * (w - U.h v.hi) + (1 - B.p1) * (w - d - U.h v.lo)

/-- The competitive contract with effort (p. 178): it maximizes the agent's expected utility
`π₁ ū + (1 - π₁) u̲ - ψ` over **all** contracts that satisfy (4.81)-(4.82). -/
def IsCompetitive (B : Binary) (U : Utility) (w d : ℝ) (v : Pair) : Prop :=
  CompetitiveFeasible B U w d v ∧ ∀ v', CompetitiveFeasible B U w d v' →
    v'.mean B.p1 - B.psi ≤ v.mean B.p1 - B.psi

/-- (4.82) says that the contract costs at most the fair value `w - d (1 - π₁)` of wealth. -/
theorem profit_nonneg_iff {w d : ℝ} {v : Pair} :
    0 ≤ B.p1 * (w - U.h v.hi) + (1 - B.p1) * (w - d - U.h v.lo) ↔
      (v.map U.h).mean B.p1 ≤ w - d * (1 - B.p1) := by
  have : (v.map U.h).mean B.p1 = B.p1 * U.h v.hi + (1 - B.p1) * U.h v.lo := rfl
  rw [this]; constructor <;> intro h <;> linarith

/-- **The competitive contract and (4.87)** (pp. 178-179). If `U^M` solves (4.87), then the profile
where the incentive constraint binds and the agent gets `U^M` is a competitive contract, it is the
only one, and in it both the incentive constraint and the zero-profit constraint bind. -/
theorem equation_4_87 (hU : U.RiskAverse) {w d UM : ℝ} (hb : (B.binding UM).InSet U.levels)
    (hUM : B.p1 * U.h (UM + B.psi + (1 - B.p1) * (B.psi / B.dp)) +
      (1 - B.p1) * U.h (UM + B.psi - B.p1 * (B.psi / B.dp)) = w - d * (1 - B.p1)) :
    IsCompetitive B U w d (B.binding UM) ∧
    (∀ v, IsCompetitive B U w d v → v = B.binding UM) ∧
    (B.binding UM).mean B.p1 - B.psi = UM ∧
    (B.binding UM).hi - (B.binding UM).lo = B.psi / B.dp ∧
    B.p1 * (w - U.h (B.binding UM).hi) + (1 - B.p1) * (w - d - U.h (B.binding UM).lo) = 0 := by
  have hC : B.secondBestCost U UM = w - d * (1 - B.p1) := hUM
  have hval := (B.binding_constraints UM).2
  have hcost : ((B.binding UM).map U.h).mean B.p1 = w - d * (1 - B.p1) := hUM
  have hf : CompetitiveFeasible B U w d (B.binding UM) :=
    ⟨hb, (B.binding_spread UM).ge, profit_nonneg_iff.2 hcost.le⟩
  have key : ∀ v, CompetitiveFeasible B U w d v → UM ≤ v.mean B.p1 - B.psi →
      v = B.binding UM := by
    intro v hv hge
    refine (binding_cheapest hb ⟨hv.1, level_ic_iff.2 hv.2.1, hge⟩).2 hU ?_
    rw [hC]; exact profit_nonneg_iff.1 hv.2.2
  refine ⟨⟨hf, fun v hv => ?_⟩, fun v hv => key v hv.1 ?_, hval, B.binding_spread UM, ?_⟩
  · rw [hval]
    by_contra hcon
    have := key v hv (not_le.1 hcon).le
    rw [this, hval] at hcon
    exact hcon le_rfl
  · rw [← hval]; exact hv.2 _ hf
  · have : ((B.binding UM).map U.h).mean B.p1 =
        B.p1 * U.h (B.binding UM).hi + (1 - B.p1) * U.h (B.binding UM).lo := rfl
    linarith

/-- The cost of effort strictly increases with the utility left to the agent. -/
theorem secondBestCost_strictMono {R R' : ℝ} (h : R < R') (hb : (B.binding R).InSet U.levels)
    (hb' : (B.binding R').InSet U.levels) : B.secondBestCost U R < B.secondBestCost U R' := by
  have h1 := (U.h_lt_iff hb.1 hb'.1).2 (by simp only [binding]; linarith)
  have h2 := (U.h_lt_iff hb.2 hb'.2).2 (by simp only [binding]; linarith)
  have := mul_lt_mul_of_pos_left h1 B.p1_pos
  have := mul_lt_mul_of_pos_left h2 (sub_pos.2 B.p1_lt_one)
  change B.p1 * U.h (B.binding R).hi + (1 - B.p1) * U.h (B.binding R).lo <
    B.p1 * U.h (B.binding R').hi + (1 - B.p1) * U.h (B.binding R').lo
  linarith

/-- **Existence**: (4.87) has exactly one solution `U^M` if punishments are unbounded, the fair
wealth `W = w - d (1 - π₁)` is an admissible transfer, and the level `u(W) + (1 - π₁) ψ / Δπ` is
available (always, when `u` takes all real values). -/
theorem competitive_exists (hdeep : U.DeepPunishment) {w d : ℝ}
    (hW : w - d * (1 - B.p1) ∈ U.transfers)
    (hhi : U.u (w - d * (1 - B.p1)) + (1 - B.p1) * (B.psi / B.dp) ∈ U.levels) :
    ∃ UM, (B.binding UM).InSet U.levels ∧
      B.secondBestCost U UM = w - d * (1 - B.p1) ∧
      ∀ R, (B.binding R).InSet U.levels → B.secondBestCost U R = w - d * (1 - B.p1) → R = UM := by
  set W := w - d * (1 - B.p1) with hWdef
  have hq := sub_pos.2 B.p1_lt_one
  have hs := mul_pos hq B.spread_pos
  set b := U.u W - B.psi with hbdef
  set a := b - (1 - B.p1) * (B.psi / B.dp) with hadef
  have hab : a ≤ b := by linarith
  have hin : ∀ R ≤ b, (B.binding R).InSet U.levels := by
    intro R hR
    have h1 : (B.binding R).hi ∈ U.levels := hdeep.mem hhi (by simp only [binding]; linarith)
    exact ⟨h1, hdeep.mem h1 (B.binding_lt R).le⟩
  have hcont : ContinuousOn (B.secondBestCost U) (Set.Icc a b) := by
    have c1 : ContinuousOn (fun R => U.h (R + B.psi + (1 - B.p1) * (B.psi / B.dp)))
        (Set.Icc a b) := U.h_continuousOn.comp (by fun_prop) fun R hR => (hin R hR.2).1
    have c2 : ContinuousOn (fun R => U.h (R + B.psi - B.p1 * (B.psi / B.dp)))
        (Set.Icc a b) := U.h_continuousOn.comp (by fun_prop) fun R hR => (hin R hR.2).2
    exact (continuousOn_const.mul c1).add (continuousOn_const.mul c2)
  have hlow : B.secondBestCost U a ≤ W := by
    have e : (B.binding a).hi = U.u W := by simp only [binding]; linarith
    have h1 : U.h (B.binding a).hi = W := by rw [e]; exact U.h_u W hW
    have h2 : U.h (B.binding a).lo ≤ W := by
      rw [← h1]; exact (U.h_le_iff (hin a hab).2 (hin a hab).1).2 (B.binding_lt a).le
    change B.p1 * U.h (B.binding a).hi + (1 - B.p1) * U.h (B.binding a).lo ≤ W
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 hq.le
    linarith
  have hhigh : W ≤ B.secondBestCost U b := by
    have h1 := (U.jensen_pair B.p1_pos.le B.p1_lt_one.le (hin b le_rfl)).2
    rw [B.binding_mean, show b + B.psi = U.u W by linarith, U.h_u W hW] at h1
    exact h1
  obtain ⟨UM, hUM, hC⟩ := intermediate_value_Icc hab hcont ⟨hlow, hhigh⟩
  refine ⟨UM, hin UM hUM.2, hC, fun R hR hRC => ?_⟩
  rcases lt_trichotomy R UM with h | h | h
  · exact absurd (hRC.trans hC.symm) (secondBestCost_strictMono h hR (hin UM hUM.2)).ne
  · exact h
  · exact absurd (hC.trans hRC.symm) (secondBestCost_strictMono h (hin UM hUM.2) hR).ne

/-- **The multipliers (4.83)-(4.86)** (p. 179) of the competitive contract: with `h' = 1 / u'(h)`,
`μ̂ = 1 / (π₁ h'(ū) + (1 - π₁) h'(u̲)) > 0` and
`λ̂ = π₁ (1 - π₁) (h'(ū) - h'(u̲)) μ̂ > 0` are the only numbers that satisfy (4.83) and (4.84). -/
theorem equation_4_83_4_86 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {UM : ℝ}
    (hb : (B.binding UM).InSet (interior U.levels)) :
    let a := 1 / du (U.h (B.binding UM).hi)
    let b := 1 / du (U.h (B.binding UM).lo)
    let m := 1 / (B.p1 * a + (1 - B.p1) * b)
    let l := B.p1 * (1 - B.p1) * ((a - b) / (B.p1 * a + (1 - B.p1) * b))
    0 < m ∧ 0 < l ∧ B.p1 + l = m * B.p1 * a ∧ 1 - B.p1 - l = m * (1 - B.p1) * b ∧
      ∀ l' m' : ℝ, B.p1 + l' = m' * B.p1 * a → 1 - B.p1 - l' = m' * (1 - B.p1) * b →
        l' = l ∧ m' = m := by
  intro a b m l
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have ha : 0 < a := Utility.inv_marginal_pos hdu hb.1
  have hb' : 0 < b := Utility.inv_marginal_pos hdu hb.2
  have hab : b < a := Utility.inv_marginal_lt hU hdu hb.2 hb.1 (B.binding_lt UM)
  have hS : 0 < B.p1 * a + (1 - B.p1) * b := add_pos (mul_pos hp ha) (mul_pos hq hb')
  have hS' := hS.ne'
  have e1 : B.p1 + l = m * B.p1 * a := by simp only [l, m]; field_simp; ring
  have e2 : 1 - B.p1 - l = m * (1 - B.p1) * b := by simp only [l, m]; field_simp; ring
  refine ⟨one_div_pos.2 hS, mul_pos (mul_pos hp hq) (div_pos (sub_pos.2 hab) hS), e1, e2,
    fun l' m' h1 h2 => ?_⟩
  have hm : m' = m := by
    simp only [m]; rw [eq_div_iff hS']; linarith
  exact ⟨by rw [hm] at h1; linarith, hm⟩

/-- **The Kuhn-Tucker conditions are sufficient** (p. 179): a feasible contract with nonnegative
multipliers, (4.83)-(4.84) and complementary slackness is a competitive contract. -/
theorem competitive_kt_sufficient {du : ℝ → ℝ} (hdu : U.HasMarginal du) {w d l m : ℝ} {v : Pair}
    (hv : CompetitiveFeasible B U w d v) (hint : v.InSet (interior U.levels)) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (h1 : B.p1 + l = m * B.p1 * (1 / du (U.h v.hi)))
    (h2 : 1 - B.p1 - l = m * (1 - B.p1) * (1 / du (U.h v.lo)))
    (s1 : l * (v.hi - v.lo - B.psi / B.dp) = 0)
    (s2 : m * (B.p1 * (w - U.h v.hi) + (1 - B.p1) * (w - d - U.h v.lo)) = 0) :
    IsCompetitive B U w d v := by
  refine ⟨hv, fun v' hv' => ?_⟩
  have t1 := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex hv.1.1 hv'.1.1
    (U.hasDerivAt_h hdu hint.1).hasDerivWithinAt
  have t2 := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex hv.1.2 hv'.1.2
    (U.hasDerivAt_h hdu hint.2).hasDerivWithinAt
  have k1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg hm B.p1_pos.le)
  have k2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg hm (sub_pos.2 B.p1_lt_one).le)
  have k3 := mul_nonneg hm hv'.2.2
  have k4 := mul_le_mul_of_nonneg_left hv'.2.1 hl
  have e1 : m * B.p1 * (U.h v.hi + 1 / du (U.h v.hi) * (v'.hi - v.hi)) =
      m * B.p1 * U.h v.hi + (B.p1 + l) * (v'.hi - v.hi) := by rw [h1]; ring
  have e2 : m * (1 - B.p1) * (U.h v.lo + 1 / du (U.h v.lo) * (v'.lo - v.lo)) =
      m * (1 - B.p1) * U.h v.lo + (1 - B.p1 - l) * (v'.lo - v.lo) := by rw [h2]; ring
  rw [e1] at k1
  rw [e2] at k2
  simp only [Pair.mean]
  linarith

/-- **Complete information** (p. 179): when effort is verifiable, the best contract with effort and
nonnegative profit is full insurance at the fair wealth `W = w - d (1 - π₁)`; the agent gets
`U* = u(W) - ψ`, that is, `h(U* + ψ) = W`. -/
theorem claim_4_first_best_insurance {w d : ℝ} (hW : w - d * (1 - B.p1) ∈ U.transfers) :
    (Pair.const (w - d * (1 - B.p1))).mean B.p1 = w - d * (1 - B.p1) ∧
    B.agentUtility U (Pair.const (w - d * (1 - B.p1))) true =
      U.u (w - d * (1 - B.p1)) - B.psi ∧
    U.h (U.u (w - d * (1 - B.p1)) - B.psi + B.psi) = w - d * (1 - B.p1) ∧
    ∀ c : Pair, c.InSet U.transfers → c.mean B.p1 ≤ w - d * (1 - B.p1) →
      B.agentUtility U c true ≤ U.u (w - d * (1 - B.p1)) - B.psi := by
  refine ⟨Pair.mean_const _ _, ?_, by rw [sub_add_cancel, U.h_u _ hW], fun c hc hcost => ?_⟩
  · have : (Pair.const (w - d * (1 - B.p1))).map U.u = Pair.const (U.u (w - d * (1 - B.p1))) := rfl
    simp only [agentUtility, prob, disutility, ite_true]
    rw [this, Pair.mean_const]
  · have hv : (c.map U.u).InSet U.levels := ⟨U.u_mem _ hc.1, U.u_mem _ hc.2⟩
    obtain ⟨hm, hj⟩ := U.jensen_pair B.p1_pos.le B.p1_lt_one.le hv
    rw [map_h_map_u hc] at hj
    simp only [agentUtility, prob, disutility, ite_true]
    refine sub_le_sub_right ((U.h_le_iff hm (U.u_mem _ hW)).1 ?_) _
    rw [U.h_u _ hW]; exact hj.trans hcost

/-- **Moral hazard lowers the agent's utility** (p. 179): `U^M < U*`, by strict Jensen. -/
theorem claim_4_competitive_loss (hU : U.RiskAverse) {w d UM : ℝ}
    (hW : w - d * (1 - B.p1) ∈ U.transfers) (hb : (B.binding UM).InSet U.levels)
    (hUM : B.secondBestCost U UM = w - d * (1 - B.p1)) :
    U.h (UM + B.psi) < w - d * (1 - B.p1) ∧ UM < U.u (w - d * (1 - B.p1)) - B.psi := by
  have h := (equation_4_34 hU hb).1
  rw [hUM] at h
  refine ⟨h, ?_⟩
  have hl : UM + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between UM
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have := (U.h_lt_iff hl (U.u_mem _ hW)).1 (by rw [U.h_u _ hW]; exact h)
  linarith

/-- **When the agent works even without insurance the market does not break down.** If
`u(w) - u(w - d) ≥ ψ / Δπ` (footnote 16), buying no insurance satisfies (4.81)-(4.82), so
`U^M ≥ Û`; the inequality is strict when `u(w) - u(w - d) > ψ / Δπ`. A breakdown therefore needs an
agent who would not take care without insurance. -/
theorem claim_4_no_breakdown (hU : U.RiskAverse) {w d UM : ℝ} (hw : w ∈ U.transfers)
    (hwd : w - d ∈ U.transfers) (hb : (B.binding UM).InSet U.levels)
    (hUM : B.secondBestCost U UM = w - d * (1 - B.p1))
    (hwork : B.psi / B.dp ≤ U.u w - U.u (w - d)) :
    noInsurance B U w d ≤ UM ∧
      (B.psi / B.dp < U.u w - U.u (w - d) → noInsurance B U w d < UM) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := equation_4_87 hU hb hUM
  let v : Pair := ⟨U.u w, U.u (w - d)⟩
  have hv : CompetitiveFeasible B U w d v := by
    refine ⟨⟨U.u_mem _ hw, U.u_mem _ hwd⟩, hwork, ?_⟩
    simp only [v]; rw [U.h_u _ hw, U.h_u _ hwd]; simp
  have hN : noInsurance B U w d = v.mean B.p1 - B.psi := (footnote_4_16 w d).1 hwork
  have hle := h1.2 v hv
  rw [h3] at hle
  refine ⟨by rw [hN]; exact hle, fun hs => ?_⟩
  rw [hN]
  refine lt_of_le_of_ne hle fun heq => ?_
  have := h2 v ⟨hv, fun v' hv' => by rw [heq, ← h3]; exact h1.2 v' hv'⟩
  rw [← this] at h4
  simp only [v] at h4
  linarith

/-- **The competitive market may break down** (p. 179): `U^M < Û < U*`. With `u(t) = log(1 + t)`,
`w = d = 7`, `(π₀, π₁) = (1/4, 1/2)` and `ψ = log 2`, effort is socially valuable, but the best
contract that induces effort without a loss leaves the agent `U^M = log (18/17)`, less than
`Û = (1/4) log 8 = (3/4) log 2`, the utility without insurance. -/
theorem claim_4_market_breakdown :
    ∃ (B : Binary) (w d UM : ℝ), w ∈ logUtility.transfers ∧ w - d ∈ logUtility.transfers ∧
      IsCompetitive B logUtility w d (B.binding UM) ∧
      (B.binding UM).mean B.p1 - B.psi = UM ∧
      UM < noInsurance B logUtility w d ∧
      noInsurance B logUtility w d < logUtility.u (w - d * (1 - B.p1)) - B.psi := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : Binary := ⟨1 / 4, 1 / 2, Real.log 2, by norm_num, by norm_num, by norm_num, hl⟩
  have e8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h18 : (0 : ℝ) < 18 / 17 := by norm_num
  have k1 : Real.exp (Real.log (18 / 17) + Real.log 2 +
      (1 - 1 / 2) * (Real.log 2 / (1 / 2 - 1 / 4))) = 18 / 17 * 8 := by
    rw [show Real.log (18 / 17) + Real.log 2 + (1 - 1 / 2) * (Real.log 2 / (1 / 2 - 1 / 4)) =
      Real.log (18 / 17) + Real.log 8 by rw [e8]; ring, Real.exp_add, Real.exp_log h18,
      Real.exp_log (by norm_num)]
  have k2 : Real.exp (Real.log (18 / 17) + Real.log 2 -
      1 / 2 * (Real.log 2 / (1 / 2 - 1 / 4))) = 18 / 17 / 2 := by
    rw [show Real.log (18 / 17) + Real.log 2 - 1 / 2 * (Real.log 2 / (1 / 2 - 1 / 4)) =
      Real.log (18 / 17) - Real.log 2 by ring, Real.exp_sub, Real.exp_log h18,
      Real.exp_log (by norm_num)]
  have hC : B.secondBestCost logUtility (Real.log (18 / 17)) = 7 - 7 * (1 - B.p1) := by
    rw [secondBestCost_log]
    change 1 / 2 * Real.exp (Real.log (18 / 17) + Real.log 2 +
      (1 - 1 / 2) * (Real.log 2 / (1 / 2 - 1 / 4))) + (1 - 1 / 2) * Real.exp
      (Real.log (18 / 17) + Real.log 2 - 1 / 2 * (Real.log 2 / (1 / 2 - 1 / 4))) - 1 =
      7 - 7 * (1 - 1 / 2)
    rw [k1, k2]; norm_num
  obtain ⟨h1, -, h3, -⟩ := equation_4_87 (B := B) (U := logUtility) (w := 7) (d := 7)
    logUtility_riskAverse ⟨Set.mem_univ _, Set.mem_univ _⟩ hC
  have u7 : logUtility.u 7 = 3 * Real.log 2 := by
    change Real.log (1 + 7) = _; rw [← e8]; norm_num
  have u0 : logUtility.u (7 - 7) = 0 := by
    change Real.log (1 + (7 - 7)) = 0; norm_num
  have hN : noInsurance B logUtility 7 7 = 3 / 4 * Real.log 2 := by
    rw [(footnote_4_16 (B := B) (U := logUtility) 7 7).2 (by
      rw [u7, u0]
      change _ ≤ Real.log 2 / (1 / 2 - 1 / 4)
      norm_num
      linarith), u7, u0]
    change 1 / 4 * (3 * Real.log 2) + (1 - 1 / 4) * 0 = _
    ring
  refine ⟨B, 7, 7, Real.log (18 / 17), ?_, ?_, h1, h3, ?_, ?_⟩
  · change (-1 : ℝ) < 7; norm_num
  · change (-1 : ℝ) < 7 - 7; norm_num
  · rw [hN]
    have h4 : 4 * Real.log (18 / 17) < 3 * Real.log 2 := by
      rw [← e8, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · rw [hN]
    change _ < Real.log (1 + (7 - 7 * (1 - 1 / 2))) - Real.log 2
    have h5 : 2 * Real.log 2 < Real.log (1 + (7 - 7 * (1 - 1 / 2))) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith

/-- **`U* > Û` is not the condition `w - d (1 - π₁) - h(ψ) > 0`** (p. 179). The latter says only
that `U* > 0`. With `u(t) = log(1 + t)`, `w = 7`, `d = 1`, `(π₀, π₁) = (1/4, 1/2)` and `ψ = log 2`
it holds, but the agent prefers no insurance and no effort even to the complete-information
contract. -/
theorem claim_4_social_value_printed_false :
    ∃ (B : Binary) (w d : ℝ), 0 < w - d * (1 - B.p1) - logUtility.h B.psi ∧
      logUtility.u (w - d * (1 - B.p1)) - B.psi < noInsurance B logUtility w d := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : Binary := ⟨1 / 4, 1 / 2, Real.log 2, by norm_num, by norm_num, by norm_num, hl⟩
  refine ⟨B, 7, 1, ?_, ?_⟩
  · change 0 < 7 - 1 * (1 - 1 / 2) - (Real.exp (Real.log 2) - 1)
    rw [Real.exp_log (by norm_num)]; norm_num
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    change Real.log (1 + (7 - 1 * (1 - 1 / 2))) - Real.log 2 <
      1 / 4 * Real.log (1 + 7) + (1 - 1 / 4) * Real.log (1 + (7 - 1)) - 0
    have h1 : Real.log (1 + (7 - 1 * (1 - 1 / 2))) < Real.log (1 + 7) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log (1 + 7) < Real.log (1 + (7 - 1)) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : Real.log (1 + (7 - 1)) < Real.log (1 + 7) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    generalize Real.log (1 + (7 - 1 * (1 - 1 / 2))) = x at *
    generalize Real.log (1 + 7) = y at *
    generalize Real.log (1 + (7 - 1)) = z at *
    linarith

/-- The first-best utility `U*` is positive exactly when `w - d (1 - π₁) - h(ψ) > 0`, for `u`
normalized (p. 179); so the printed condition is right when `Û = 0`. -/
theorem claim_4_social_value {w d : ℝ} (hW : w - d * (1 - B.p1) ∈ U.transfers)
    (hl : B.psi ∈ U.levels) :
    0 < U.u (w - d * (1 - B.p1)) - B.psi ↔ 0 < w - d * (1 - B.p1) - U.h B.psi := by
  have := U.h_lt_iff hl (U.u_mem _ hW)
  rw [U.h_u _ hW] at this
  rw [sub_pos, sub_pos, this]

end Incentives.MoralHazard
