/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.InsuranceOptimum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Insurance: single crossing and examples (Section 7.2.3)

Laffont and Martimort, pp. 270-274.

* single crossing of the indifference curves with endogenous effort: `claim_7_single_crossing` when
  `π(θ, 0) > π(θ̄, 1)`, and `claim_7_single_crossing_fails` without this condition (this is also the
  failure of the Spence-Mirrlees property announced on p. 265);
* `claim_7_indifference_slopes`: the slopes of the indifference curves;
* with `u = √`: the high-risk agent's participation constraint can bind
  (`participation_slack_printed_false`), the risk of the low-risk agent can be the same with and
  without moral hazard (`claim_7_more_risk_printed_false`), and the solution of the reduced problem
  can violate the low-risk agent's constraint (7.31) (`claim_7_joint_deviation`);
* with a logarithmic utility every hypothesis of the comparison theorem holds and all constraints
  that the book treats as slack are slack: `logInsurance_spec`.
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The low-risk agent's utility from levels `x` at his best effort. -/
def bestLow (x : Pair) : ℝ := max (M.vLow x false) (M.vLow x true)

/-- The high-risk agent's utility from levels `x` at his best effort. -/
def bestHigh (x : Pair) : ℝ := max (M.vHigh x false) (M.vHigh x true)

/-- **Single crossing** (Laffont-Martimort, p. 270). If `π(θ, 0) > π(θ̄, 1)` and a riskier contract
is at least as good for the high-risk agent, the low-risk agent strictly prefers it, each at his
best effort. Hence two different contracts are never on the same indifference curve of both agents:
the curves cross at most once. -/
theorem claim_7_single_crossing (hsc : M.r1 < M.p0) :
    (∀ x y : Pair, y.hi - y.lo < x.hi - x.lo → M.bestHigh y ≤ M.bestHigh x →
      M.bestLow y < M.bestLow x) ∧
    ∀ x y : Pair, M.bestHigh x = M.bestHigh y → M.bestLow x = M.bestLow y → x = y := by
  have key : ∀ x y : Pair, y.hi - y.lo < x.hi - x.lo → M.bestHigh y ≤ M.bestHigh x →
      M.bestLow y < M.bestLow x := by
    intro x y hg h
    have hr := M.r_lt
    have hp := M.p_lt
    have hD : 0 < (x.hi - x.lo) - (y.hi - y.lo) := by linarith
    have a1 : M.bestLow y - y.lo + M.p0 * ((x.hi - x.lo) - (y.hi - y.lo)) ≤
        M.bestLow x - x.lo := by
      have h1 : M.vLow x false ≤ M.bestLow x := le_max_left _ _
      have h2 : M.vLow x true ≤ M.bestLow x := le_max_right _ _
      simp only [vLow, pLow, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] at h1 h2
      have h3 : M.bestLow y ≤ M.bestLow x - x.lo + y.lo -
          M.p0 * ((x.hi - x.lo) - (y.hi - y.lo)) := by
        refine max_le ?_ ?_ <;>
          simp only [vLow, pLow, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
      linarith
    have a2 : M.bestHigh x - x.lo ≤
        M.bestHigh y - y.lo + M.r1 * ((x.hi - x.lo) - (y.hi - y.lo)) := by
      have h1 : M.vHigh y false ≤ M.bestHigh y := le_max_left _ _
      have h2 : M.vHigh y true ≤ M.bestHigh y := le_max_right _ _
      simp only [vHigh, pHigh, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] at h1 h2
      have h3 : M.bestHigh x ≤ M.bestHigh y - y.lo + x.lo +
          M.r1 * ((x.hi - x.lo) - (y.hi - y.lo)) := by
        refine max_le ?_ ?_ <;>
          simp only [vHigh, pHigh, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
      linarith
    nlinarith
  refine ⟨key, fun x y hH hL => ?_⟩
  rcases lt_trichotomy (y.hi - y.lo) (x.hi - x.lo) with h | h | h
  · exact absurd hL (key x y h hH.symm.le).ne'
  · have e : ∀ z : Pair, M.bestLow z = z.lo + max (M.p0 * (z.hi - z.lo))
        (M.p1 * (z.hi - z.lo) - M.ψ) := by
      intro z
      rw [← max_add_add_left, bestLow]
      simp only [vLow, pLow, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true]
      congr 1 <;> ring
    rw [e, e, h] at hL
    have hlo : x.lo = y.lo := by linarith
    have hhi : x.hi = y.hi := by linarith
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only at hlo hhi
    rw [hlo, hhi]
  · exact absurd hL (key y x h hH.le).ne

/-- **Slopes of the indifference curves** (Laffont-Martimort, pp. 269-270). In the plane of the
utility after an accident and the utility without an accident, a curve on which a positive
probability `p` of no accident gives the constant expected utility `c` is a line with slope
`-(1 - p)/p`. The curve of each agent is flatter with effort than without, and with effort the
low-risk agent's curve is flatter than the high-risk agent's. -/
theorem claim_7_indifference_slopes (hr : 0 < M.r0) :
    (∀ (p c : ℝ) (x : Pair), 0 < p →
      (x.mean p = c ↔ x.hi = c / p + -((1 - p) / p) * x.lo)) ∧
      (1 - M.p1) / M.p1 < (1 - M.p0) / M.p0 ∧ (1 - M.r1) / M.r1 < (1 - M.r0) / M.r0 ∧
      (1 - M.p1) / M.p1 < (1 - M.r1) / M.r1 := by
  have key : ∀ a b : ℝ, 0 < a → a < b → (1 - b) / b < (1 - a) / a := fun a b h0 h => by
    rw [div_lt_div_iff₀ (h0.trans h) h0]; linarith
  have h1 := M.gap
  have h2 := M.risk
  refine ⟨fun p c x hp => ?_, key _ _ (by linarith) M.p_lt, key _ _ hr M.r_lt,
    key _ _ (hr.trans M.r_lt) h2⟩
  have e : c / p + -((1 - p) / p) * x.lo = (c - (1 - p) * x.lo) / p := by ring
  rw [e, eq_div_iff hp.ne', Pair.mean]
  constructor <;> intro h <;> linarith

end InsuranceModel

/-- The utility `√t` on `[0, ∞)`, with inverse `v²`. -/
noncomputable def rootUtility : Utility where
  transfers := Set.Ici 0
  levels := Set.Ici 0
  u := Real.sqrt
  h := fun v => v ^ 2
  transfers_convex := convex_Ici _
  u_mem := fun _ _ => Real.sqrt_nonneg _
  h_mem := fun v _ => sq_nonneg v
  h_u := fun _ ht => Real.sq_sqrt ht
  u_h := fun _ hv => Real.sqrt_sq hv
  h_strictMono := fun _ hv _ _ hvw => pow_lt_pow_left₀ hvw hv two_ne_zero
  h_convex := (strictConvexOn_pow (n := 2) le_rfl).convexOn

theorem rootUtility_riskAverse : rootUtility.RiskAverse := strictConvexOn_pow (n := 2) le_rfl

/-- Insurance with `u = √`, wealth `4` and damage `3`: utilities `2` and `1` without insurance. -/
noncomputable def rootInsurance (p0 p1 r0 r1 ψ ν : ℝ) (hψ : 0 < ψ) (h0 : 0 < ν) (h1 : ν < 1)
    (hr0 : 0 ≤ r0) (hr : r0 < r1) (hp : p0 < p1) (hrp : r1 < p1) (hp1 : p1 < 1)
    (hg : p1 - p0 < r1 - r0) (hs : ψ / (p1 - p0) ≤ 1) : InsuranceModel where
  U := rootUtility
  w := 4
  d := 3
  ψ := ψ
  ν := ν
  p0 := p0
  p1 := p1
  r0 := r0
  r1 := r1
  riskAverse := rootUtility_riskAverse
  w_mem := by change (0 : ℝ) ≤ 4; norm_num
  wd_mem := by change (0 : ℝ) ≤ 4 - 3; norm_num
  ψ_pos := hψ
  ν_pos := h0
  ν_lt := h1
  r0_nonneg := hr0
  r_lt := hr
  p_lt := hp
  risk := hrp
  p1_lt := hp1
  gap := hg
  stake := by
    have e1 : rootUtility.u 4 = 2 := by
      change √4 = 2; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have e2 : rootUtility.u (4 - 3) = 1 := by change √(4 - 3) = 1; norm_num
    rw [e1, e2]; linarith

/-- The first family of examples: `π(θ, ·) = (2/5, 3/5)`, `π(θ̄, ·) = (1/10, 2/5)`, `ψ = 1/10`. -/
noncomputable def rootInsuranceA (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : InsuranceModel :=
  rootInsurance (2 / 5) (3 / 5) (1 / 10) (2 / 5) (1 / 10) ν (by norm_num) h0 h1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The second example: `π(θ, ·) = (1/5, 1/2)`, `π(θ̄, ·) = (0, 2/5)`, `ψ = 3/25`, `ν = 1/10`. Here
`π(θ, 0) < π(θ̄, 1)`. -/
noncomputable def rootInsuranceB : InsuranceModel :=
  rootInsurance (1 / 5) (1 / 2) 0 (2 / 5) (3 / 25) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem rootUtility_four : rootUtility.u 4 = 2 := by
  change √4 = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem rootUtility_one : rootUtility.u (4 - 3) = 1 := by
  change √(4 - 3) = 1
  norm_num

theorem rootUtility_deriv : ∀ v ∈ interior rootUtility.levels,
    HasDerivAt rootUtility.h (2 * v) v := fun v _ => by
  change HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v
  simpa using hasDerivAt_pow 2 v

theorem rootUtility_inner {v : ℝ} (h : 0 < v) : v ∈ interior rootUtility.levels := by
  change v ∈ interior (Set.Ici (0 : ℝ))
  rw [interior_Ici]; exact h

theorem rootInsuranceA_smooth (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) :
    (rootInsuranceA ν h0 h1).Smooth fun v => 2 * v :=
  ⟨rootUtility_deriv,
    rootUtility_inner (by change 0 < rootUtility.u 4; rw [rootUtility_four]; norm_num),
    rootUtility_inner (by change 0 < rootUtility.u (4 - 3); rw [rootUtility_one]; norm_num)⟩

theorem rootInsuranceB_smooth : rootInsuranceB.Smooth fun v => 2 * v :=
  ⟨rootUtility_deriv,
    rootUtility_inner (by change 0 < rootUtility.u 4; rw [rootUtility_four]; norm_num),
    rootUtility_inner (by change 0 < rootUtility.u (4 - 3); rw [rootUtility_one]; norm_num)⟩

theorem rootInsuranceA_values (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) :
    (rootInsuranceA ν h0 h1).kLow = 1 / 2 ∧ (rootInsuranceA ν h0 h1).stakeGap = 1 ∧
      (rootInsuranceA ν h0 h1).base = 8 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) / (3 / 5 - 2 / 5) = _; norm_num
  · change rootUtility.u 4 - rootUtility.u (4 - 3) = 1
    rw [rootUtility_four, rootUtility_one]; norm_num
  · change 3 / 5 * rootUtility.u 4 + (1 - 3 / 5) * rootUtility.u (4 - 3) = _
    rw [rootUtility_four, rootUtility_one]; norm_num

theorem rootInsuranceB_values : rootInsuranceB.kLow = 2 / 5 ∧ rootInsuranceB.stakeGap = 1 ∧
    rootInsuranceB.base = 3 / 2 ∧ rootInsuranceB.kHigh = 3 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (3 / 25 : ℝ) / (1 / 2 - 1 / 5) = _; norm_num
  · change rootUtility.u 4 - rootUtility.u (4 - 3) = 1
    rw [rootUtility_four, rootUtility_one]; norm_num
  · change 1 / 2 * rootUtility.u 4 + (1 - 1 / 2) * rootUtility.u (4 - 3) = _
    rw [rootUtility_four, rootUtility_one]; norm_num
  · change (3 / 25 : ℝ) / (2 / 5 - 0) = _; norm_num

/-- With `u = √` the slope of the cost is affine and does not depend on the risk that the high-risk
agent bears. -/
theorem root_slope (M : InsuranceModel) (g : ℝ) : M.riskSlope (fun v => 2 * v) g =
    2 * ((1 - M.ν) * (M.p1 * (1 - M.p1)) * g -
      M.ν * (M.p1 - M.r1) * (M.base - (M.p1 - M.r1) * g)) ∧
    M.riskSlopeAS (fun v => 2 * v) g = M.riskSlope (fun v => 2 * v) g := by
  simp only [InsuranceModel.riskSlope, InsuranceModel.riskSlopeAS, InsuranceModel.menuAt,
    InsuranceModel.menuAS]
  constructor <;> ring

/-- **The high-risk agent's participation constraint can bind** (Laffont-Martimort, p. 272: "note
first that the participation constraint is slack"). In this example every assumption of the section
holds, with (7.27) strict and `π(θ̄, 1) ≤ π(θ, 0)`, and at the unique optimum the low-risk agent
gets no insurance at all and the high-risk agent only his reservation utility. -/
theorem participation_slack_printed_false : ∃ M : InsuranceModel, M.r1 ≤ M.p0 ∧
    M.kLow < M.stakeGap ∧ M.LevelOptimal (M.menuAt M.stakeGap) ∧
      (M.menuAt M.stakeGap).L = M.autarky ∧
      M.vHigh (M.menuAt M.stakeGap).H true = M.reserveHigh := by
  let M := rootInsuranceA (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3⟩ := rootInsuranceA_values (1 / 2) (by norm_num) (by norm_num)
  have hlt : M.kLow < M.stakeGap := by rw [h1, h2]; norm_num
  have hsc : M.r1 ≤ M.p0 := by change (2 / 5 : ℝ) ≤ 2 / 5; norm_num
  have hmin : MinOn M.riskCost M.kLow M.stakeGap M.stakeGap := by
    refine ((rootInsuranceA_smooth _ _ _).min_iff ⟨hlt.le, le_rfl⟩).2
      ⟨fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
    rw [(root_slope M _).1, h2, h3]
    change 2 * ((1 - 1 / 2) * (3 / 5 * (1 - 3 / 5)) * 1 -
      1 / 2 * (3 / 5 - 2 / 5) * (8 / 5 - (3 / 5 - 2 / 5) * (1 : ℝ))) ≤ 0
    norm_num
  refine ⟨M, hsc, hlt, (M.insurance_optimal_iff hsc _).2 ⟨_, hmin, rfl⟩, ?_, ?_⟩
  · have e1 : (M.menuAt M.stakeGap).L.hi = M.autarky.hi := by
      simp only [InsuranceModel.menuAt, InsuranceModel.base, InsuranceModel.stakeGap, Pair.mean,
        InsuranceModel.autarky]; ring
    have e2 : (M.menuAt M.stakeGap).L.lo = M.autarky.lo := by
      simp only [InsuranceModel.menuAt, InsuranceModel.base, InsuranceModel.stakeGap, Pair.mean,
        InsuranceModel.autarky]; ring
    exact congrArg₂ Pair.mk e1 e2
  · have := M.reserveHigh_eq
    simp only [InsuranceModel.vHigh, InsuranceModel.pHigh, InsuranceModel.cost, ↓reduceIte,
      (M.menuAt_mean M.stakeGap).2.1]
    linarith

/-- **`Δu^SB > Δu^AS` fails when `h'` is convex but not strictly** (Laffont-Martimort, p. 274). With
`u = √`, `h'` is linear, all constraints treated as slack in the book are slack, and the low-risk
agent bears exactly the same risk with and without moral hazard. -/
theorem claim_7_more_risk_printed_false : ∃ M : InsuranceModel, ∃ dh : ℝ → ℝ, ∃ g : ℝ,
    M.Smooth dh ∧ ConvexOn ℝ (interior M.U.levels) dh ∧ M.r1 ≤ M.p0 ∧ M.kLow < g ∧
      g < M.stakeGap ∧ MinOn M.riskCost M.kLow M.stakeGap g ∧
      MinOn M.riskCostAS 0 M.stakeGap g := by
  let M := rootInsuranceA (2 / 5) (by norm_num) (by norm_num)
  have hs := rootInsuranceA_smooth (2 / 5) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3⟩ := rootInsuranceA_values (2 / 5) (by norm_num) (by norm_num)
  have g1 : M.kLow < 4 / 5 := by rw [h1]; norm_num
  have g2 : (4 / 5 : ℝ) < M.stakeGap := by rw [h2]; norm_num
  have hz : M.riskSlope (fun v => 2 * v) (4 / 5) = 0 := by
    rw [(root_slope M _).1, h3]
    change 2 * ((1 - 2 / 5) * (3 / 5 * (1 - 3 / 5)) * (4 / 5) -
      2 / 5 * (3 / 5 - 2 / 5) * (8 / 5 - (3 / 5 - 2 / 5) * (4 / 5 : ℝ))) = 0
    norm_num
  refine ⟨M, _, 4 / 5, hs, ?_, ?_, g1, g2, ?_, ?_⟩
  · exact ⟨M.U.levels_convex.interior, fun x _ y _ a b _ _ _ => by
      simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩
  · change (2 / 5 : ℝ) ≤ 2 / 5; norm_num
  · exact (hs.min_iff ⟨g1.le, g2.le⟩).2 ⟨fun _ => hz.ge, fun _ => hz.le⟩
  · refine (hs.as_min_iff ⟨by norm_num, g2.le⟩).2 ?_
    rw [(root_slope M _).2]
    exact ⟨fun _ => hz.ge, fun _ => hz.le⟩

/-- **The omitted constraint can fail** (Laffont-Martimort, p. 268: "neglecting the other
constraints which will be checked only ex post"). In this example all numbered assumptions
(7.25)-(7.32) hold but `π(θ, 0) < π(θ̄, 1)`. The unique solution of the reduced problem is not
feasible: the low-risk agent would rather take the contract of the high-risk agent and exert no
effort, although he would not take it with effort. -/
theorem claim_7_joint_deviation : ∃ M : InsuranceModel, M.p0 < M.r1 ∧ M.kLow < M.stakeGap ∧
    ∃ x, (M.ReducedFeasible x ∧ ∀ y, M.ReducedFeasible y → M.levelCost x ≤ M.levelCost y) ∧
      ¬ M.LevelFeasible x ∧ M.vLow x.L true < M.vLow x.H false ∧
      M.vLow x.H true ≤ M.vLow x.L true := by
  let M := rootInsuranceB
  obtain ⟨h1, h2, h3, h4⟩ : M.kLow = 2 / 5 ∧ M.stakeGap = 1 ∧ M.base = 3 / 2 ∧
    M.kHigh = 3 / 10 := rootInsuranceB_values
  have hlt : M.kLow < M.stakeGap := by rw [h1, h2]; norm_num
  have hmin : MinOn M.riskCost M.kLow M.stakeGap M.kLow := by
    refine (rootInsuranceB_smooth.min_iff ⟨le_rfl, hlt.le⟩).2
      ⟨fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
    rw [(root_slope M _).1, h1, h3]
    change (0 : ℝ) ≤ 2 * ((1 - 1 / 10) * (1 / 2 * (1 - 1 / 2)) * (2 / 5) -
      1 / 10 * (1 / 2 - 2 / 5) * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5)))
    norm_num
  have e1 : M.vLow (M.menuAt M.kLow).L true = 3 / 2 - 3 / 25 := by
    simp only [InsuranceModel.vLow, InsuranceModel.pLow, InsuranceModel.cost, ↓reduceIte,
      (M.menuAt_mean M.kLow).1, h3]
    rfl
  have e2 : M.vLow (M.menuAt M.kLow).H false = 7 / 5 := by
    simp only [InsuranceModel.vLow, InsuranceModel.pLow, InsuranceModel.cost, ↓reduceIte,
      Bool.false_eq_true, InsuranceModel.menuAt, Pair.mean, h1, h3, h4]
    change 1 / 5 * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) + (1 - 2 / 5) * (3 / 10)) +
      (1 - 1 / 5) * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) - 2 / 5 * (3 / 10)) - 0 = (7 / 5 : ℝ)
    norm_num
  have e3 : M.vLow (M.menuAt M.kLow).H true = 3 / 2 - 1 / 100 - 3 / 25 := by
    simp only [InsuranceModel.vLow, InsuranceModel.pLow, InsuranceModel.cost, ↓reduceIte,
      InsuranceModel.menuAt, Pair.mean, h1, h3, h4]
    change 1 / 2 * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) + (1 - 2 / 5) * (3 / 10)) +
      (1 - 1 / 2) * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) - 2 / 5 * (3 / 10)) - 3 / 25 = (_ : ℝ)
    norm_num
  refine ⟨M, by change (1 / 5 : ℝ) < 2 / 5; norm_num, hlt, M.menuAt M.kLow,
    (M.reduced_optimal_iff _).2 ⟨_, hmin, rfl⟩, fun h => ?_, ?_, ?_⟩
  · have := h.2.2.2.2 false
    rw [e1, e2] at this; norm_num at this
  · rw [e1, e2]; norm_num
  · rw [e1, e3]; norm_num

/-- **Single crossing fails without `π(θ, 0) > π(θ̄, 1)`** (Laffont-Martimort, p. 265: the indirect
utility can fail to satisfy the Spence-Mirrlees property). In the same example two different
contracts lie on the same indifference curve of both agents. -/
theorem claim_7_single_crossing_fails : ∃ M : InsuranceModel, ∃ x y : Pair,
    x.InSet M.U.levels ∧ y.InSet M.U.levels ∧ x ≠ y ∧ M.bestHigh x = M.bestHigh y ∧
      M.bestLow x = M.bestLow y := by
  have hH : ∀ a b : ℝ, rootInsuranceB.bestHigh ⟨a, b⟩ =
      max (0 * a + (1 - 0) * b - 0) (2 / 5 * a + (1 - 2 / 5) * b - 3 / 25) := fun _ _ => rfl
  have hL : ∀ a b : ℝ, rootInsuranceB.bestLow ⟨a, b⟩ =
      max (1 / 5 * a + (1 - 1 / 5) * b - 0) (1 / 2 * a + (1 - 1 / 2) * b - 3 / 25) :=
    fun _ _ => rfl
  refine ⟨rootInsuranceB, ⟨13 / 10, 1⟩, ⟨37 / 25, 22 / 25⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by change (0 : ℝ) ≤ _; norm_num, by change (0 : ℝ) ≤ _; norm_num⟩
  · exact ⟨by change (0 : ℝ) ≤ _; norm_num, by change (0 : ℝ) ≤ _; norm_num⟩
  · intro h
    have := congrArg Pair.lo h
    norm_num at this
  · rw [hH, hH, max_eq_left (by norm_num), max_eq_right (by norm_num)]; norm_num
  · rw [hL, hL, max_eq_left (by norm_num), max_eq_right (by norm_num)]; norm_num

/-! ### A logarithmic example -/

/-- Insurance with `u(t) = log(1 + t)`, `w = d = e - 1`, the probabilities of `rootInsuranceA`, and
`ν = 9/20`. -/
noncomputable def logInsurance : InsuranceModel where
  U := logUtility
  w := Real.exp 1 - 1
  d := Real.exp 1 - 1
  ψ := 1 / 10
  ν := 9 / 20
  p0 := 2 / 5
  p1 := 3 / 5
  r0 := 1 / 10
  r1 := 2 / 5
  riskAverse := logUtility_riskAverse
  w_mem := by
    change -1 < Real.exp 1 - 1
    linarith [Real.exp_pos 1]
  wd_mem := by
    change -1 < Real.exp 1 - 1 - (Real.exp 1 - 1)
    linarith
  ψ_pos := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  r0_nonneg := by norm_num
  r_lt := by norm_num
  p_lt := by norm_num
  risk := by norm_num
  p1_lt := by norm_num
  gap := by norm_num
  stake := by
    change _ ≤ Real.log (1 + (Real.exp 1 - 1)) - Real.log (1 + (Real.exp 1 - 1 - (Real.exp 1 - 1)))
    rw [add_sub_cancel, Real.log_exp, sub_self, add_zero, Real.log_one]
    norm_num

theorem logInsurance_values : logInsurance.kLow = 1 / 2 ∧ logInsurance.stakeGap = 1 ∧
    logInsurance.base = 3 / 5 ∧ logInsurance.kHigh = 1 / 3 := by
  have e1 : logUtility.u (Real.exp 1 - 1) = 1 := by
    change Real.log (1 + (Real.exp 1 - 1)) = 1
    rw [add_sub_cancel, Real.log_exp]
  have e2 : logUtility.u (Real.exp 1 - 1 - (Real.exp 1 - 1)) = 0 := by
    change Real.log (1 + (Real.exp 1 - 1 - (Real.exp 1 - 1))) = 0
    rw [sub_self, add_zero, Real.log_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) / (3 / 5 - 2 / 5) = _; norm_num
  · change logUtility.u (Real.exp 1 - 1) - logUtility.u (Real.exp 1 - 1 - (Real.exp 1 - 1)) = 1
    rw [e1, e2]; norm_num
  · change 3 / 5 * logUtility.u (Real.exp 1 - 1) +
      (1 - 3 / 5) * logUtility.u (Real.exp 1 - 1 - (Real.exp 1 - 1)) = _
    rw [e1, e2]; norm_num
  · change (1 / 10 : ℝ) / (2 / 5 - 1 / 10) = _; norm_num

theorem logInsurance_smooth : logInsurance.Smooth Real.exp := by
  have h : interior logInsurance.U.levels = Set.univ := interior_univ
  exact ⟨fun v _ => (Real.hasDerivAt_exp v).sub_const 1, by rw [h]; trivial, by rw [h]; trivial⟩

/-- **The comparison theorem is not vacuous.** In the logarithmic example `h' = exp` is strictly
convex, `π(θ̄, 1) ≤ π(θ, 0)`, the constraints (7.43) and (7.25) are slack at the unique optimum, and
the low-risk agent bears strictly more risk than under pure adverse selection. -/
theorem logInsurance_spec : logInsurance.r1 ≤ logInsurance.p0 ∧
    StrictConvexOn ℝ (interior logInsurance.U.levels) Real.exp ∧
    ∃ gAS gSB, MinOn logInsurance.riskCostAS 0 logInsurance.stakeGap gAS ∧
      MinOn logInsurance.riskCost logInsurance.kLow logInsurance.stakeGap gSB ∧
      0 < gAS ∧ gAS < gSB ∧ logInsurance.kLow < gSB ∧ gSB < logInsurance.stakeGap := by
  obtain ⟨v1, v2, v3, v4⟩ := logInsurance_values
  have hs := logInsurance_smooth
  have hc : StrictConvexOn ℝ (interior logInsurance.U.levels) Real.exp := by
    have h : interior logInsurance.U.levels = Set.univ := interior_univ
    rw [h]; exact strictConvexOn_exp
  have hlt : logInsurance.kLow < logInsurance.stakeGap := by rw [v1, v2]; norm_num
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have pw : ∀ (x c : ℝ) (n : ℕ), n ≠ 0 → 0 < c → Real.exp (n * x) < c ^ n → Real.exp x < c := by
    intro x c n hn hc0 h
    rw [Real.exp_nat_mul] at h
    exact lt_of_pow_lt_pow_left₀ n hc0.le h
  have x5 : Real.exp (1 / 2) < 83 / 50 := pw _ _ 2 two_ne_zero (by norm_num) (by
    rw [show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]; norm_num; linarith)
  have three : Real.exp 3 < 201 / 10 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ e2 (Real.exp_pos 1).le (by norm_num)
      _ < 201 / 10 := by norm_num
  have x3 : Real.exp (3 / 10) < 34 / 25 := pw _ _ 10 (by norm_num) (by norm_num) (by
    rw [show ((10 : ℕ) : ℝ) * (3 / 10) = 3 by norm_num]
    exact three.trans (by norm_num))
  have x6 : Real.exp (3 / 5) < 183 / 100 := pw _ _ 5 (by norm_num) (by norm_num) (by
    rw [show ((5 : ℕ) : ℝ) * (3 / 5) = 3 by norm_num]
    exact three.trans (by norm_num))
  have x8 : Real.exp (4 / 5) - Real.exp (3 / 10) < 9 / 10 := by
    have : Real.exp (4 / 5) = Real.exp (3 / 10) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos (3 / 10), Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have y5 : 13 / 8 ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    norm_num at this ⊢; linarith
  obtain ⟨gAS, hA, -⟩ := logInsurance.as_existsUnique
  obtain ⟨gSB, hS, -⟩ := logInsurance.risk_existsUnique
  have hk : logInsurance.kLow < gSB := by
    rw [InsuranceModel.equation_7_43_slack_iff hs hS hlt]
    have hj := (InsuranceModel.equation_7_46 hs (g := logInsurance.kLow)
      ⟨le_rfl, hlt.le⟩).1 hc.convexOn
    have e0 : logInsurance.base - (logInsurance.p1 - logInsurance.r1) * logInsurance.kLow =
        1 / 2 := by
      rw [v3, v1]; change 3 / 5 - (3 / 5 - 2 / 5) * (1 / 2) = (1 / 2 : ℝ); norm_num
    rw [e0] at hj
    have l1 : (logInsurance.menuAt logInsurance.kLow).L.hi = 4 / 5 := by
      simp only [InsuranceModel.menuAt, v3, v1]
      change 3 / 5 + (1 - 3 / 5) * (1 / 2) = (4 / 5 : ℝ); norm_num
    have l2 : (logInsurance.menuAt logInsurance.kLow).L.lo = 3 / 10 := by
      simp only [InsuranceModel.menuAt, v3, v1]
      change 3 / 5 - 3 / 5 * (1 / 2) = (3 / 10 : ℝ); norm_num
    rw [InsuranceModel.riskSlope, l1, l2]
    have n1 : (1 - logInsurance.ν) * (logInsurance.p1 * (1 - logInsurance.p1)) = 33 / 250 := by
      change (1 - 9 / 20) * (3 / 5 * (1 - 3 / 5)) = (_ : ℝ); norm_num
    have n2 : logInsurance.ν * (logInsurance.p1 - logInsurance.r1) = 9 / 100 := by
      change 9 / 20 * (3 / 5 - 2 / 5) = (_ : ℝ); norm_num
    rw [n1, n2]
    linarith
  have hG : gSB < logInsurance.stakeGap := by
    rw [(InsuranceModel.participation_slack_iff hs hS hlt).2]
    have l1 : (logInsurance.menuAt logInsurance.stakeGap).L.hi = 1 := by
      simp only [InsuranceModel.menuAt, v3, v2]
      change 3 / 5 + (1 - 3 / 5) * 1 = (1 : ℝ); norm_num
    have l2 : (logInsurance.menuAt logInsurance.stakeGap).L.lo = 0 := by
      simp only [InsuranceModel.menuAt, v3, v2]
      change 3 / 5 - 3 / 5 * 1 = (0 : ℝ); norm_num
    have l3 : (logInsurance.menuAt logInsurance.stakeGap).H.hi = 3 / 5 := by
      simp only [InsuranceModel.menuAt, v3, v2, v4]
      change 3 / 5 - (3 / 5 - 2 / 5) * 1 + (1 - 2 / 5) * (1 / 3) = (3 / 5 : ℝ); norm_num
    have l4 : (logInsurance.menuAt logInsurance.stakeGap).H.lo ≤ 3 / 5 := by
      simp only [InsuranceModel.menuAt, v3, v2, v4]
      change 3 / 5 - (3 / 5 - 2 / 5) * 1 - 2 / 5 * (1 / 3) ≤ (3 / 5 : ℝ); norm_num
    have l5 := (Real.exp_le_exp.2 l4).trans_lt x6
    rw [InsuranceModel.riskSlope, l1, l2, l3, Real.exp_zero]
    change 0 < (1 - 9 / 20) * (3 / 5 * (1 - 3 / 5)) * (Real.exp 1 - 1) -
      9 / 20 * (3 / 5 - 2 / 5) * (2 / 5 * Real.exp (3 / 5) + (1 - 2 / 5) * _)
    nlinarith
  have hw := InsuranceModel.claim_7_more_risk hs hA hS
  have hAG : gAS < logInsurance.stakeGap := (hw.1 hc.convexOn).trans_lt hG
  exact ⟨by change (2 / 5 : ℝ) ≤ 2 / 5; norm_num, hc, gAS, gSB, hA, hS,
    (InsuranceModel.equation_7_47 hs hA).1, hw.2.1 hc hAG, hk, hG⟩

end Incentives.MixedModels
