import IncentivesRentExtraction.ExAnte
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import IncentivesNonVerifiability.ExPostBargaining
import Mathlib.Algebra.BigOperators.Fin
import IncentivesMixedModels.LimitedLiability
import IncentivesMixedModels.EffortThenScreening
import IncentivesRentExtraction.ContinuumTariff
import IncentivesMoralHazardConstraints.MonetaryCost
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.Distributions.Gaussian.Real
import IncentivesRentExtraction.OutputChoice
import IncentivesRentExtraction.BasicModel
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Rat
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The informed principal (Section 9.2)

Laffont and Martimort, pp. 324-330. The principal learns the state `θ` after he has offered the
contract. His surplus `S(q, θ)` and the agent's cost `θ q` both depend on the state (common values),
and the agent is strictly risk averse with the utility `u`, `u(0) = 0`.

* `InformedModel`: the two surplus functions with `S_qθ < 0`; `RentPair`: the menu in the
  principal's rents and the outputs; `InformedModel.Feasible`: (9.1), (9.2) and (9.5).
* `InformedModel.informed_revelation`: the restriction to direct mechanisms.
* `InformedModel.FirstBestFails`: condition (9.7).
* `InformedModel.Relaxed`, `InformedModel.relaxed_opt`, `InformedModel.relaxed_foc`: the program
  without the constraint (9.1), and the first-order conditions of its solutions.
* `InformedModel.equation_9_20`: the output defined by (9.20).

Proposition 9.1 is in `InformedPrincipalOptimum`.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- **The informed principal's problem** (Laffont-Martimort, p. 325): the surplus functions
`S(·, θL)` and `S(·, θH)`, strictly concave, with `S_q(q, θL) > S_q(q, θH)` (the Spence-Mirrlees
condition), the agent's costs and the probability `ν` of the low cost. -/
structure InformedModel where
  /-- The surplus at the low cost. -/
  SL : ℝ → ℝ
  /-- Its derivative. -/
  SL' : ℝ → ℝ
  /-- The surplus at the high cost. -/
  SH : ℝ → ℝ
  /-- Its derivative. -/
  SH' : ℝ → ℝ
  /-- The low cost. -/
  θL : ℝ
  /-- The high cost. -/
  θH : ℝ
  /-- The probability of the low cost. -/
  ν : ℝ
  concaveL : ConcaveFn SL SL'
  concaveH : ConcaveFn SH SH'
  spence : ∀ q, 0 < q → SH' q < SL' q
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ SL' b < θL

/-- A menu written in the principal's rents `V = S(q, θ) - t` and the outputs, one pair for each
state (Laffont-Martimort, p. 325). -/
structure RentPair where
  /-- The principal's rent at the low cost. -/
  VL : ℝ
  /-- The output at the low cost. -/
  qL : ℝ
  /-- The principal's rent at the high cost. -/
  VH : ℝ
  /-- The output at the high cost. -/
  qH : ℝ

/-- A function with a positive derivative at `0` and value `0` there is positive just after `0`. -/
theorem informed_eventually_pos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0)
    (hd : 0 < d) : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < f s := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ))
    Set.self_notMem_Ioi).1 hf.hasDerivWithinAt
  filter_upwards [h1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, h0, sub_zero, sub_zero] at hs
  exact (div_pos_iff_of_pos_right hs0).1 hs

namespace InformedModel

variable (M : InformedModel)

/-- `Φ(q) = S(q, θL) - S(q, θH)`. -/
def Φ (q : ℝ) : ℝ := M.SL q - M.SH q

/-- The total surplus at the low cost. -/
def WL (q : ℝ) : ℝ := M.SL q - M.θL * q

/-- The total surplus at the high cost. -/
def WH (q : ℝ) : ℝ := M.SH q - M.θH * q

/-- `S(q, θH) - θL q`: what the principal gets in state `θH` from the output `q` at the price `θL`
that leaves the agent no rent in state `θL`. -/
def mimic (q : ℝ) : ℝ := M.SH q - M.θL * q

/-- The first-best output at the low cost. -/
noncomputable def qL : ℝ := output M.SL M.θL

/-- The first-best output at the high cost. -/
noncomputable def qH : ℝ := output M.SH M.θH

/-- The agent's money payoff `t - θL q` at the low cost. -/
def moneyL (K : RentPair) : ℝ := M.WL K.qL - K.VL

/-- The agent's money payoff `t - θH q` at the high cost. -/
def moneyH (K : RentPair) : ℝ := M.WH K.qH - K.VH

/-- The principal's incentive constraints **(9.1)-(9.2)** (Laffont-Martimort, p. 325). -/
def PrincipalIC (K : RentPair) : Prop :=
  K.VL ≥ K.VH + M.Φ K.qH ∧ K.VH ≥ K.VL - M.Φ K.qL

/-- The agent's ex ante participation constraint **(9.5)** (Laffont-Martimort, p. 325). -/
def AgentPC (u : ℝ → ℝ) (K : RentPair) : Prop :=
  0 ≤ M.ν * u (M.moneyL K) + (1 - M.ν) * u (M.moneyH K)

/-- The feasible contracts of program (P) (Laffont-Martimort, p. 325). -/
def Feasible (u : ℝ → ℝ) (K : RentPair) : Prop :=
  (0 ≤ K.qL ∧ 0 ≤ K.qH) ∧ M.PrincipalIC K ∧ M.AgentPC u K

/-- The principal's ex ante payoff `ν V̲ + (1 - ν) V̄`. -/
def value (K : RentPair) : ℝ := M.ν * K.VL + (1 - M.ν) * K.VH

/-- An optimal contract of program (P): best among all feasible contracts. -/
def Optimal (u : ℝ → ℝ) (K : RentPair) : Prop := IsBest (M.Feasible u) M.value K

/-- **(9.7)** (Laffont-Martimort, p. 326): the first-best allocation violates (9.2). -/
def FirstBestFails : Prop := M.WH M.qH < M.mimic M.qL

/-- The first-best contract (9.6): efficient outputs and full insurance of the agent at zero. -/
noncomputable def firstBest : RentPair := ⟨M.WL M.qL, M.qL, M.WH M.qH, M.qH⟩

theorem one_sub_ν_pos : 0 < 1 - M.ν := by linarith [M.ν_lt]

theorem attainH : ∃ b, 0 < b ∧ M.SH' b < M.θL := by
  obtain ⟨b, hb, h⟩ := M.attain
  exact ⟨b, hb, (M.spence b hb).trans h⟩

theorem WL_concave : ConcaveFn M.WL fun q => M.SL' q - M.θL := M.concaveL.sub_linear _

theorem WH_concave : ConcaveFn M.WH fun q => M.SH' q - M.θH := M.concaveH.sub_linear _

theorem mimic_concave : ConcaveFn M.mimic fun q => M.SH' q - M.θL := M.concaveH.sub_linear _

theorem qL_spec : OutputMax M.WL M.qL := by
  obtain ⟨b, hb, h⟩ := M.attain
  have hex : ∃ q, OutputMax (fun x => M.SL x - M.θL * x) q :=
    M.WL_concave.exists_max ⟨b, hb, by linarith⟩
  unfold qL output
  split_ifs
  exact hex.choose_spec

theorem qH_spec : OutputMax M.WH M.qH := by
  obtain ⟨b, hb, h⟩ := M.attainH
  have hex : ∃ q, OutputMax (fun x => M.SH x - M.θH * x) q :=
    M.WH_concave.exists_max ⟨b, hb, by linarith [M.θ_lt]⟩
  unfold qH output
  split_ifs
  exact hex.choose_spec

/-- **`Φ` is increasing** (Laffont-Martimort, p. 325), by the Spence-Mirrlees condition. -/
theorem Φ_strictMonoOn : StrictMonoOn M.Φ (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (M.concaveL.cont.sub M.concaveH.cont) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  have h := (M.concaveL.deriv x hx).sub (M.concaveH.deriv x hx)
  have h2 : deriv M.Φ x = M.SL' x - M.SH' x := h.deriv
  rw [h2]
  linarith [M.spence x hx]

theorem mimic_eq (q : ℝ) : M.mimic q = M.WL q - M.Φ q := by
  simp only [mimic, WL, Φ]; ring

theorem mimic_eq' (q : ℝ) : M.mimic q = M.WH q + (M.θH - M.θL) * q := by
  simp only [mimic, WH]; ring

/-- **(9.3)** (Laffont-Martimort, p. 325): (9.1) and (9.2) imply `q̲ ≥ q̄`. -/
theorem equation_9_3 {K : RentPair} (h0 : 0 ≤ K.qL ∧ 0 ≤ K.qH) (h : M.PrincipalIC K) :
    K.qL ≥ K.qH := by
  have h1 : M.Φ K.qH ≤ M.Φ K.qL := by linarith [h.1, h.2]
  exact (M.Φ_strictMonoOn.le_iff_le h0.2 h0.1).1 h1

/-- **(9.1), (9.2), (9.4), (9.5)** (Laffont-Martimort, p. 325). For a menu of transfers and outputs,
the constraints that the principal reports the state truthfully are (9.1) and (9.2) for his rents,
and the agent's participation constraint (9.4) is (9.5). -/
theorem equation_9_1_5 (u : ℝ → ℝ) (tL qL tH qH : ℝ) :
    (M.PrincipalIC ⟨M.SL qL - tL, qL, M.SH qH - tH, qH⟩ ↔
      M.SL qL - tL ≥ M.SL qH - tH ∧ M.SH qH - tH ≥ M.SH qL - tL) ∧
    (M.AgentPC u ⟨M.SL qL - tL, qL, M.SH qH - tH, qH⟩ ↔
      0 ≤ M.ν * u (tL - M.θL * qL) + (1 - M.ν) * u (tH - M.θH * qH)) := by
  constructor
  · simp only [PrincipalIC, Φ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [AgentPC, moneyL, moneyH, WL, WH]
    rw [show M.SL qL - M.θL * qL - (M.SL qL - tL) = tL - M.θL * qL by ring,
      show M.SH qH - M.θH * qH - (M.SH qH - tH) = tH - M.θH * qH by ring]

/-- **The revelation principle for the informed principal** (Laffont-Martimort, p. 325). In any
mechanism with messages `m`, transfers `t(m)` and outputs `q(m)`, let the principal send the
messages `a`, `b` that are best for him in the two states. The menu of the allocations that result
satisfies his incentive constraints. -/
theorem informed_revelation {Msg : Type*} (t q : Msg → ℝ) (a b : Msg)
    (ha : ∀ m, M.SL (q m) - t m ≤ M.SL (q a) - t a)
    (hb : ∀ m, M.SH (q m) - t m ≤ M.SH (q b) - t b) :
    M.PrincipalIC ⟨M.SL (q a) - t a, q a, M.SH (q b) - t b, q b⟩ :=
  (M.equation_9_1_5 id _ _ _ _).1.2 ⟨ha b, hb a⟩

/-- **The first-best outputs are monotone** (Laffont-Martimort, p. 326): `q̲* ≥ q̄*`, strictly if
`q̲* > 0`. -/
theorem claim_9_firstBest_order : M.qH ≤ M.qL ∧ (0 < M.qL → M.qH < M.qL) := by
  have key : ∀ x, 0 < x → M.qL ≤ x → x ≤ M.qH → False := by
    intro x hx h1 h2
    have hqH : 0 < M.qH := hx.trans_le h2
    have h3 : M.SH' M.qH - M.θH = 0 := M.WH_concave.foc_of_max hqH M.qH_spec
    have h4 := M.spence _ hqH
    exact absurd (M.WL_concave.lt_max_of_deriv_pos M.qL_spec hqH
      (by linarith [M.θ_lt])) (by linarith)
  constructor
  · by_contra h
    push Not at h
    exact key M.qH (M.qL_spec.1.trans_lt h) h.le le_rfl
  · intro h
    by_contra h2
    push Not at h2
    exact key M.qL h le_rfl h2

/-- Under (9.7) the first-best output at the low cost is positive. -/
theorem FirstBestFails.qL_pos (h : M.FirstBestFails) : 0 < M.qL := by
  rcases M.qL_spec.1.eq_or_lt with h0 | h0
  · exfalso
    have h1 := M.qH_spec.2 0 le_rfl
    have h2 : M.WH M.qH < M.mimic M.qL := h
    rw [← h0, M.mimic_eq'] at h2
    linarith
  · exact h0

theorem foc_qL (h : 0 < M.qL) : M.SL' M.qL = M.θL := by
  have h1 : M.SL' M.qL - M.θL = 0 := M.WL_concave.foc_of_max h M.qL_spec
  linarith

/-- `S(·, θH) - θL q` decreases beyond `q̲*` (Laffont-Martimort, footnote 4, p. 331). -/
theorem footnote_9_4 (h : 0 < M.qL) {q x : ℝ} (hq : M.qL ≤ q) (hx : q < x) :
    M.SH' q - M.θL < 0 ∧ M.mimic x < M.mimic q := by
  have h0 : 0 < q := h.trans_le hq
  have h1 : M.SL' q ≤ M.SL' M.qL := by
    rcases hq.eq_or_lt with e | e
    · rw [e]
    · exact (M.concaveL.anti h h0 e).le
  have h2 : M.SH' q - M.θL < 0 := by linarith [M.spence q h0, M.foc_qL h]
  refine ⟨h2, ?_⟩
  have h3 := M.mimic_concave.le_tangent h0 (h0.trans hx).le (x := x)
  nlinarith

/-! ### The relaxed program in the agent's money payoffs -/

/-- The program without (9.1), written in the outputs `q`, `y` and the agent's money payoffs `a`,
`b` in the two states. -/
def Relaxed (u : ℝ → ℝ) (q y a b : ℝ) : Prop :=
  0 ≤ q ∧ 0 ≤ y ∧ M.mimic q - M.WH y ≤ a - b ∧ 0 ≤ M.ν * u a + (1 - M.ν) * u b

/-- The principal's payoff in these variables. -/
def relaxedValue (q y a b : ℝ) : ℝ := M.ν * (M.WL q - a) + (1 - M.ν) * (M.WH y - b)

theorem feasible_iff (u : ℝ → ℝ) (K : RentPair) : M.Feasible u K ↔
    M.Relaxed u K.qL K.qH (M.moneyL K) (M.moneyH K) ∧
      M.moneyL K - M.moneyH K ≤ M.WL K.qL - M.WH K.qH - M.Φ K.qH := by
  simp only [Feasible, Relaxed, PrincipalIC, AgentPC, moneyL, moneyH, mimic_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2, by linarith, h5⟩, by linarith⟩
  · rintro ⟨⟨h1, h2, h3, h5⟩, h4⟩
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩, h5⟩

theorem value_eq (K : RentPair) :
    M.value K = M.relaxedValue K.qL K.qH (M.moneyL K) (M.moneyH K) := by
  simp only [value, relaxedValue, moneyL, moneyH]; ring

variable {u u' : ℝ → ℝ}

/-- A risk-averse agent who participates is paid at least zero on average, and exactly zero only if
he is fully insured. -/
theorem pc_cost (hu : UtilityFn u u') {a b : ℝ} (h : 0 ≤ M.ν * u a + (1 - M.ν) * u b) :
    0 ≤ M.ν * a + (1 - M.ν) * b ∧ (M.ν * a + (1 - M.ν) * b ≤ 0 → a = 0 ∧ b = 0) := by
  have h1 := hu.jensen M.ν_pos M.ν_lt a b
  have h2 : 0 ≤ M.ν * a + (1 - M.ν) * b := by
    rw [← hu.strictMono.le_iff_le, hu.zero]; exact h.trans h1.1
  refine ⟨h2, fun h3 => ?_⟩
  have h4 : M.ν * a + (1 - M.ν) * b = 0 := le_antisymm h3 h2
  by_cases hab : a = b
  · subst hab
    constructor <;> linarith
  · have h5 := h1.2 hab
    rw [h4, hu.zero] at h5
    linarith

/-- The first best bounds the value; it is attained only by the first-best contract. -/
theorem relaxed_le_firstBest (hu : UtilityFn u u') {q y a b : ℝ} (h : M.Relaxed u q y a b) :
    M.relaxedValue q y a b ≤ M.ν * M.WL M.qL + (1 - M.ν) * M.WH M.qH ∧
      (M.ν * M.WL M.qL + (1 - M.ν) * M.WH M.qH ≤ M.relaxedValue q y a b →
        q = M.qL ∧ y = M.qH ∧ a = 0 ∧ b = 0) := by
  obtain ⟨hq, hy, -, hp⟩ := h
  have h1 := M.pc_cost hu hp
  have h2 := M.qL_spec.2 q hq
  have h3 := M.qH_spec.2 y hy
  have h4 := M.ν_pos
  have h5 := M.one_sub_ν_pos
  have h6 := mul_le_mul_of_nonneg_left h2 h4.le
  have h7 := mul_le_mul_of_nonneg_left h3 h5.le
  unfold relaxedValue
  refine ⟨by nlinarith, fun h8 => ?_⟩
  have h9 := h1.2 (by nlinarith)
  refine ⟨?_, ?_, h9⟩
  · by_contra hne
    have := mul_lt_mul_of_pos_left (M.WL_concave.max_strict M.qL_spec hq hne) h4
    nlinarith
  · by_contra hne
    have := mul_lt_mul_of_pos_left (M.WH_concave.max_strict M.qH_spec hy hne) h5
    nlinarith

/-- The first best is relaxed feasible exactly when (9.7) fails. -/
theorem relaxed_firstBest_iff (hu : UtilityFn u u') :
    M.Relaxed u M.qL M.qH 0 0 ↔ ¬ M.FirstBestFails := by
  unfold Relaxed FirstBestFails
  rw [hu.zero]
  constructor
  · rintro ⟨-, -, h, -⟩ h2
    linarith
  · intro h
    push Not at h
    exact ⟨M.qL_spec.1, M.qH_spec.1, by linarith, by simp⟩

/-- Properties of the solutions of the relaxed program under (9.7), except the first-order
condition. -/
theorem relaxed_opt (hu : UtilityFn u u') (h7 : M.FirstBestFails) {q y a b : ℝ}
    (hf : M.Relaxed u q y a b)
    (hopt : ∀ q' y' a' b', M.Relaxed u q' y' a' b' →
      M.relaxedValue q' y' a' b' ≤ M.relaxedValue q y a b) :
    M.ν * u a + (1 - M.ν) * u b = 0 ∧ y = M.qH ∧ a - b = M.mimic q - M.WH y ∧ M.qL ≤ q ∧
      b < 0 ∧ 0 < a := by
  obtain ⟨hq, hy, hc, hp⟩ := hf
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hyeq : y = M.qH := by
    by_contra hne
    have h1 := M.WH_concave.max_strict M.qH_spec hy hne
    have h2 := hopt q M.qH a b ⟨hq, M.qH_spec.1, by linarith, hp⟩
    have h3 := mul_lt_mul_of_pos_left h1 hν'
    unfold relaxedValue at h2
    nlinarith
  have hpc : M.ν * u a + (1 - M.ν) * u b = 0 := by
    by_contra hne
    have hpos : 0 < M.ν * u a + (1 - M.ν) * u b := lt_of_le_of_ne hp (Ne.symm hne)
    have hcont : Continuous fun s : ℝ => M.ν * u (a - s) + (1 - M.ν) * u (b - s) := by
      have := hu.continuous
      fun_prop
    have hev : ∀ᶠ s in nhds (0 : ℝ), 0 < M.ν * u (a - s) + (1 - M.ν) * u (b - s) :=
      hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hpos))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hball (y := ε / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have h2 := hopt q y (a - ε / 2) (b - ε / 2) ⟨hq, hy, by linarith, h1.le⟩
    unfold relaxedValue at h2
    nlinarith
  have hcost := M.pc_cost hu hp
  -- the constraint (9.2) binds: otherwise move towards the first best
  have hbind : a - b = M.mimic q - M.WH y := by
    by_contra hne
    have hsl : M.mimic q - M.WH y < a - b := lt_of_le_of_ne hc (Ne.symm hne)
    have hnf : ¬ (q = M.qL ∧ y = M.qH ∧ a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl, rfl, rfl⟩
      exact (M.relaxed_firstBest_iff hu).1 ⟨hq, hy, hc, hp⟩ h7
    have hlt : M.relaxedValue q y a b < M.ν * M.WL M.qL + (1 - M.ν) * M.WH M.qH := by
      by_contra h
      push Not at h
      exact hnf ((M.relaxed_le_firstBest hu ⟨hq, hy, hc, hp⟩).2 h)
    set D := M.mimic q - M.WH y with hD
    set k := M.mimic M.qL - M.WH M.qH with hk
    have hk0 : 0 < k := by have : M.WH M.qH < M.mimic M.qL := h7; linarith
    -- the outputs move linearly, the mimicking surplus is concave: use continuity
    have hcm : ContinuousWithinAt (fun s : ℝ => (1 - s) * (a - b) - M.mimic ((1 - s) * q + s * M.qL)
        + M.WH y) (Set.Icc 0 1) 0 := by
      have hin : ContinuousOn (fun s : ℝ => M.mimic ((1 - s) * q + s * M.qL)) (Set.Icc 0 1) := by
        refine M.mimic_concave.cont.comp (by fun_prop) ?_
        intro s hs
        have := M.qL_spec.1
        have h1 : 0 ≤ 1 - s := by linarith [hs.2]
        exact add_nonneg (mul_nonneg h1 hq) (mul_nonneg hs.1 this)
      have h2 := hin 0 (by simp)
      have h3 : ContinuousWithinAt (fun s : ℝ => (1 - s) * (a - b)) (Set.Icc 0 1) 0 := by
        fun_prop
      exact (h3.sub h2).add continuousWithinAt_const
    have hv0 : 0 < (1 - (0 : ℝ)) * (a - b) - M.mimic ((1 - (0 : ℝ)) * q + 0 * M.qL) + M.WH y := by
      simp only [sub_zero, one_mul, zero_mul, add_zero]; linarith
    have hev := hcm.eventually (lt_mem_nhds hv0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    set s := min (ε / 2) 1 with hs
    have hs0 : 0 < s := lt_min (by linarith) one_pos
    have hs1 : s ≤ 1 := min_le_right _ _
    have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
    have h1 := hball (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsε)
      ⟨hs0.le, hs1⟩
    have hs1' : 0 ≤ 1 - s := by linarith
    have hqn : 0 ≤ (1 - s) * q + s * M.qL :=
      add_nonneg (mul_nonneg hs1' hq) (mul_nonneg hs0.le M.qL_spec.1)
    have hua : (1 - s) * u a ≤ u ((1 - s) * a) := by
      have := hu.strictConcaveOn.concaveOn.2 (Set.mem_univ a) (Set.mem_univ 0) hs1' hs0.le
        (by ring)
      simpa [hu.zero] using this
    have hub : (1 - s) * u b ≤ u ((1 - s) * b) := by
      have := hu.strictConcaveOn.concaveOn.2 (Set.mem_univ b) (Set.mem_univ 0) hs1' hs0.le
        (by ring)
      simpa [hu.zero] using this
    have h2 := hopt ((1 - s) * q + s * M.qL) y ((1 - s) * a) ((1 - s) * b)
      ⟨hqn, hy, by nlinarith, by
        have := mul_nonneg hs1' hp
        nlinarith [mul_le_mul_of_nonneg_left hua hν.le, mul_le_mul_of_nonneg_left hub hν'.le]⟩
    have h3 : (1 - s) * M.WL q + s * M.WL M.qL ≤ M.WL ((1 - s) * q + s * M.qL) := by
      have := M.WL_concave.strictConcaveOn.concaveOn.2 (Set.mem_Ici.2 hq)
        (Set.mem_Ici.2 M.qL_spec.1) hs1' hs0.le (by ring)
      simpa using this
    have h4 := mul_le_mul_of_nonneg_left h3 hν.le
    rw [hyeq] at h2 hlt
    unfold relaxedValue at h2 hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hs0]
  have hqge : M.qL ≤ q := by
    by_contra hlt
    push Not at hlt
    set δ := max 0 (M.mimic M.qL - M.mimic q) with hδ
    have hΦ := M.Φ_strictMonoOn (Set.mem_Ici.2 hq) (Set.mem_Ici.2 M.qL_spec.1) hlt
    have hW := M.WL_concave.max_strict M.qL_spec hq hlt.ne
    have hδlt : δ < M.WL M.qL - M.WL q :=
      max_lt (by linarith) (by rw [M.mimic_eq, M.mimic_eq]; linarith)
    have hδ0 : 0 ≤ δ := le_max_left _ _
    have hδ1 : M.mimic M.qL - M.mimic q ≤ δ := le_max_right _ _
    have h2 := hopt M.qL y (a + δ) b ⟨M.qL_spec.1, hy, by linarith, by
      have := hu.strictMono.monotone (by linarith : a ≤ a + δ)
      nlinarith [mul_le_mul_of_nonneg_left this hν.le]⟩
    unfold relaxedValue at h2
    nlinarith [mul_lt_mul_of_pos_left hδlt hν]
  have hba : b < a := by
    by_contra hle
    push Not at hle
    have h2 := hopt q y 0 0 ⟨hq, hy, by linarith, by simp [hu.zero]⟩
    have h3 : a = 0 ∧ b = 0 := hcost.2 (by unfold relaxedValue at h2; linarith)
    obtain ⟨rfl, rfl⟩ := h3
    -- then full insurance; the output solves an unconstrained problem locally
    have hz : M.mimic q = M.WH y := by linarith
    have hqL := h7.qL_pos
    have hne : M.qL < q := by
      rcases hqge.eq_or_lt with e | e
      · exfalso
        have : M.WH M.qH < M.mimic M.qL := h7
        rw [e, hz, hyeq] at this
        exact lt_irrefl _ this
      · exact e
    -- marginal argument: reduce the output and give a small lottery
    have hq0 : 0 < q := hqL.trans hne
    have hG := (M.mimic_concave.deriv q hq0)
    have hWd := (M.WL_concave.deriv q hq0)
    have hWneg : M.SL' q - M.θL < 0 := M.WL_concave.deriv_neg_of_gt M.qL_spec hne
    have hGneg := (M.footnote_9_4 hqL hne.le (lt_add_one q)).1
    set g := M.SH' q - M.θL
    set w := M.SL' q - M.θL
    -- choose the payoffs `a = (1-ν) k s + η s`, `b = -ν k s + η s`
    set k := 2 * (-g) with hkdef
    have hk0 : 0 < k := by linarith
    set η := M.ν * (-w) / 2 with hηdef
    have hη0 : 0 < η := by have := mul_pos hν (neg_pos.2 hWneg); linarith
    have hd1 : HasDerivAt (fun s : ℝ => k * s - M.mimic (q - s) + M.WH y) (k + g) 0 := by
      have e1 : HasDerivAt (fun s : ℝ => q - s) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub q
      have e2 := HasDerivAt.comp (0 : ℝ) (h₂ := M.mimic) (h := fun s : ℝ => q - s)
        (by simpa using hG) e1
      have e3 := (((hasDerivAt_id (0 : ℝ)).const_mul k).sub e2).add_const (M.WH y)
      refine e3.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun s : ℝ => M.ν * u (((1 - M.ν) * k + η) * s) +
        (1 - M.ν) * u ((-(M.ν * k) + η) * s)) (u' 0 * η) 0 := by
      have e1 : ∀ c : ℝ, HasDerivAt (fun s : ℝ => u (c * s)) (u' 0 * c) 0 := by
        intro c
        have e2 : HasDerivAt (fun s : ℝ => c * s) c 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
        exact HasDerivAt.comp (0 : ℝ) (h₂ := u) (h := fun s : ℝ => c * s)
          (by simpa using hu.deriv 0) e2
      refine (((e1 _).const_mul M.ν).add ((e1 _).const_mul (1 - M.ν))).congr_deriv ?_
      ring
    have hd3 : HasDerivAt (fun s : ℝ => M.ν * M.WL (q - s) - η * s - M.ν * M.WL q)
        (M.ν * (-w) - η) 0 := by
      have e1 : HasDerivAt (fun s : ℝ => q - s) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub q
      have e2 := HasDerivAt.comp (0 : ℝ) (h₂ := M.WL) (h := fun s : ℝ => q - s)
        (by simpa using hWd) e1
      have e3 := ((e2.const_mul M.ν).sub ((hasDerivAt_id (0 : ℝ)).const_mul η)).sub_const
        (M.ν * M.WL q)
      refine e3.congr_deriv ?_
      ring
    have hu0 := hu.pos 0
    have hall := (informed_eventually_pos hd1 (by simp only [mul_zero, sub_zero]; linarith)
      (by linarith)).and
      ((informed_eventually_pos hd2 (by simp [hu.zero]) (mul_pos hu0 hη0)).and
        ((informed_eventually_pos hd3 (by simp) (by linarith)).and
          ((Filter.eventually_of_mem (Ioo_mem_nhdsGT hq0) fun _ h => h).and self_mem_nhdsWithin)))
    obtain ⟨s, h1, h3, h4, h5, h6⟩ := hall.exists
    have h8 := hopt (q - s) y (((1 - M.ν) * k + η) * s) ((-(M.ν * k) + η) * s)
      ⟨by linarith [h5.2], hy, by nlinarith, h3.le⟩
    unfold relaxedValue at h8
    nlinarith
  refine ⟨hpc, hyeq, hbind, hqge, ?_, ?_⟩
  · by_contra hb
    push Not at hb
    have h1 := hu.strictMono.monotone hb
    have h2 := hu.strictMono (hb.trans_lt hba)
    rw [hu.zero] at h1 h2
    nlinarith [mul_pos hν h2, mul_nonneg hν'.le h1]
  · by_contra ha
    push Not at ha
    have h1 := hu.strictMono.monotone ha
    have h2 := hu.strictMono (hba.trans_le ha)
    rw [hu.zero] at h1 h2
    nlinarith [mul_neg_of_pos_of_neg hν' h2, mul_nonneg hν.le (neg_nonneg.2 h1)]

/-- The multiplier `λ` of (9.2) in **(9.11)** (Laffont-Martimort, p. 328), for the agent's marginal
utilities `x = u'(U̲)` and `y = u'(Ū)`. -/
noncomputable def multiplier (x y : ℝ) : ℝ :=
  M.ν * (1 - M.ν) * (y - x) / (M.ν * x + (1 - M.ν) * y)

/-- The first-order condition of the relaxed program with respect to the output `q̲`. -/
theorem relaxed_foc (hu : UtilityFn u u') {q y a b : ℝ} (hq0 : 0 < q) (hf : M.Relaxed u q y a b)
    (hpc : M.ν * u a + (1 - M.ν) * u b = 0) (hbind : a - b = M.mimic q - M.WH y)
    (hopt : ∀ q' y' a' b', M.Relaxed u q' y' a' b' →
      M.relaxedValue q' y' a' b' ≤ M.relaxedValue q y a b) :
    M.ν * (M.SL' q - M.θL) = M.multiplier (u' a) (u' b) * (M.SH' q - M.θL) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have ha := hu.pos a
  have hb := hu.pos b
  have hD : 0 < M.ν * u' a + (1 - M.ν) * u' b := add_pos (mul_pos hν ha) (mul_pos hν' hb)
  have hG := M.mimic_concave.deriv q hq0
  have hW := M.WL_concave.deriv q hq0
  unfold multiplier
  set g := M.SH' q - M.θL
  set w := M.SL' q - M.θL
  set Dn := M.ν * u' a + (1 - M.ν) * u' b with hDn
  by_contra hne
  set K := M.ν * w - M.ν * (1 - M.ν) * (u' b - u' a) / Dn * g with hK
  have hK0 : 0 < K ^ 2 := by
    have : K ≠ 0 := fun h => hne (by linarith)
    positivity
  set e0 := M.ν + 1 / Dn - M.ν * u' a / Dn with he0
  set ε := K ^ 2 / (2 * (|e0| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεe : e0 * ε ≤ K ^ 2 / 2 := by
    have h1 : e0 * ε ≤ (|e0| + 1) * ε :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self e0]) hε0.le
    have h2 : (|e0| + 1) * ε = K ^ 2 / 2 := by
      rw [hε]
      have : |e0| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  set db := (ε - M.ν * u' a * (g * K + ε)) / Dn with hdb
  set da := db + g * K + ε with hda
  have hd1 : HasDerivAt (fun s : ℝ => (a + da * s) - (b + db * s) - M.mimic (q + K * s) + M.WH y)
      ε 0 := by
    have e1 : ∀ c d : ℝ, HasDerivAt (fun s : ℝ => c + d * s) d 0 := by
      intro c d
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c
    have e2 := HasDerivAt.comp (0 : ℝ) (h₂ := M.mimic) (h := fun s : ℝ => q + K * s)
      (by simpa using hG) (e1 q K)
    refine ((((e1 a da).sub (e1 b db)).sub e2).add_const (M.WH y)).congr_deriv ?_
    rw [hda]; ring
  have hd2 : HasDerivAt (fun s : ℝ => M.ν * u (a + da * s) + (1 - M.ν) * u (b + db * s)) ε 0 := by
    have e1 : ∀ c d : ℝ, HasDerivAt (fun s : ℝ => u (c + d * s)) (u' c * d) 0 := by
      intro c d
      have e2 : HasDerivAt (fun s : ℝ => c + d * s) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c
      exact HasDerivAt.comp (0 : ℝ) (h₂ := u) (h := fun s : ℝ => c + d * s)
        (by simpa using hu.deriv c) e2
    refine (((e1 a da).const_mul M.ν).add ((e1 b db).const_mul (1 - M.ν))).congr_deriv ?_
    have h1 : db * Dn = ε - M.ν * u' a * (g * K + ε) := by rw [hdb]; field_simp
    rw [hda]
    have h2 : M.ν * (u' a * (db + g * K + ε)) + (1 - M.ν) * (u' b * db) =
      db * Dn + M.ν * u' a * (g * K + ε) := by rw [hDn]; ring
    rw [h2, h1]; ring
  have hd3 : HasDerivAt (fun s : ℝ => M.relaxedValue (q + K * s) y (a + da * s) (b + db * s) -
      M.relaxedValue q y a b) (K ^ 2 - e0 * ε) 0 := by
    have e1 : ∀ c d : ℝ, HasDerivAt (fun s : ℝ => c + d * s) d 0 := by
      intro c d
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c
    have e2 := HasDerivAt.comp (0 : ℝ) (h₂ := M.WL) (h := fun s : ℝ => q + K * s)
      (by simpa using hW) (e1 q K)
    have e3 := (((e2.sub (e1 a da)).const_mul M.ν).add
      (((e1 b db).const_sub (M.WH y)).const_mul (1 - M.ν))).sub_const (M.relaxedValue q y a b)
    refine e3.congr_deriv ?_
    have h1 : M.ν * (w * K - da) + (1 - M.ν) * -db = M.ν * w * K - M.ν * (g * K + ε) - db := by
      rw [hda]; ring
    rw [h1, hdb, he0]
    have h2 : M.ν * w = K + M.ν * (1 - M.ν) * (u' b - u' a) / Dn * g := by rw [hK]; ring
    rw [h2]
    have h3 : (1 - M.ν) * u' b = Dn - M.ν * u' a := by rw [hDn]; ring
    have h4 : M.ν * (1 - M.ν) * (u' b - u' a) = M.ν * (Dn - u' a) := by linear_combination M.ν * h3
    rw [h4]
    field_simp
    ring
  have hqc : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < q + K * s := by
    have h1 : ContinuousAt (fun s : ℝ => q + K * s) 0 := by fun_prop
    exact (h1.eventually (lt_mem_nhds (by simpa using hq0))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, h1, h2, h3, h4⟩ := ((informed_eventually_pos hd1
    (by simp only [mul_zero, add_zero]; linarith) hε0).and
    ((informed_eventually_pos hd2 (by simpa using hpc) hε0).and
      ((informed_eventually_pos hd3 (by simp) (by linarith)).and hqc))).exists
  have := hopt (q + K * s) y (a + da * s) (b + db * s) ⟨h4.le, hf.2.1, by linarith, h2.le⟩
  linarith

/-- Among lotteries of the agent with at least the spread `D ≥ 0`, one with the spread `D` that
leaves him at zero utility is cheapest. -/
theorem relaxed_lottery (hu : UtilityFn u u') {D : ℝ} (hD : 0 ≤ D) :
    ∃ b, -D ≤ b ∧ b ≤ 0 ∧ M.ν * u (b + D) + (1 - M.ν) * u b = 0 ∧
      ∀ a' b', D ≤ a' - b' → 0 ≤ M.ν * u a' + (1 - M.ν) * u b' →
        M.ν * (b + D) + (1 - M.ν) * b ≤ M.ν * a' + (1 - M.ν) * b' := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hcont : ContinuousOn (fun b : ℝ => M.ν * u (b + D) + (1 - M.ν) * u b)
      (Set.Icc (-D) 0) := by
    have := hu.continuous
    fun_prop
  have hlo : M.ν * u (-D + D) + (1 - M.ν) * u (-D) ≤ 0 := by
    have := hu.strictMono.monotone (by linarith : -D ≤ 0)
    rw [hu.zero] at this
    simp only [neg_add_cancel, hu.zero, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hν'.le this
  have hhi : 0 ≤ M.ν * u (0 + D) + (1 - M.ν) * u 0 := by
    have := hu.strictMono.monotone hD
    rw [hu.zero] at this
    simp only [zero_add, hu.zero, mul_zero, add_zero]
    exact mul_nonneg hν.le this
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc (by linarith : -D ≤ 0) hcont ⟨hlo, hhi⟩
  refine ⟨b, hb.1, hb.2, hb0, fun a' b' h1 h2 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hb0' : M.ν * u (b + D) + (1 - M.ν) * u b = 0 := hb0
  have hb' : b' < b := by nlinarith
  rcases le_or_gt a' (b + D) with h3 | h3
  · have h4 := hu.strictMono hb'
    have h5 := hu.strictMono.monotone h3
    nlinarith [mul_lt_mul_of_pos_left h4 hν', mul_le_mul_of_nonneg_left h5 hν.le]
  · have h4 := hu.le_tangent (b + D) a'
    have h5 := hu.le_tangent b b'
    have h6 : u' (b + D) ≤ u' b := hu.anti.antitone (by linarith)
    have h7 := hu.pos (b + D)
    have h8 : M.ν * (a' - (b + D)) < (1 - M.ν) * (b - b') := by nlinarith
    have h9 : u' (b + D) * (M.ν * (a' - (b + D))) < u' (b + D) * ((1 - M.ν) * (b - b')) :=
      mul_lt_mul_of_pos_left h8 h7
    have h10 : u' (b + D) * ((1 - M.ν) * (b - b')) ≤ u' b * ((1 - M.ν) * (b - b')) :=
      mul_le_mul_of_nonneg_right h6 (mul_nonneg hν'.le (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left h4 hν.le, mul_le_mul_of_nonneg_left h5 hν'.le]

/-- **The output (9.20)** (Laffont-Martimort, pp. 331-332), corrected: under (9.7) there is exactly
one output `q₀ ≥ q̲*` with `S(q̄*, θH) - θH q̄* = S(q₀, θH) - θL q₀`, and `q₀ > q̲*`. Beyond `q̲*`
the incentive constraint (9.19) holds exactly from `q₀` on. The draft prints `q₀ < q̲*`. -/
theorem equation_9_20 (h7 : M.FirstBestFails) : ∃ q0, M.qL < q0 ∧ M.mimic q0 = M.WH M.qH ∧
    (∀ q, M.qL ≤ q → (M.mimic q ≤ M.WH M.qH ↔ q0 ≤ q)) ∧
      ∀ q, M.qL ≤ q → M.mimic q = M.WH M.qH → q = q0 := by
  have hq := h7.qL_pos
  have hg := (M.footnote_9_4 hq le_rfl (lt_add_one _)).1
  have h7' : M.WH M.qH < M.mimic M.qL := h7
  set g := M.SH' M.qL - M.θL
  set z := M.qL + (M.mimic M.qL - M.WH M.qH) / (-g) with hz
  have hz0 : M.qL ≤ z := by
    have : 0 ≤ (M.mimic M.qL - M.WH M.qH) / (-g) := div_nonneg (by linarith) (by linarith)
    linarith
  have hzv : M.mimic z ≤ M.WH M.qH := by
    have h1 := M.mimic_concave.le_tangent hq (hq.le.trans hz0) (x := z)
    have h2 : g * (z - M.qL) = -(M.mimic M.qL - M.WH M.qH) := by
      rw [hz]
      have : g ≠ 0 := by linarith
      field_simp
      ring
    linarith
  obtain ⟨q0, hq0, hv⟩ := intermediate_value_Icc' hz0
    (M.mimic_concave.cont.mono fun x hx => Set.mem_Ici.2 (hq.le.trans hx.1)) ⟨hzv, h7'.le⟩
  have hlt : M.qL < q0 := by
    rcases hq0.1.eq_or_lt with e | e
    · rw [← e] at hv; linarith
    · exact e
  have hiff : ∀ q, M.qL ≤ q → (M.mimic q ≤ M.WH M.qH ↔ q0 ≤ q) := by
    intro q hqq
    constructor
    · intro h
      by_contra hc
      push Not at hc
      linarith [(M.footnote_9_4 hq hqq hc).2]
    · intro h
      rcases h.eq_or_lt with e | e
      · rw [← e, hv]
      · linarith [(M.footnote_9_4 hq hq0.1 e).2]
  refine ⟨q0, hlt, hv, hiff, fun q hqq he => ?_⟩
  refine le_antisymm ?_ ((hiff q hqq).1 he.le)
  by_contra hc
  push Not at hc
  linarith [(M.footnote_9_4 hq hq0.1 hc).2]

end InformedModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The informed principal: Proposition 9.1 (Section 9.2)

Laffont and Martimort, pp. 326-330. The optimal contract among all contracts that satisfy the
principal's incentive constraints (9.1), (9.2) and the agent's participation constraint (9.5).

* `InformedModel.proposition_9_1`: the properties of every optimal contract under (9.7), with
  `InformedModel.proposition_9_1_exists` (existence), `InformedModel.proposition_9_1_unique`
  (uniqueness when `Φ` is concave) and `InformedModel.proposition_9_1_no_conflict` (without (9.7)
  the first best is optimal).
* `InformedModel.equation_9_8_13`: the first-order conditions.
* `InformedModel.proposition_9_1_printed_false`: the proposition needs (9.7).

Departures: the proposition needs (9.7), which the text assumes before it. Condition (9.14), which
the book leaves to be checked ex post, follows from (9.7).
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

namespace InformedModel

variable (M : InformedModel) {u u' : ℝ → ℝ}

/-- The relaxed program has a solution under (9.7). -/
theorem relaxed_exists (hu : UtilityFn u u') (h7 : M.FirstBestFails) :
    ∃ q y a b, M.Relaxed u q y a b ∧ ∀ q' y' a' b', M.Relaxed u q' y' a' b' →
      M.relaxedValue q' y' a' b' ≤ M.relaxedValue q y a b := by
  obtain ⟨q0, hq0, hv0, hiff, -⟩ := M.equation_9_20 h7
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hqL := h7.qL_pos
  have h7' : M.WH M.qH < M.mimic M.qL := h7
  set Dm := M.mimic M.qL - M.WH M.qH with hDm
  set box : Set (ℝ × ℝ × ℝ) := Set.Icc M.qL q0 ×ˢ (Set.Icc 0 Dm ×ˢ Set.Icc (-Dm) 0) with hbox
  set F : Set (ℝ × ℝ × ℝ) := {p | p ∈ box ∧ M.mimic p.1 - M.WH M.qH ≤ p.2.1 - p.2.2 ∧
    0 ≤ M.ν * u p.2.1 + (1 - M.ν) * u p.2.2} with hF
  have hbc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : ∀ p ∈ box, p.1 ∈ Set.Ici (0 : ℝ) := fun p hp =>
    Set.mem_Ici.2 (hqL.le.trans hp.1.1)
  have hmc : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.mimic p.1) box :=
    M.mimic_concave.cont.comp continuousOn_fst hsub
  have hWc : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.WL p.1) box :=
    M.WL_concave.cont.comp continuousOn_fst hsub
  have huc := hu.continuous
  have hFc : IsCompact F := by
    have h1 : IsClosed {p | p ∈ box ∧ M.mimic p.1 - M.WH M.qH ≤ p.2.1 - p.2.2} :=
      hbc.isClosed.isClosed_le (f := fun p => M.mimic p.1 - M.WH M.qH)
        (g := fun p => p.2.1 - p.2.2) (hmc.sub continuousOn_const) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ M.ν * u p.2.1 + (1 - M.ν) * u p.2.2} :=
      isClosed_le continuous_const (by fun_prop)
    have h3 : F = box ∩ ({p | p ∈ box ∧ M.mimic p.1 - M.WH M.qH ≤ p.2.1 - p.2.2} ∩
        {p : ℝ × ℝ × ℝ | 0 ≤ M.ν * u p.2.1 + (1 - M.ν) * u p.2.2}) := by
      ext p
      simp only [hF, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [h3]
    exact hbc.inter_right (h1.inter h2)
  have hne : F.Nonempty := by
    refine ⟨(q0, 0, 0), ⟨⟨⟨hq0.le, le_rfl⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩, ?_, ?_⟩⟩
    · simp only; linarith
    · simp only [hu.zero, mul_zero, add_zero, le_refl]
  obtain ⟨p, hp, hmax⟩ := hFc.exists_isMaxOn hne
    (f := fun p => M.relaxedValue p.1 M.qH p.2.1 p.2.2) (by
      unfold relaxedValue
      have := hWc.mono (fun p (hp : p ∈ F) => hp.1)
      fun_prop)
  refine ⟨p.1, M.qH, p.2.1, p.2.2, ⟨hsub p hp.1, M.qH_spec.1, hp.2.1, hp.2.2⟩, ?_⟩
  -- every feasible point is dominated by one of `F`
  have hdom : ∀ q' a' b', M.qL ≤ q' → q' ≤ q0 → M.mimic q' - M.WH M.qH ≤ a' - b' →
      0 ≤ M.ν * u a' + (1 - M.ν) * u b' →
      M.relaxedValue q' M.qH a' b' ≤ M.relaxedValue p.1 M.qH p.2.1 p.2.2 := by
    intro q' a' b' h1 h2 h3 h4
    have hD0 : 0 ≤ M.mimic q' - M.WH M.qH := by
      rcases h2.eq_or_lt with e | e
      · rw [e, hv0, sub_self]
      · have := (M.footnote_9_4 hqL h1 e).2
        linarith
    have hDm' : M.mimic q' - M.WH M.qH ≤ Dm := by
      rcases h1.eq_or_lt with e | e
      · rw [← e]
      · have := (M.footnote_9_4 hqL le_rfl e).2
        linarith
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := M.relaxed_lottery hu hD0
    have h5 := hb4 a' b' h3 h4
    have h6 : M.relaxedValue q' M.qH (b + (M.mimic q' - M.WH M.qH)) b ≤
        M.relaxedValue p.1 M.qH p.2.1 p.2.2 :=
      hmax (a := (q', b + (M.mimic q' - M.WH M.qH), b))
        ⟨⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
          ⟨by simp only; linarith, hb2⟩⟩, by simp only; linarith, hb3.ge⟩
    unfold relaxedValue at h6 ⊢
    linarith
  intro q' y' a' b' ⟨h1, h2, h3, h4⟩
  have hy := M.qH_spec.2 y' h2
  have hstep : M.relaxedValue q' y' a' b' ≤ M.relaxedValue q' M.qH a' b' := by
    unfold relaxedValue
    nlinarith [mul_le_mul_of_nonneg_left hy hν'.le]
  refine hstep.trans ?_
  rcases le_or_gt M.qL q' with h5 | h5
  · rcases le_or_gt q' q0 with h6 | h6
    · exact hdom q' a' b' h5 h6 (by linarith) h4
    · have h7 := (M.pc_cost hu h4).1
      have h8 := M.WL_concave.lt_of_max_lt M.qL_spec hq0.le h6
      refine le_trans ?_ (hdom q0 0 0 hq0.le le_rfl (by linarith) (by simp [hu.zero]))
      unfold relaxedValue
      nlinarith [mul_lt_mul_of_pos_left h8 hν]
  · set δ := max 0 (M.mimic M.qL - M.mimic q') with hδ
    have hΦ := M.Φ_strictMonoOn (Set.mem_Ici.2 h1) (Set.mem_Ici.2 hqL.le) h5
    have hW := M.WL_concave.max_strict M.qL_spec h1 h5.ne
    have hδlt : δ < M.WL M.qL - M.WL q' :=
      max_lt (by linarith) (by rw [M.mimic_eq, M.mimic_eq]; linarith)
    have hδ0 : 0 ≤ δ := le_max_left _ _
    have hδ1 : M.mimic M.qL - M.mimic q' ≤ δ := le_max_right _ _
    refine le_trans ?_ (hdom M.qL (a' + δ) b' le_rfl hq0.le (by linarith) (by
      have := hu.strictMono.monotone (by linarith : a' ≤ a' + δ)
      nlinarith [mul_le_mul_of_nonneg_left this hν.le]))
    unfold relaxedValue
    nlinarith [mul_lt_mul_of_pos_left hδlt hν]

/-- Under (9.7) the solutions of program (P) are those of the relaxed program: the constraint (9.1)
that the book drops holds. -/
theorem optimal_iff_relaxed (hu : UtilityFn u u') (h7 : M.FirstBestFails) (K : RentPair) :
    M.Optimal u K ↔ M.Relaxed u K.qL K.qH (M.moneyL K) (M.moneyH K) ∧
      ∀ q y a b, M.Relaxed u q y a b →
        M.relaxedValue q y a b ≤ M.relaxedValue K.qL K.qH (M.moneyL K) (M.moneyH K) := by
  have hback : ∀ K : RentPair, M.Relaxed u K.qL K.qH (M.moneyL K) (M.moneyH K) →
      (∀ q y a b, M.Relaxed u q y a b →
        M.relaxedValue q y a b ≤ M.relaxedValue K.qL K.qH (M.moneyL K) (M.moneyH K)) →
      M.Feasible u K := by
    intro K h1 h2
    have h3 := M.relaxed_opt hu h7 h1 h2
    refine (M.feasible_iff u K).2 ⟨h1, ?_⟩
    rw [h3.2.2.1, M.mimic_eq]
    have h4 : K.qH ≤ K.qL := by rw [h3.2.1]; exact M.claim_9_firstBest_order.1.trans h3.2.2.2.1
    have := M.Φ_strictMonoOn.monotoneOn (Set.mem_Ici.2 h1.2.1) (Set.mem_Ici.2 h1.1) h4
    linarith
  constructor
  · intro h
    have h1 := (M.feasible_iff u K).1 h.1
    refine ⟨h1.1, ?_⟩
    obtain ⟨q0, y0, a0, b0, h2, h3⟩ := M.relaxed_exists hu h7
    set K0 : RentPair := ⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩ with hK0
    have e1 : M.moneyL K0 = a0 := by simp only [moneyL, hK0]; ring
    have e2 : M.moneyH K0 = b0 := by simp only [moneyH, hK0]; ring
    have h4 : M.Feasible u K0 := hback K0 (by rw [e1, e2]; exact h2) (by rw [e1, e2]; exact h3)
    have h5 := h.2 K0 h4
    rw [M.value_eq, M.value_eq, e1, e2] at h5
    exact fun q y a b hr => (h3 q y a b hr).trans h5
  · rintro ⟨h1, h2⟩
    refine ⟨hback K h1 h2, fun K' hK' => ?_⟩
    rw [M.value_eq, M.value_eq]
    exact h2 _ _ _ _ ((M.feasible_iff u K').1 hK').1

/-- **Existence for Proposition 9.1** (Laffont-Martimort, p. 328): under (9.7) program (P) has an
optimal contract. -/
theorem proposition_9_1_exists (hu : UtilityFn u u') (h7 : M.FirstBestFails) :
    ∃ K, M.Optimal u K := by
  obtain ⟨q0, y0, a0, b0, h2, h3⟩ := M.relaxed_exists hu h7
  refine ⟨⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩, (M.optimal_iff_relaxed hu h7 _).2 ?_⟩
  have e1 : M.moneyL ⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩ = a0 := by simp only [moneyL]; ring
  have e2 : M.moneyH ⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩ = b0 := by simp only [moneyH]; ring
  rw [e1, e2]
  exact ⟨h2, h3⟩

/-- **Proposition 9.1** (Laffont-Martimort, p. 328). Let the agent be strictly risk averse and let
the first-best allocation violate the principal's incentive constraint, (9.7). In every optimal
contract, among all contracts that satisfy (9.1), (9.2) and (9.5):

* (9.2) and (9.5) bind;
* the output at the high cost is the first-best one;
* the output at the low cost is above the first best;
* `Ū < 0 < U̲`, so that the multiplier (9.11) is positive;
* **(9.14)** holds. It need not be checked ex post, since it follows from (9.7). -/
theorem proposition_9_1 (hu : UtilityFn u u') (h7 : M.FirstBestFails) {K : RentPair}
    (hK : M.Optimal u K) :
    (K.VH = K.VL - M.Φ K.qL ∧ M.ν * u (M.moneyL K) + (1 - M.ν) * u (M.moneyH K) = 0) ∧
      K.qH = M.qH ∧ M.qL < K.qL ∧ (M.moneyH K < 0 ∧ 0 < M.moneyL K) ∧
      0 < M.multiplier (u' (M.moneyL K)) (u' (M.moneyH K)) ∧
      M.SH K.qL - M.θL * K.qL > M.SH M.qH - M.θH * M.qH := by
  obtain ⟨h1, h2⟩ := (M.optimal_iff_relaxed hu h7 K).1 hK
  obtain ⟨h3, h4, h5, h6, h8, h9⟩ := M.relaxed_opt hu h7 h1 h2
  have hq : 0 < K.qL := h7.qL_pos.trans_le h6
  have hfoc := M.relaxed_foc hu hq h1 h3 h5 h2
  have hlam : 0 < M.multiplier (u' (M.moneyL K)) (u' (M.moneyH K)) := by
    unfold multiplier
    have ha := hu.pos (M.moneyL K)
    have hb := hu.pos (M.moneyH K)
    have := hu.anti (h8.trans h9)
    exact div_pos (mul_pos (mul_pos M.ν_pos M.one_sub_ν_pos) (by linarith))
      (add_pos (mul_pos M.ν_pos ha) (mul_pos M.one_sub_ν_pos hb))
  refine ⟨⟨?_, h3⟩, h4, ?_, ⟨h8, h9⟩, hlam, ?_⟩
  · have : M.WL K.qL - K.VL - (M.WH K.qH - K.VH) = M.mimic K.qL - M.WH K.qH := h5
    rw [M.mimic_eq] at this
    linarith
  · rcases h6.eq_or_lt with e | e
    · exfalso
      rw [← e, M.foc_qL h7.qL_pos, sub_self, mul_zero] at hfoc
      have hg := (M.footnote_9_4 h7.qL_pos le_rfl (lt_add_one _)).1
      exact (mul_neg_of_pos_of_neg hlam hg).ne hfoc.symm
    · exact e
  · have : M.moneyL K - M.moneyH K = M.mimic K.qL - M.WH K.qH := h5
    rw [h4] at this
    have h10 : M.mimic K.qL = M.SH K.qL - M.θL * K.qL := rfl
    have h11 : M.WH M.qH = M.SH M.qH - M.θH * M.qH := rfl
    linarith

/-- **(9.8)-(9.13)** (Laffont-Martimort, pp. 327-328), derived at every optimal contract. With
`x = u'(U̲)` and `y = u'(Ū)` the multipliers `λ` of (9.11) and `μ = 1/(ν x + (1 - ν) y) > 0` solve
(9.8) and (9.9), `λ > 0` iff `Ū < U̲`, and the output at the low cost satisfies (9.12) and
(9.13), where the draft misplaces a parenthesis. -/
theorem equation_9_8_13 (hu : UtilityFn u u') (h7 : M.FirstBestFails) {K : RentPair}
    (hK : M.Optimal u K) :
    let x := u' (M.moneyL K)
    let y := u' (M.moneyH K)
    let μ := 1 / (M.ν * x + (1 - M.ν) * y)
    (M.ν - M.multiplier x y - μ * M.ν * x = 0 ∧
        1 - M.ν + M.multiplier x y - μ * (1 - M.ν) * y = 0) ∧ 0 < μ ∧
      (0 < M.multiplier x y ↔ M.moneyH K < M.moneyL K) ∧
      M.SL' K.qL = M.θL - M.multiplier x y * (M.SL' K.qL - M.SH' K.qL) / (M.ν * μ * x) ∧
      M.SL' K.qL = M.θL - (1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL) / x := by
  intro x y μ
  obtain ⟨h1, h2⟩ := (M.optimal_iff_relaxed hu h7 K).1 hK
  obtain ⟨h3, h4, h5, h6, h8, h9⟩ := M.relaxed_opt hu h7 h1 h2
  have hq : 0 < K.qL := h7.qL_pos.trans_le h6
  have hfoc := M.relaxed_foc hu hq h1 h3 h5 h2
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hx : 0 < x := hu.pos _
  have hy : 0 < y := hu.pos _
  have hD : 0 < M.ν * x + (1 - M.ν) * y := add_pos (mul_pos hν hx) (mul_pos hν' hy)
  have hμ : 0 < μ := one_div_pos.2 hD
  have hlam : M.multiplier x y = μ * (M.ν * (1 - M.ν) * (y - x)) := by
    simp only [multiplier, μ]; ring
  have hμD : μ * (M.ν * x + (1 - M.ν) * y) = 1 := by
    simp only [μ]; field_simp
  have h11 : M.SL' K.qL = M.θL - (1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL) / x := by
    have h12 : M.ν * (M.SL' K.qL - M.θL) =
        μ * (M.ν * (1 - M.ν) * (y - x)) * (M.SH' K.qL - M.θL) := by rw [← hlam]; exact hfoc
    have h13 : (M.SL' K.qL - M.θL) * x = -((1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL)) := by
      have h14 : μ * (M.ν * ((M.SL' K.qL - M.θL) * x +
          (1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL))) = 0 := by
        linear_combination h12 + M.ν * (M.SL' K.qL - M.θL) * hμD
      have h15 := (mul_eq_zero.1 h14).resolve_left hμ.ne'
      have h16 := (mul_eq_zero.1 h15).resolve_left hν.ne'
      linarith
    field_simp
    linarith
  refine ⟨⟨?_, ?_⟩, hμ, ?_, ?_, h11⟩
  · rw [hlam]; linear_combination M.ν * (-hμD)
  · rw [hlam]; linear_combination (1 - M.ν) * (-hμD)
  · rw [hlam]
    constructor
    · intro _
      exact h8.trans h9
    · intro h
      have := hu.anti h
      exact mul_pos hμ (mul_pos (mul_pos hν hν') (by simp only [x, y]; linarith))
  · rw [hlam]
    refine h11.trans ?_
    congr 1
    field_simp

/-- **Uniqueness for Proposition 9.1** (Laffont-Martimort, p. 328): if `Φ` is concave the feasible
set is convex in the rents and the outputs, and the optimal contract is unique. The book speaks of
"the" optimal contract without this condition. -/
theorem proposition_9_1_unique (hu : UtilityFn u u') (h7 : M.FirstBestFails)
    (hΦ : ConcaveOn ℝ (Set.Ici 0) M.Φ) : ∃! K, M.Optimal u K := by
  obtain ⟨K, hK⟩ := M.proposition_9_1_exists hu h7
  refine ⟨K, hK, fun K' hK' => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := M.proposition_9_1 hu h7 hK
  obtain ⟨⟨h1', h2'⟩, h3', h4', -⟩ := M.proposition_9_1 hu h7 hK'
  have hq := h7.qL_pos.trans h4
  have hq' := h7.qL_pos.trans h4'
  have hval : M.value K = M.value K' := le_antisymm (hK'.2 K hK.1) (hK.2 K' hK'.1)
  -- the midpoint is feasible
  set Km : RentPair :=
    ⟨(K.VL + K'.VL) / 2, (K.qL + K'.qL) / 2, (K.VH + K'.VH) / 2, M.qH⟩ with hKm
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmid : ∀ {f : ℝ → ℝ}, ConcaveOn ℝ (Set.Ici 0) f →
      (f K.qL + f K'.qL) / 2 ≤ f ((K.qL + K'.qL) / 2) := by
    intro f hf
    have := hf.2 (Set.mem_Ici.2 hq.le) (Set.mem_Ici.2 hq'.le) hhalf hhalf (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * K.qL + 1 / 2 * K'.qL = (K.qL + K'.qL) / 2 by ring] at this
    linarith
  have hm1 : (M.moneyL K + M.moneyL K') / 2 ≤ M.moneyL Km := by
    have := hmid M.WL_concave.strictConcaveOn.concaveOn
    simp only [moneyL, hKm]
    linarith
  have hm2 : M.moneyH Km = (M.moneyH K + M.moneyH K') / 2 := by
    simp only [moneyH, hKm, h3, h3']; ring
  have hrel : M.Relaxed u Km.qL Km.qH (M.moneyL Km) (M.moneyH Km) := by
    refine ⟨by simp only [hKm]; linarith, M.qH_spec.1, ?_, ?_⟩
    · have := hmid hΦ
      simp only [moneyL, moneyH, mimic_eq, hKm]
      linarith
    · have e1 := (hu.strictMono.monotone hm1)
      have e2 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyL K)
        (M.moneyL K')).1
      have e3 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyH K)
        (M.moneyH K')).1
      rw [show 1 / 2 * M.moneyL K + (1 - 1 / 2) * M.moneyL K' = (M.moneyL K + M.moneyL K') / 2 by
        ring] at e2
      rw [show 1 / 2 * M.moneyH K + (1 - 1 / 2) * M.moneyH K' = (M.moneyH K + M.moneyH K') / 2 by
        ring, ← hm2] at e3
      nlinarith [mul_le_mul_of_nonneg_left (e2.trans e1) M.ν_pos.le,
        mul_le_mul_of_nonneg_left e3 M.one_sub_ν_pos.le]
  have hKrel := (M.optimal_iff_relaxed hu h7 K).1 hK
  have hvm : M.value Km = M.value K := by
    have : M.value Km = (M.value K + M.value K') / 2 := by simp only [value, hKm]; ring
    rw [this, ← hval]; ring
  have hKmo : M.Optimal u Km := by
    refine (M.optimal_iff_relaxed hu h7 Km).2 ⟨hrel, fun q y a b hr => ?_⟩
    rw [← M.value_eq, hvm, M.value_eq]
    exact hKrel.2 q y a b hr
  obtain ⟨⟨-, h2m⟩, -⟩ := M.proposition_9_1 hu h7 hKmo
  -- participation binds at the midpoint, so nothing is lost by averaging
  have hLeq : M.moneyL K = M.moneyL K' := by
    by_contra hne
    have e1 := (hu.strictMono.monotone hm1)
    have e2 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyL K)
      (M.moneyL K')).2 hne
    have e3 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyH K)
      (M.moneyH K')).1
    rw [show 1 / 2 * M.moneyL K + (1 - 1 / 2) * M.moneyL K' = (M.moneyL K + M.moneyL K') / 2 by
      ring] at e2
    rw [show 1 / 2 * M.moneyH K + (1 - 1 / 2) * M.moneyH K' = (M.moneyH K + M.moneyH K') / 2 by
      ring, ← hm2] at e3
    nlinarith [mul_lt_mul_of_pos_left (e2.trans_le e1) M.ν_pos,
      mul_le_mul_of_nonneg_left e3 M.one_sub_ν_pos.le]
  have hHeq : M.moneyH K = M.moneyH K' := by
    have h5 : u (M.moneyH K) = u (M.moneyH K') := by
      rw [hLeq] at h2
      have := M.one_sub_ν_pos
      exact mul_left_cancel₀ this.ne' (by linarith)
    exact hu.strictMono.injective h5
  have hqeq : K.qL = K'.qL := by
    by_contra hne
    have e1 := M.WL_concave.strictConcaveOn.2 (Set.mem_Ici.2 hq.le) (Set.mem_Ici.2 hq'.le) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at e1
    rw [show 1 / 2 * K.qL + 1 / 2 * K'.qL = (K.qL + K'.qL) / 2 by ring] at e1
    have e2 : M.moneyL K < M.moneyL Km := by
      have : (M.moneyL K + M.moneyL K') / 2 < M.moneyL Km := by
        simp only [moneyL, hKm]; linarith
      linarith
    have e3 := hu.strictMono e2
    rw [hm2, ← hHeq, show (M.moneyH K + M.moneyH K) / 2 = M.moneyH K by ring] at h2m
    nlinarith [mul_lt_mul_of_pos_left e3 M.ν_pos]
  have hVL : K.VL = K'.VL := by simp only [moneyL, hqeq] at hLeq; linarith
  have hVH : K.VH = K'.VH := by simp only [moneyH, h3, h3'] at hHeq; linarith
  have hqH : K.qH = K'.qH := by rw [h3, h3']
  cases K; cases K'
  simp_all

/-- **Without (9.7) there is no distortion** (Laffont-Martimort, p. 326). If the first-best
allocation satisfies (9.2), the first-best contract (9.6) is the only optimal one. So the statement
of Proposition 9.1 needs (9.7). -/
theorem proposition_9_1_no_conflict (hu : UtilityFn u u') (h7 : ¬ M.FirstBestFails)
    (K : RentPair) : M.Optimal u K ↔ K = M.firstBest := by
  have e1 : M.moneyL M.firstBest = 0 := by simp [moneyL, firstBest]
  have e2 : M.moneyH M.firstBest = 0 := by simp [moneyH, firstBest]
  have hf : M.Feasible u M.firstBest := by
    refine (M.feasible_iff u _).2 ⟨?_, ?_⟩
    · rw [e1, e2]; exact (M.relaxed_firstBest_iff hu).2 h7
    · rw [e1, e2]
      have h1 := M.qL_spec.2 M.qH M.qH_spec.1
      have h2 : M.WL M.qH = M.WH M.qH + M.Φ M.qH + (M.θH - M.θL) * M.qH := by
        simp only [WL, WH, Φ]; ring
      have h3 := mul_nonneg (sub_pos.2 M.θ_lt).le M.qH_spec.1
      simp only [firstBest]
      linarith
  have hv : M.value M.firstBest = M.ν * M.WL M.qL + (1 - M.ν) * M.WH M.qH := rfl
  constructor
  · intro h
    have h1 := h.2 _ hf
    rw [hv, M.value_eq] at h1
    obtain ⟨h2, h3, h4, h5⟩ :=
      (M.relaxed_le_firstBest hu ((M.feasible_iff u K).1 h.1).1).2 h1
    cases K
    simp only [moneyL, moneyH] at h2 h3 h4 h5
    subst h2 h3
    simp only [firstBest, RentPair.mk.injEq, true_and, and_true]
    constructor <;> linarith
  · rintro rfl
    refine ⟨hf, fun K' hK' => ?_⟩
    rw [hv, M.value_eq]
    exact (M.relaxed_le_firstBest hu ((M.feasible_iff u K').1 hK').1).1

/-- An instance: `S(q, θL) = 2A√q`, `S(q, θH) = 2B√q` with `A > B > 0`, costs `1` and `2`. -/
noncomputable def sqrtInformed (A B ν : ℝ) (hB : 0 < B) (hAB : B < A) (h0 : 0 < ν)
    (h1 : ν < 1) : InformedModel where
  SL := fun q => A * (2 * √q)
  SL' := fun q => A * (1 / √q)
  SH := fun q => B * (2 * √q)
  SH' := fun q => B * (1 / √q)
  θL := 1
  θH := 2
  ν := ν
  concaveL := sqrtSurplus.1.concaveFn.const_mul (hB.trans hAB)
  concaveH := sqrtSurplus.1.concaveFn.const_mul hB
  spence := fun q hq =>
    mul_lt_mul_of_pos_right hAB (one_div_pos.2 (Real.sqrt_pos.2 hq))
  θ_lt := by norm_num
  ν_pos := h0
  ν_lt := h1
  attain := by
    have hA : 0 < A := hB.trans hAB
    refine ⟨(2 * A) ^ 2, by positivity, ?_⟩
    rw [Real.sqrt_sq (by positivity)]
    field_simp
    norm_num

/-- In the instance `q̲* = A²`, `q̄* = B²/4`, and (9.7) holds iff `2A² - 4AB + B² < 0`. -/
theorem sqrtInformed_values {A B ν : ℝ} (hB : 0 < B) (hAB : B < A) (h0 : 0 < ν) (h1 : ν < 1) :
    (sqrtInformed A B ν hB hAB h0 h1).qL = A ^ 2 ∧
      (sqrtInformed A B ν hB hAB h0 h1).qH = B ^ 2 / 4 ∧
      ((sqrtInformed A B ν hB hAB h0 h1).FirstBestFails ↔ 2 * A ^ 2 - 4 * A * B + B ^ 2 < 0) := by
  have hA : 0 < A := hB.trans hAB
  set N := sqrtInformed A B ν hB hAB h0 h1 with hN
  have e1 : N.qL = A ^ 2 := by
    refine N.WL_concave.max_unique N.qL_spec (N.WL_concave.max_of_foc (by positivity) ?_)
    simp only [hN, sqrtInformed]
    rw [Real.sqrt_sq hA.le]
    field_simp
    ring
  have e2 : N.qH = B ^ 2 / 4 := by
    refine N.WH_concave.max_unique N.qH_spec (N.WH_concave.max_of_foc (by positivity) ?_)
    simp only [hN, sqrtInformed]
    rw [show B ^ 2 / 4 = (B / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  refine ⟨e1, e2, ?_⟩
  unfold FirstBestFails
  rw [e1, e2]
  simp only [WH, mimic, hN, sqrtInformed]
  rw [Real.sqrt_sq hA.le, show B ^ 2 / 4 = (B / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **The model of Proposition 9.1 is not vacuous, and (9.7) is needed in it.** For `A = 3`, `B = 2`
condition (9.7) holds and the distortion occurs; for `A = 4`, `B = 1` it fails, and in the optimal
contract neither output is distorted although the agent is strictly risk averse. -/
theorem proposition_9_1_printed_false :
    (∃ M : InformedModel, M.FirstBestFails ∧ ConcaveOn ℝ (Set.Ici 0) M.Φ) ∧
      ∃ M : InformedModel, 0 < M.qH ∧ ∀ u u' : ℝ → ℝ, UtilityFn u u' →
        ∃ K, M.Optimal u K ∧ K.qL = M.qL := by
  constructor
  · refine ⟨sqrtInformed 3 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      (sqrtInformed_values _ _ _ _).2.2.2 (by norm_num), ?_⟩
    refine sqrtSurplus.1.concaveFn.strictConcaveOn.concaveOn.congr fun q _ => ?_
    simp only [Φ, sqrtInformed]
    ring
  · refine ⟨sqrtInformed 4 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ?_, fun u u' hu => ⟨_, (InformedModel.proposition_9_1_no_conflict _ hu ?_ _).2 rfl, rfl⟩⟩
    · rw [(sqrtInformed_values _ _ _ _).2.1]; norm_num
    · rw [(sqrtInformed_values _ _ _ _).2.2]; norm_num

end InformedModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The informed principal: limiting cases and signalling (Section 9.2)

Laffont and Martimort, pp. 330-333.

* Risk neutrality: `InformedModel.equation_9_15_16`, the first best is implemented.
* Infinite risk aversion: `InformedModel.claim_9_infinite_risk_aversion`, the unique optimal
  contract with the ex post participation constraints (9.17), (9.18).
* Remark 1, the signalling game: `InformedModel.SeparatingEq`, `InformedModel.PoolingEq`,
  `InformedModel.claim_9_separating`, `InformedModel.claim_9_least_cost`,
  `InformedModel.claim_9_intuitive_criterion`.
* Remark 2, private values: `claim_9_private_values`.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

namespace InformedModel

variable (M : InformedModel)

/-- The first-best surplus. -/
noncomputable def firstBestValue : ℝ := M.ν * M.WL M.qL + (1 - M.ν) * M.WH M.qH

/-- **(9.15)-(9.16)** (Laffont-Martimort, pp. 330-331). If the agent is risk neutral, the rents
`V̲ = W + (1 - ν) Φ(q̲*)` and `V̄ = W - ν Φ(q̲*)`, where `W` is the first-best surplus, together
with the first-best outputs satisfy (9.1), (9.2) and (9.5), the last as an equality; the contract
gives the principal the first-best surplus, and no contract that satisfies (9.5) gives more. Every
optimal contract has the first-best outputs. -/
theorem equation_9_15_16 :
    let K : RentPair := ⟨M.firstBestValue + (1 - M.ν) * M.Φ M.qL, M.qL,
      M.firstBestValue - M.ν * M.Φ M.qL, M.qH⟩
    M.Feasible id K ∧ M.ν * M.moneyL K + (1 - M.ν) * M.moneyH K = 0 ∧
      M.value K = M.firstBestValue ∧ M.Optimal id K ∧
      ∀ K', M.Optimal id K' → K'.qL = M.qL ∧ K'.qH = M.qH := by
  intro K
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have h0 : M.ν * M.moneyL K + (1 - M.ν) * M.moneyH K = 0 := by
    simp only [moneyL, moneyH, K, firstBestValue]; ring
  have hv : M.value K = M.firstBestValue := by simp only [value, K]; ring
  have hf : M.Feasible id K := by
    refine ⟨⟨M.qL_spec.1, M.qH_spec.1⟩, ⟨?_, ?_⟩, ?_⟩
    · have := M.Φ_strictMonoOn.monotoneOn (Set.mem_Ici.2 M.qH_spec.1) (Set.mem_Ici.2 M.qL_spec.1)
        M.claim_9_firstBest_order.1
      simp only [K]
      linarith
    · simp only [K]; linarith
    · exact h0.ge
  have hbound : ∀ K', M.Feasible id K' → M.value K' ≤ M.firstBestValue ∧
      (M.firstBestValue ≤ M.value K' → K'.qL = M.qL ∧ K'.qH = M.qH) := by
    intro K' hK'
    have h1 : 0 ≤ M.ν * (M.WL K'.qL - K'.VL) + (1 - M.ν) * (M.WH K'.qH - K'.VH) := hK'.2.2
    have h2 := M.qL_spec.2 _ hK'.1.1
    have h3 := M.qH_spec.2 _ hK'.1.2
    have h4 := mul_le_mul_of_nonneg_left h2 hν.le
    have h5 := mul_le_mul_of_nonneg_left h3 hν'.le
    unfold value firstBestValue
    refine ⟨by nlinarith, fun h6 => ⟨?_, ?_⟩⟩
    · by_contra hne
      have := mul_lt_mul_of_pos_left (M.WL_concave.max_strict M.qL_spec hK'.1.1 hne) hν
      nlinarith
    · by_contra hne
      have := mul_lt_mul_of_pos_left (M.WH_concave.max_strict M.qH_spec hK'.1.2 hne) hν'
      nlinarith
  refine ⟨hf, h0, hv, ⟨hf, fun K' hK' => by rw [hv]; exact (hbound K' hK').1⟩, fun K' hK' => ?_⟩
  exact (hbound K' hK'.1).2 (hv ▸ hK'.2 K hf)

/-- The constraints of an agent who is infinitely risk averse below zero wealth: (9.1), (9.2) and
the ex post participation constraints **(9.17)-(9.18)** (Laffont-Martimort, p. 331). -/
def SafeFeasible (K : RentPair) : Prop :=
  (0 ≤ K.qL ∧ 0 ≤ K.qH) ∧ M.PrincipalIC K ∧ 0 ≤ M.moneyL K ∧ 0 ≤ M.moneyH K

/-- **(9.19)** (Laffont-Martimort, p. 331): when both participation constraints bind, (9.2) is
`S(q̄, θH) - θH q̄ ≥ S(q̲, θH) - θL q̲`. -/
theorem equation_9_19 (qL qH : ℝ) :
    M.WH qH ≥ M.WL qL - M.Φ qL ↔ M.SH qH - M.θH * qH ≥ M.SH qL - M.θL * qL := by
  rw [← M.mimic_eq]; rfl

/-- **Infinite risk aversion** (Laffont-Martimort, pp. 331-332). Under (9.7) let `q₀` be the output
of (9.20). Among all contracts that satisfy (9.1), (9.2), (9.17) and (9.18) there is exactly one
optimal contract. Both participation constraints bind, the output at the high cost is the first-best
one, and the output at the low cost is `q₀ > q̲*`: the efficient principal consumes too much. The
principal strictly prefers the allocation of state `θL` to that of state `θH` in state `θL` and is
indifferent in state `θH`. -/
theorem claim_9_infinite_risk_aversion (h7 : M.FirstBestFails) : ∃ q0, M.qL < q0 ∧
    M.SH M.qH - M.θH * M.qH = M.SH q0 - M.θL * q0 ∧
    (∀ K, IsBest M.SafeFeasible M.value K ↔ K = ⟨M.WL q0, q0, M.WH M.qH, M.qH⟩) ∧
    M.SL q0 - M.θL * q0 > M.SL M.qH - M.θH * M.qH := by
  obtain ⟨q0, h1, h2, -, -⟩ := M.equation_9_20 h7
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hqL := h7.qL_pos
  have h3 : M.WL q0 = M.WH M.qH + M.Φ q0 := by rw [← h2, M.mimic_eq]; ring
  have hΦ : M.Φ M.qH < M.Φ q0 := M.Φ_strictMonoOn (Set.mem_Ici.2 M.qH_spec.1)
    (Set.mem_Ici.2 (hqL.trans h1).le) (M.claim_9_firstBest_order.1.trans_lt h1)
  have hf : M.SafeFeasible ⟨M.WL q0, q0, M.WH M.qH, M.qH⟩ := by
    refine ⟨⟨(hqL.trans h1).le, M.qH_spec.1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp [moneyL]
    · simp [moneyH]
  have hbound : ∀ K, M.SafeFeasible K → M.value K ≤ M.ν * M.WL q0 + (1 - M.ν) * M.WH M.qH ∧
      (M.ν * M.WL q0 + (1 - M.ν) * M.WH M.qH ≤ M.value K →
        K = ⟨M.WL q0, q0, M.WH M.qH, M.qH⟩) := by
    rintro ⟨VL, q, VH, y⟩ ⟨⟨hq, hy⟩, ⟨-, h5⟩, h6, h8⟩
    simp only [moneyL, moneyH] at hq hy h5 h6 h8
    have hWy := M.qH_spec.2 y hy
    have hVH : VH ≤ M.WH M.qH := by linarith
    have hVL : VL ≤ M.WL q0 ∧ (M.WL q0 ≤ VL → q = q0) := by
      rcases lt_trichotomy q q0 with h | h | h
      · have := M.Φ_strictMonoOn (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hqL.trans h1).le) h
        exact ⟨by linarith, fun h' => by linarith⟩
      · subst h; exact ⟨by linarith, fun _ => rfl⟩
      · have := M.WL_concave.lt_of_max_lt M.qL_spec h1.le h
        exact ⟨by linarith, fun h' => by linarith⟩
    simp only [value]
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hVL.1 hν.le,
      mul_le_mul_of_nonneg_left hVH hν'.le], fun h9 => ?_⟩
    have e1 : M.WL q0 ≤ VL := by
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hν, mul_le_mul_of_nonneg_left hVH hν'.le]
    have e2 : M.WH M.qH ≤ VH := by
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hν', mul_le_mul_of_nonneg_left hVL.1 hν.le]
    have e3 := hVL.2 e1
    have e4 : y = M.qH := by
      by_contra hne
      linarith [M.WH_concave.max_strict M.qH_spec hy hne]
    rw [e3, e4, le_antisymm hVL.1 e1, le_antisymm hVH e2]
  refine ⟨q0, h1, h2.symm, fun K => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact (hbound K h.1).2 (h.2 _ hf)
  · rintro rfl
    exact ⟨hf, fun K' hK' => (hbound K' hK').1⟩
  · have e1 : M.WL q0 = M.SL q0 - M.θL * q0 := rfl
    have e2 : M.WH M.qH + M.Φ M.qH = M.SL M.qH - M.θH * M.qH := by simp only [WH, Φ]; ring
    linarith

/-! ### Remark 1: the signalling game -/

/-- The price per unit asked by a competitive market that believes that the cost is low with
probability `b`. -/
def marketPrice (b : ℝ) : ℝ := b * M.θL + (1 - b) * M.θH

/-- A belief of the market after each capacity. -/
def IsBelief (β : ℝ → ℝ) : Prop := ∀ q, 0 ≤ β q ∧ β q ≤ 1

/-- **Separating equilibrium** of the game of Remark 1 (Laffont-Martimort, p. 333): the informed
buyer chooses a capacity `q ≥ 0`, and a competitive market supplies it at zero expected profit given
its belief `β q`. The two states lead to different capacities, each optimal given the market's
prices, and the beliefs are correct after both. -/
structure SeparatingEq (β : ℝ → ℝ) (x y : ℝ) : Prop where
  belief : IsBelief β
  ne : x ≠ y
  nonneg : 0 ≤ x ∧ 0 ≤ y
  bayes : β x = 1 ∧ β y = 0
  bestL : ∀ q, 0 ≤ q → M.SL q - M.marketPrice (β q) * q ≤ M.SL x - M.marketPrice (β x) * x
  bestH : ∀ q, 0 ≤ q → M.SH q - M.marketPrice (β q) * q ≤ M.SH y - M.marketPrice (β y) * y

/-- **Pooling equilibrium** of the same game: both states lead to the capacity `x`, after which the
market keeps its prior. -/
structure PoolingEq (β : ℝ → ℝ) (x : ℝ) : Prop where
  belief : IsBelief β
  nonneg : 0 ≤ x
  bayes : β x = M.ν
  bestL : ∀ q, 0 ≤ q → M.SL q - M.marketPrice (β q) * q ≤ M.SL x - M.marketPrice (β x) * x
  bestH : ∀ q, 0 ≤ q → M.SH q - M.marketPrice (β q) * q ≤ M.SH x - M.marketPrice (β x) * x

theorem marketPrice_one : M.marketPrice 1 = M.θL := by simp [marketPrice]

theorem marketPrice_zero : M.marketPrice 0 = M.θH := by simp [marketPrice]

theorem marketPrice_mem {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    M.θL ≤ M.marketPrice b ∧ M.marketPrice b ≤ M.θH := by
  have := M.θ_lt
  unfold marketPrice
  constructor <;> nlinarith

/-- **Separating equilibria involve over-investment** (Laffont-Martimort, p. 333). Under (9.7) let
`q₀` be the output of (9.20). In every separating equilibrium the capacity in state `θH` is the
first-best one and the capacity in state `θL` is at least `q₀`, above the first best. -/
theorem claim_9_separating (h7 : M.FirstBestFails) {β : ℝ → ℝ} {x y : ℝ}
    (h : M.SeparatingEq β x y) : y = M.qH ∧ M.qL < x ∧ M.mimic x ≤ M.WH M.qH ∧
      ∀ q0, M.qL < q0 → M.mimic q0 = M.WH M.qH → q0 ≤ x := by
  obtain ⟨hb, hne, ⟨hx, hy⟩, ⟨b1, b0⟩, hL, hH⟩ := h
  rw [b1, M.marketPrice_one] at hL
  rw [b0, M.marketPrice_zero] at hH
  have hyq : y = M.qH := by
    by_contra hne'
    have h1 := M.WH_concave.max_strict M.qH_spec hy hne'
    have h2 := hH M.qH M.qH_spec.1
    have h3 := mul_le_mul_of_nonneg_right (M.marketPrice_mem (hb M.qH).1 (hb M.qH).2).2
      M.qH_spec.1
    simp only [WH] at h1
    linarith
  have h1 : M.mimic x ≤ M.WH M.qH := by
    have h2 := hH x hx
    rw [b1, M.marketPrice_one, hyq] at h2
    exact h2
  have h2 : M.WH M.qH + M.Φ M.qH ≤ M.WL x := by
    have h3 := hL y hy
    rw [b0, M.marketPrice_zero, hyq] at h3
    have e1 : M.WH M.qH + M.Φ M.qH = M.SL M.qH - M.θH * M.qH := by simp only [WH, Φ]; ring
    have e2 : M.WL x = M.SL x - M.θL * x := rfl
    linarith
  have h3 : M.qH < x := by
    have h4 : M.Φ M.qH ≤ M.Φ x := by rw [M.mimic_eq] at h1; linarith
    have h5 := (M.Φ_strictMonoOn.le_iff_le (Set.mem_Ici.2 M.qH_spec.1) (Set.mem_Ici.2 hx)).1 h4
    exact lt_of_le_of_ne h5 fun e => hne (by rw [← e, hyq])
  have h4 : M.qL < x := by
    by_contra hc
    push Not at hc
    -- on `[q̄*, q̲*]` the mimicking surplus exceeds `W̄*`
    have hqL := h7.qL_pos
    have h7' : M.WH M.qH < M.mimic M.qL := h7
    have hx0 : 0 < x := M.qH_spec.1.trans_lt h3
    have h5 : M.WH M.qH ≤ M.mimic M.qH := by
      rw [M.mimic_eq']
      have := mul_nonneg (sub_pos.2 M.θ_lt).le M.qH_spec.1
      linarith
    have h6 := M.mimic_concave.strictConcaveOn
    have hlt := M.qL_spec.1
    rcases hc.eq_or_lt with e | e
    · rw [e] at h1; linarith
    · have h8 := h6.lt_on_openSegment (Set.mem_Ici.2 M.qH_spec.1) (Set.mem_Ici.2 hqL.le)
        (h3.trans e).ne (z := x) (by rw [openSegment_eq_Ioo (h3.trans e)]; exact ⟨h3, e⟩)
      rcases min_lt_iff.1 (lt_of_lt_of_le h8 h1) with h9 | h9 <;> linarith
  refine ⟨hyq, h4, h1, fun q0 hq0 hv => ?_⟩
  by_contra hc
  push Not at hc
  have := (M.footnote_9_4 h7.qL_pos h4.le hc).2
  linarith

/-- **The least-cost separating allocation is an equilibrium** (Laffont-Martimort, p. 333): the
capacities `q₀` of (9.20) and `q̄*`, with the market believing that the cost is high after every
other capacity. It is the outcome of the optimal ex ante contract with an infinitely risk-averse
agent (`claim_9_infinite_risk_aversion`), and by `claim_9_separating` it has the least distortion
of all separating equilibria. -/
theorem claim_9_least_cost (h7 : M.FirstBestFails) {q0 : ℝ} (hq0 : M.qL < q0)
    (hv : M.mimic q0 = M.WH M.qH) :
    M.SeparatingEq (fun q => open Classical in if q = q0 then 1 else 0) q0 M.qH := by
  have hlt : M.qH < q0 := M.claim_9_firstBest_order.1.trans_lt hq0
  have h0 : 0 < q0 := h7.qL_pos.trans hq0
  have hWL : M.WL q0 = M.WH M.qH + M.Φ q0 := by rw [← hv, M.mimic_eq]; ring
  refine ⟨fun q => ?_, hlt.ne', ⟨h0.le, M.qH_spec.1⟩, ⟨by simp, by simp [hlt.ne]⟩, ?_, ?_⟩
  · split_ifs <;> norm_num
  · intro q hq
    simp only [↓reduceIte, M.marketPrice_one]
    split_ifs with h
    · rw [h, M.marketPrice_one]
    · rw [M.marketPrice_zero]
      have e1 : M.SL q - M.θH * q = M.WH q + M.Φ q := by simp only [WH, Φ]; ring
      have e2 : M.WL q0 = M.SL q0 - M.θL * q0 := rfl
      rcases lt_or_ge q q0 with h1 | h1
      · have h2 := M.Φ_strictMonoOn (Set.mem_Ici.2 hq) (Set.mem_Ici.2 h0.le) h1
        have h3 := M.qH_spec.2 q hq
        linarith
      · have h2 : M.WL q ≤ M.WL q0 := by
          rcases h1.eq_or_lt with e | e
          · rw [e]
          · exact (M.WL_concave.lt_of_max_lt M.qL_spec hq0.le e).le
        have h3 : M.SL q - M.θH * q ≤ M.WL q := by
          simp only [WL]; nlinarith [M.θ_lt]
        linarith
  · intro q hq
    simp only [hlt.ne, ↓reduceIte, M.marketPrice_zero]
    split_ifs with h
    · rw [h, M.marketPrice_one]; exact hv.le
    · rw [M.marketPrice_zero]; exact M.qH_spec.2 q hq

/-- **The intuitive criterion** of Cho and Kreps for this game: an equilibrium with the payoffs
`vL`, `vH` fails it if some capacity would give the state `θH` less than `vH` even at the most
favourable belief, while it would give the state `θL` more than `vL` at the belief `1`. -/
def FailsIntuitive (vL vH : ℝ) : Prop :=
  ∃ q, 0 ≤ q ∧ M.SH q - M.θL * q < vH ∧ vL < M.SL q - M.θL * q

/-- **The intuitive criterion selects the least-cost separating equilibrium** (Laffont-Martimort,
p. 333). Under (9.7): the least-cost separating equilibrium survives, every other separating
equilibrium fails, and every pooling equilibrium fails. -/
theorem claim_9_intuitive_criterion (h7 : M.FirstBestFails) {q0 : ℝ} (hq0 : M.qL < q0)
    (hv : M.mimic q0 = M.WH M.qH) :
    ¬ M.FailsIntuitive (M.WL q0) (M.WH M.qH) ∧
    (∀ β x y, M.SeparatingEq β x y → x ≠ q0 → M.FailsIntuitive (M.WL x) (M.WH y)) ∧
    ∀ β x, M.PoolingEq β x →
      M.FailsIntuitive (M.SL x - M.marketPrice M.ν * x) (M.SH x - M.marketPrice M.ν * x) := by
  have hqL := h7.qL_pos
  have h0 : 0 < q0 := hqL.trans hq0
  have hWL : M.WL q0 = M.WH M.qH + M.Φ q0 := by rw [← hv, M.mimic_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, hq, h1, h2⟩
    have h1' : M.mimic q < M.WH M.qH := h1
    have h2' : M.WL q0 < M.WL q := h2
    rcases le_or_gt q q0 with h | h
    · have := M.Φ_strictMonoOn.monotoneOn (Set.mem_Ici.2 hq) (Set.mem_Ici.2 h0.le) h
      rw [M.mimic_eq] at h1'
      linarith
    · linarith [M.WL_concave.lt_of_max_lt M.qL_spec hq0.le h]
  · intro β x y h hne
    obtain ⟨h1, h2, h3, h4⟩ := M.claim_9_separating h7 h
    have h5 : q0 < x := lt_of_le_of_ne (h4 q0 hq0 hv) (Ne.symm hne)
    refine ⟨(q0 + x) / 2, by linarith, ?_, ?_⟩
    · have := (M.footnote_9_4 hqL hq0.le (by linarith : q0 < (q0 + x) / 2)).2
      rw [h1, ← hv]
      exact this
    · exact M.WL_concave.lt_of_max_lt M.qL_spec (by linarith) (by linarith)
  · intro β x h
    have hx := h.nonneg
    have hp : M.θL < M.marketPrice M.ν := by
      unfold marketPrice
      nlinarith [M.θ_lt, M.one_sub_ν_pos]
    -- a capacity above `x` at which the state `θH` is indifferent
    obtain ⟨z, hz0, hzx, hz⟩ : ∃ z, 0 < z ∧ x ≤ z ∧
        M.SH x - M.marketPrice M.ν * x < M.mimic z := by
      rcases hx.eq_or_lt with e | e
      · refine ⟨M.qL, hqL, e ▸ hqL.le, ?_⟩
        have h7' : M.WH M.qH < M.mimic M.qL := h7
        have := M.qH_spec.2 0 le_rfl
        rw [← e]
        simp only [WH, mul_zero, sub_zero] at this h7' ⊢
        linarith
      · refine ⟨x, e, le_rfl, ?_⟩
        simp only [mimic]
        nlinarith
    obtain ⟨b, hb, hb'⟩ := M.attainH
    -- the mimicking surplus tends to minus infinity: go below the pooling payoff
    set c := M.SH x - M.marketPrice M.ν * x with hc
    set m := max z b with hm
    have hm0 : 0 < m := hz0.trans_le (le_max_left _ _)
    have hg : M.SH' m - M.θL < 0 := by
      rcases (le_max_right z b).eq_or_lt with e | e
      · rw [hm, ← e]; linarith
      · linarith [M.concaveH.anti hb hm0 e]
    set g := M.SH' m - M.θL
    set r := m + (|M.mimic m| + |c| + 1) / (-g) with hr
    have hrm : m ≤ r := by
      have : 0 ≤ (|M.mimic m| + |c| + 1) / (-g) := div_nonneg (by positivity) (by linarith)
      linarith
    have hrv : M.mimic r < c := by
      have h1 := M.mimic_concave.le_tangent hm0 (hm0.le.trans hrm) (x := r)
      have h2 : g * (r - m) = -(|M.mimic m| + |c| + 1) := by
        rw [hr]
        have : g ≠ 0 := by linarith
        field_simp
        ring
      linarith [le_abs_self (M.mimic m), neg_abs_le c]
    have hzr : z ≤ r := (le_max_left _ _).trans hrm
    obtain ⟨q, hq, hqv⟩ := intermediate_value_Icc' hzr
      (M.mimic_concave.cont.mono fun s hs => Set.mem_Ici.2 (hz0.le.trans hs.1)) ⟨hrv.le, hz.le⟩
    have hqv' : M.mimic q = c := hqv
    have hzq : z < q := by
      rcases hq.1.eq_or_lt with e | e
      · rw [← e] at hqv'; linarith
      · exact e
    have hxq : x < q := hzx.trans_lt hzq
    have hΦ := M.Φ_strictMonoOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (hx.trans hxq.le)) hxq
    -- move a little beyond the point of indifference
    have hq00 : 0 < q := hx.trans_lt hxq
    have hgain : M.SL x - M.marketPrice M.ν * x < M.WL q := by
      have e1 : M.WL q = M.mimic q + M.Φ q := by rw [M.mimic_eq]; ring
      have e2 : M.SL x - M.marketPrice M.ν * x = c + M.Φ x := by simp only [hc, Φ]; ring
      linarith
    have hdec : ∀ s, q < s → M.mimic s < c := by
      intro s hs
      by_contra hcon
      push Not at hcon
      have h1 := M.mimic_concave.strictConcaveOn.lt_on_openSegment (Set.mem_Ici.2 hz0.le)
        (Set.mem_Ici.2 (hq00.le.trans hs.le)) (hzq.trans hs).ne (z := q)
        (by rw [openSegment_eq_Ioo (hzq.trans hs)]; exact ⟨hzq, hs⟩)
      rcases min_lt_iff.1 h1 with h2 | h2 <;> linarith
    have hcont : ContinuousAt M.WL q := (M.WL_concave.deriv q hq00).continuousAt
    have hev := (hcont.eventually (lt_mem_nhds hgain)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi q))
    obtain ⟨s, hs1, hs2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨s, hq00.le.trans (Set.mem_Ioi.1 hs2).le, hdec s hs2, hs1⟩

/-- **Pooling equilibria** (Laffont-Martimort, p. 333): the capacity `x` can be a pooling
equilibrium iff in neither state the principal prefers his best capacity at the price `θH`. The book
says that the game has pooling equilibria; that depends on the parameters. -/
theorem claim_9_pooling_iff {x : ℝ} (hx : 0 ≤ x) : (∃ β, M.PoolingEq β x) ↔
    (∀ q, 0 ≤ q → q ≠ x → M.SL q - M.θH * q ≤ M.SL x - M.marketPrice M.ν * x) ∧
      ∀ q, 0 ≤ q → q ≠ x → M.SH q - M.θH * q ≤ M.SH x - M.marketPrice M.ν * x := by
  constructor
  · rintro ⟨β, hb, -, h1, hL, hH⟩
    rw [h1] at hL hH
    refine ⟨fun q hq _ => ?_, fun q hq _ => ?_⟩
    · have := mul_le_mul_of_nonneg_right (M.marketPrice_mem (hb q).1 (hb q).2).2 hq
      linarith [hL q hq]
    · have := mul_le_mul_of_nonneg_right (M.marketPrice_mem (hb q).1 (hb q).2).2 hq
      linarith [hH q hq]
  · rintro ⟨hL, hH⟩
    refine ⟨fun q => open Classical in if q = x then M.ν else 0,
      fun q => ?_, hx, by simp, fun q hq => ?_, fun q hq => ?_⟩
    · split_ifs
      · exact ⟨M.ν_pos.le, M.ν_lt.le⟩
      · norm_num
    · simp only [↓reduceIte]
      split_ifs with h
      · rw [h]
      · rw [M.marketPrice_zero]; exact hL q hq h
    · simp only [↓reduceIte]
      split_ifs with h
      · rw [h]
      · rw [M.marketPrice_zero]; exact hH q hq h

/-- A pooling equilibrium exists together with (9.7): surpluses `6√q` and `4√q`, costs `1` and `2`,
equal probabilities, and the capacity `1`. -/
theorem poolingEq_instance : ∃ M : InformedModel, M.FirstBestFails ∧ ∃ β, M.PoolingEq β 1 := by
  refine ⟨sqrtInformed 3 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (sqrtInformed_values _ _ _ _).2.2.2 (by norm_num),
    (claim_9_pooling_iff _ (by norm_num)).2 ⟨fun q hq _ => ?_, fun q hq _ => ?_⟩⟩
  · simp only [sqrtInformed, marketPrice, Real.sqrt_one]
    nlinarith [Real.sq_sqrt hq, sq_nonneg (√q - 3 / 2)]
  · simp only [sqrtInformed, marketPrice, Real.sqrt_one]
    nlinarith [Real.sq_sqrt hq, sq_nonneg (√q - 1)]

end InformedModel

/-- **Remark 2, private values** (Laffont-Martimort, p. 333). Let the agent's cost be `c q` in both
states, and let `q₁`, `q₂` maximise the surpluses `S₁(q) - c q` and `S₂(q) - c q` of the two states.
Then the menu `(c q₁, q₁)`, `(c q₂, q₂)` satisfies both incentive constraints of the principal and
leaves the agent zero in each state. No contract that a (weakly) risk-averse agent accepts gives the
principal more. So the principal's private information costs nothing: inefficiency needs an
informational externality. No property of the surplus functions is used. -/
theorem claim_9_private_values {S1 S2 : ℝ → ℝ} {c ν q1 q2 : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hq1 : OutputMax (fun x => S1 x - c * x) q1) (hq2 : OutputMax (fun x => S2 x - c * x) q2) :
    (S1 q1 - c * q1 ≥ S1 q2 - c * q2 ∧ S2 q2 - c * q2 ≥ S2 q1 - c * q1) ∧
      (∀ x1 x2 t1 t2, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ ν * (t1 - c * x1) + (1 - ν) * (t2 - c * x2) →
        ν * (S1 x1 - t1) + (1 - ν) * (S2 x2 - t2) ≤
          ν * (S1 q1 - c * q1) + (1 - ν) * (S2 q2 - c * q2)) ∧
      ∀ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u → StrictMono u → u 0 = 0 → ∀ a b : ℝ,
        0 ≤ ν * u a + (1 - ν) * u b → 0 ≤ ν * a + (1 - ν) * b := by
  refine ⟨⟨hq1.2 q2 hq2.1, hq2.2 q1 hq1.1⟩, fun x1 x2 t1 t2 hx1 hx2 hp => ?_,
    fun u hc hm hz a b hp => ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left (hq1.2 x1 hx1) h0.le
    have h3 := mul_le_mul_of_nonneg_left (hq2.2 x2 hx2) (sub_pos.2 h1).le
    simp only at h2 h3
    nlinarith
  · have h2 := hc.2 (Set.mem_univ a) (Set.mem_univ b) h0.le (sub_pos.2 h1).le (by ring)
    simp only [smul_eq_mul] at h2
    rw [← hm.le_iff_le, hz]
    exact hp.trans h2

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limits to enforcement: the optimal enforcement-proof contract (Section 9.3)

Laffont and Martimort, pp. 334-337. The model of Chapter 2 with a risk-neutral agent and ex ante
contracting. The high-cost agent may refuse to execute the contract. The court then enforces it with
probability `p`, at the cost `c(p)`, and imposes a penalty `P` of at most the agent's assets `l`.

* `EnforcementCost`, `EnforcementModel`, `EnforcedContract`, `EnforcementModel.Feasible`: the
  program (P) of p. 335 with all constraints, including the one the book drops.
* `EnforcementModel.equation_9_21`: the loss without any enforcement.
* `EnforcementModel.enforced_bound`: the best contract for a given `p`, in all regimes.
* `EnforcementModel.exists_optimal`, `EnforcementModel.optimal_properties`: an optimal contract
  exists, and at every optimum `p > 0`, `P = l`, the rent of the high-cost agent is negative and the
  principal does strictly better than with self-enforcing contracts.
* `EnforcementModel.equation_9_28_30`: the regime (9.28), with (9.29) and (9.30).

The loss (9.31) and the comparison of regimes are in `EnforcementRegimes`.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- **The cost of enforcement** (Laffont-Martimort, p. 335), on `0 ≤ p < 1`: `c(0) = 0`, `c' > 0`
strictly increasing, `c'(0) = 0` and `c'(1) = +∞`. -/
structure EnforcementCost (c c' : ℝ → ℝ) : Prop where
  zero : c 0 = 0
  cont : ContinuousOn c (Set.Ico 0 1)
  deriv : ∀ p, 0 < p → p < 1 → HasDerivAt c (c' p) p
  pos : ∀ p, 0 < p → p < 1 → 0 < c' p
  convex : StrictMonoOn c' (Set.Ioo 0 1)
  inadaZero : Filter.Tendsto c' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  inadaOne : Filter.Tendsto c' (nhdsWithin 1 (Set.Iio 1)) Filter.atTop

/-- The model of Section 9.3: the model of Chapter 2, a cost of enforcement and the agent's assets
`l`. -/
structure EnforcementModel where
  /-- The adverse selection model. -/
  base : BasicModel
  /-- The cost of enforcement. -/
  c : ℝ → ℝ
  /-- The marginal cost of enforcement. -/
  c' : ℝ → ℝ
  /-- The agent's assets. -/
  l : ℝ
  cost : EnforcementCost c c'
  l_pos : 0 < l

/-- A contract in rents and outputs with a probability of enforcement and a penalty. -/
structure EnforcedContract where
  /-- The rent of the low-cost agent. -/
  Ue : ℝ
  /-- The output of the low-cost agent. -/
  qe : ℝ
  /-- The rent of the high-cost agent. -/
  Ui : ℝ
  /-- The output of the high-cost agent. -/
  qi : ℝ
  /-- The probability of enforcement. -/
  p : ℝ
  /-- The penalty. -/
  P : ℝ

namespace EnforcementCost

variable {c c' : ℝ → ℝ}

theorem strictMonoOn (h : EnforcementCost c c') : StrictMonoOn c (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) h.cont fun x hx => ?_
  rw [interior_Ico] at hx
  rw [(h.deriv x hx.1 hx.2).deriv]
  exact h.pos x hx.1 hx.2

/-- Enforcement is cheap at first: `c(p) < k p` for small `p > 0`, whatever `k > 0`. -/
theorem small (h : EnforcementCost c c') {k : ℝ} (hk : 0 < k) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), c p < k * p := by
  have h1 := h.inadaZero.eventually (gt_mem_nhds hk)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, hball⟩ := h1
  have h2 : Set.Ioo (0 : ℝ) (min ε 1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (lt_min hε one_pos)
  filter_upwards [h2] with p hp
  have hp1 : p < 1 := hp.2.trans_le (min_le_right _ _)
  obtain ⟨x, hx, hxd⟩ := exists_hasDerivAt_eq_slope c c' hp.1
    (h.cont.mono fun y hy => ⟨hy.1, hy.2.trans_lt hp1⟩)
    (fun y hy => h.deriv y hy.1 (hy.2.trans hp1))
  have h3 := hball (y := x) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2.trans (hp.2.trans_le (min_le_left _ _))) hx.1
  rw [hxd, h.zero, sub_zero, sub_zero, div_lt_iff₀ hp.1] at h3
  exact h3

end EnforcementCost

namespace EnforcementModel

variable (E : EnforcementModel)

/-- The relaxation `p l / (1 - p)` of the high-cost agent's participation constraint. -/
noncomputable def relief (p : ℝ) : ℝ := p * E.l / (1 - p)

/-- **The program (P)** (Laffont-Martimort, p. 335): the enforcement constraint (9.23), the bound
(9.25) on the penalty, the incentive constraint (9.26), the participation constraint (9.27), and the
incentive constraint of the high-cost agent, which the book drops (footnote 9). -/
structure Feasible (K : EnforcedContract) : Prop where
  qe_nonneg : 0 ≤ K.qe
  qi_nonneg : 0 ≤ K.qi
  p_mem : 0 ≤ K.p ∧ K.p < 1
  equation_9_23 : K.Ui ≥ -(K.p * K.P / (1 - K.p))
  equation_9_25 : K.P ≤ E.l
  equation_9_26 : K.Ue ≥ K.Ui + E.base.Δθ * K.qi
  incentive_high : K.Ui ≥ K.Ue - E.base.Δθ * K.qe
  equation_9_27 : 0 ≤ E.base.ν * K.Ue + (1 - E.base.ν) * K.Ui

/-- The surplus at the low cost. -/
def WL (q : ℝ) : ℝ := E.base.S q - E.base.θL * q

/-- The surplus at the high cost. -/
def WH (q : ℝ) : ℝ := E.base.S q - E.base.θH * q

/-- The principal's payoff (Laffont-Martimort, p. 335). -/
def payoff (K : EnforcedContract) : ℝ :=
  E.base.ν * (E.WL K.qe - K.Ue) + (1 - E.base.ν) * (E.WH K.qi - K.Ui - E.c K.p)

/-- An optimal enforcement-proof contract. -/
def Optimal (K : EnforcedContract) : Prop := IsBest E.Feasible E.payoff K

/-- The value of the optimal self-enforcing contract, that is, of the second-best contract of
Chapter 2. -/
noncomputable def selfValue : ℝ := E.base.payoff E.base.sbMenu

/-- **(9.22)-(9.23)** (Laffont-Martimort, p. 335). For `p < 1` the high-cost agent complies iff his
rent is at least `-pP/(1-p)`. -/
theorem equation_9_22_23 {U p P : ℝ} (hp : p < 1) :
    U ≥ p * (U - P) ↔ U ≥ -(p * P / (1 - p)) := by
  have h1 : 0 < 1 - p := by linarith
  rw [ge_iff_le, ge_iff_le, ← neg_div, div_le_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- **Footnote 8** (Laffont-Martimort, p. 335): the low-cost agent never wants to renege, since his
rent is nonnegative, and positive if the high-cost agent produces. -/
theorem footnote_9_8 {K : EnforcedContract} (h : E.Feasible K) :
    0 ≤ K.Ue ∧ (0 < K.qi → 0 < K.Ue) := by
  have h1 := h.equation_9_26
  have h2 := h.equation_9_27
  have h3 := mul_nonneg E.base.Δθ_pos.le h.qi_nonneg
  have hν := E.base.ν_pos
  have hν' := E.base.one_sub_ν_pos
  constructor
  · nlinarith
  · intro hq
    have := mul_pos E.base.Δθ_pos hq
    nlinarith

theorem selfValue_eq : E.selfValue = E.base.ν * E.WL E.base.qL +
    ((1 - E.base.ν) * E.WH E.base.qSB - E.base.ν * E.base.Δθ * E.base.qSB) := by
  simp only [selfValue, BasicModel.payoff, Menu.payoff, BasicModel.sbMenu, WL, WH]
  ring

theorem firstBestValue_eq : E.base.firstBestValue =
    E.base.ν * E.WL E.base.qL + (1 - E.base.ν) * E.WH E.base.qH := rfl

theorem WH_concave : ConcaveFn E.WH fun q => E.base.S' q - E.base.θH := E.base.surplus.net _

/-- The virtual surplus of the high-cost agent is maximal at the second-best output. -/
theorem virtual_max {q : ℝ} (hq : 0 ≤ q) :
    (1 - E.base.ν) * E.WH q - E.base.ν * E.base.Δθ * q ≤
        (1 - E.base.ν) * E.WH E.base.qSB - E.base.ν * E.base.Δθ * E.base.qSB ∧
      (q ≠ E.base.qSB → (1 - E.base.ν) * E.WH q - E.base.ν * E.base.Δθ * q <
        (1 - E.base.ν) * E.WH E.base.qSB - E.base.ν * E.base.Δθ * E.base.qSB) := by
  have e : ∀ x, (1 - E.base.ν) * E.WH x - E.base.ν * E.base.Δθ * x =
      (1 - E.base.ν) * (E.base.S x - E.base.cV * x) := by
    intro x
    have := E.base.one_sub_ν_pos.ne'
    simp only [WH, BasicModel.cV]
    field_simp
    ring
  have hc := E.base.surplus.net E.base.cV
  rw [e, e]
  exact ⟨mul_le_mul_of_nonneg_left (E.base.qSB_spec.2 q hq) E.base.one_sub_ν_pos.le,
    fun hne => mul_lt_mul_of_pos_left (hc.max_strict E.base.qSB_spec hq hne)
      E.base.one_sub_ν_pos⟩

/-- **Self-enforcing contracts** (Laffont-Martimort, p. 334). If the principal can enforce no
negative payoff, both ex post participation constraints must hold; with them the ex ante constraint
is redundant, the feasible menus are those of Chapter 2, and the optimal self-enforcing contract is
the second-best contract. The first-best contract with a binding ex ante constraint gives the
high-cost agent `-ν Δθ q̄* < 0`. -/
theorem claim_9_self_enforcing :
    (∀ m : Menu ℝ, (E.base.ExAnteFeasible (exAnte E.base.ν 0) m ∧ 0 ≤ m.te - E.base.θL * m.qe ∧
        0 ≤ m.ti - E.base.θH * m.qi) ↔ E.base.IncentiveFeasible m) ∧
      (∀ m, E.base.Optimal m ↔ m = E.base.sbMenu) ∧
      (0 < E.base.qH → -(E.base.ν * (E.base.Δθ * E.base.qH)) < 0) := by
  refine ⟨fun m => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.1, h1.2.1, h2, h3⟩, fun h => ?_⟩,
    fun m => E.base.proposition_2_1_optimal_iff, fun h => ?_⟩
  · refine ⟨⟨h.1, h.2.1, ?_⟩, h.2.2.1, h.2.2.2⟩
    exact add_nonneg (mul_nonneg E.base.ν_pos.le h.2.2.1)
      (mul_nonneg E.base.one_sub_ν_pos.le h.2.2.2)
  · have := mul_pos E.base.ν_pos (mul_pos E.base.Δθ_pos h)
    linarith

/-- **(9.21)** (Laffont-Martimort, p. 334): the loss from the absence of enforcement is the sum of a
rent loss and an efficiency loss; it is positive when `q̄* > 0`. -/
theorem equation_9_21 : E.base.firstBestValue - E.selfValue =
      E.base.ν * E.base.Δθ * E.base.qSB +
        (1 - E.base.ν) * (E.WH E.base.qH - E.WH E.base.qSB) ∧
    0 ≤ E.WH E.base.qH - E.WH E.base.qSB ∧
    (0 < E.base.qH → 0 < E.base.firstBestValue - E.selfValue) := by
  have h1 : E.WH E.base.qSB ≤ E.WH E.base.qH := E.base.qH_spec.2 _ E.base.qSB_spec.1
  have h0 : E.base.firstBestValue - E.selfValue = E.base.ν * E.base.Δθ * E.base.qSB +
      (1 - E.base.ν) * (E.WH E.base.qH - E.WH E.base.qSB) := by
    rw [E.selfValue_eq, E.firstBestValue_eq]; ring
  refine ⟨h0, by linarith, fun h => ?_⟩
  rw [h0]
  have h2 := mul_nonneg (mul_pos E.base.ν_pos E.base.Δθ_pos).le E.base.qSB_spec.1
  have h3 : E.WH E.base.qSB < E.WH E.base.qH :=
    E.WH_concave.max_strict E.base.qH_spec E.base.qSB_spec.1 (E.base.claim_2_downward.2 h).ne
  have := mul_pos E.base.one_sub_ν_pos (sub_pos.2 h3)
  linarith

/-! ### The best contract for a given probability of enforcement -/

/-- The objective in the output of the high-cost agent when the participation constraint is relaxed
by `x`: the expected rent is `max 0 (ν Δθ q - x)`. -/
noncomputable def relaxedGain (x q : ℝ) : ℝ :=
  (1 - E.base.ν) * E.WH q - max 0 (E.base.ν * E.base.Δθ * q - x)

/-- The best output of the high-cost agent: `x / (ν Δθ)` moved into `[q̄^SB, q̄*]`. -/
noncomputable def bestOutput (x : ℝ) : ℝ :=
  max E.base.qSB (min (x / (E.base.ν * E.base.Δθ)) E.base.qH)

theorem rate_pos : 0 < E.base.ν * E.base.Δθ := mul_pos E.base.ν_pos E.base.Δθ_pos

theorem bestOutput_mem (x : ℝ) :
    E.base.qSB ≤ E.bestOutput x ∧ E.bestOutput x ≤ E.base.qH :=
  ⟨le_max_left _ _, max_le E.base.claim_2_downward.1 (min_le_right _ _)⟩

/-- `bestOutput x` is the only maximiser of `relaxedGain x` over nonnegative outputs. -/
theorem relaxedGain_max (x : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    E.relaxedGain x q ≤ E.relaxedGain x (E.bestOutput x) ∧
      (q ≠ E.bestOutput x → E.relaxedGain x q < E.relaxedGain x (E.bestOutput x)) := by
  have hk := E.rate_pos
  have hν' := E.base.one_sub_ν_pos
  set k := E.base.ν * E.base.Δθ with hkdef
  set z := x / k with hz
  have hkz : k * z = x := by rw [hz]; field_simp
  have hSH := E.base.claim_2_downward.1
  have hup : ∀ y, E.relaxedGain x y ≤ (1 - E.base.ν) * E.WH y ∧
      E.relaxedGain x y ≤ (1 - E.base.ν) * E.WH y - k * y + x := by
    intro y
    unfold relaxedGain
    constructor
    · linarith [le_max_left 0 (k * y - x)]
    · linarith [le_max_right 0 (k * y - x)]
  rcases le_or_gt z E.base.qSB with h1 | h1
  · have hb : E.bestOutput x = E.base.qSB := max_eq_left ((min_le_left _ _).trans h1)
    have hv : E.relaxedGain x E.base.qSB =
        (1 - E.base.ν) * E.WH E.base.qSB - k * E.base.qSB + x := by
      unfold relaxedGain
      rw [max_eq_right (by nlinarith)]; ring
    rw [hb, hv]
    exact ⟨by linarith [(hup q).2, (E.virtual_max hq).1],
      fun hne => by linarith [(hup q).2, (E.virtual_max hq).2 hne]⟩
  rcases le_or_gt E.base.qH z with h2 | h2
  · have hb : E.bestOutput x = E.base.qH := by
      unfold bestOutput; rw [min_eq_right h2]; exact max_eq_right hSH
    have hv : E.relaxedGain x E.base.qH = (1 - E.base.ν) * E.WH E.base.qH := by
      unfold relaxedGain
      rw [max_eq_left (by nlinarith)]; ring
    rw [hb, hv]
    refine ⟨(hup q).1.trans (mul_le_mul_of_nonneg_left (E.base.qH_spec.2 q hq) hν'.le),
      fun hne => (hup q).1.trans_lt (mul_lt_mul_of_pos_left
        (E.WH_concave.max_strict E.base.qH_spec hq hne) hν')⟩
  · have hb : E.bestOutput x = z := by
      unfold bestOutput; rw [min_eq_left h2.le]; exact max_eq_right h1.le
    have hv : E.relaxedGain x z = (1 - E.base.ν) * E.WH z := by
      unfold relaxedGain
      rw [max_eq_left (by linarith)]; ring
    rw [hb, hv]
    have hlt : q ≠ z → E.relaxedGain x q < (1 - E.base.ν) * E.WH z := by
      intro hne
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact (hup q).1.trans_lt (mul_lt_mul_of_pos_left
          (E.WH_concave.lt_of_lt_max E.base.qH_spec hq h3 h2.le) hν')
      · have hc := E.base.surplus.net E.base.cV
        have h4 := hc.lt_of_max_lt E.base.qSB_spec h1.le h3
        have e : ∀ y, (1 - E.base.ν) * E.WH y - k * y =
            (1 - E.base.ν) * (E.base.S y - E.base.cV * y) := by
          intro y
          have := hν'.ne'
          simp only [WH, BasicModel.cV, hkdef]
          field_simp
          ring
        have h5 := mul_lt_mul_of_pos_left h4 hν'
        rw [← e, ← e] at h5
        linarith [(hup q).2]
    refine ⟨?_, hlt⟩
    by_cases hne : q = z
    · rw [hne, hv]
    · exact (hlt hne).le

theorem relief_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : 0 ≤ E.relief p :=
  div_nonneg (mul_nonneg h0 E.l_pos.le) (by linarith)

theorem relief_zero : E.relief 0 = 0 := by simp [relief]

/-- The best contract for the probability `p`, with the maximal penalty. -/
noncomputable def enforced (p : ℝ) : EnforcedContract :=
  let q := E.bestOutput (E.relief p)
  ⟨-min (E.relief p) (E.base.ν * E.base.Δθ * q) + E.base.Δθ * q, E.base.qL,
    -min (E.relief p) (E.base.ν * E.base.Δθ * q), q, p, E.l⟩

/-- The value of the program for a given `p`. -/
noncomputable def enforcedValue (p : ℝ) : ℝ :=
  E.base.ν * E.WL E.base.qL + E.relaxedGain (E.relief p) (E.bestOutput (E.relief p)) -
    (1 - E.base.ν) * E.c p

theorem enforced_feasible {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : E.Feasible (E.enforced p) := by
  have hq := E.bestOutput_mem (E.relief p)
  have hq0 : 0 ≤ E.bestOutput (E.relief p) := E.base.qSB_spec.1.trans hq.1
  refine ⟨E.base.qL_nonneg, hq0, ⟨h0, h1⟩, ?_, le_rfl, le_rfl, ?_, ?_⟩
  · exact neg_le_neg (min_le_left _ _)
  · have h2 := mul_le_mul_of_nonneg_left (hq.2.trans E.base.claim_2_firstBest_order.1)
      E.base.Δθ_pos.le
    simp only [enforced]
    linarith
  · have h2 := min_le_right (E.relief p) (E.base.ν * E.base.Δθ * E.bestOutput (E.relief p))
    simp only [enforced]
    linarith

theorem enforced_payoff (p : ℝ) : E.payoff (E.enforced p) = E.enforcedValue p := by
  have h : max 0 (E.base.ν * E.base.Δθ * E.bestOutput (E.relief p) - E.relief p) =
      E.base.ν * E.base.Δθ * E.bestOutput (E.relief p) -
        min (E.relief p) (E.base.ν * E.base.Δθ * E.bestOutput (E.relief p)) := by
    rcases le_total (E.relief p) (E.base.ν * E.base.Δθ * E.bestOutput (E.relief p)) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  simp only [payoff, enforced, enforcedValue, relaxedGain, h]
  ring

/-- **The best contract for a given `p`, in all regimes** (the book treats only (9.28)). Every
feasible contract with the probability `p` gives at most `enforcedValue p`, attained by `enforced
p`. A contract that attains it has the first-best output at the low cost, the output `bestOutput` at
the high cost and the expected rent `max 0 (ν Δθ q̄ - pl/(1-p))`. -/
theorem enforced_bound {K : EnforcedContract} (h : E.Feasible K) :
    E.payoff K ≤ E.enforcedValue K.p ∧ (E.enforcedValue K.p ≤ E.payoff K →
      K.qe = E.base.qL ∧ K.qi = E.bestOutput (E.relief K.p) ∧
        E.base.ν * K.Ue + (1 - E.base.ν) * K.Ui =
          max 0 (E.base.ν * E.base.Δθ * K.qi - E.relief K.p)) := by
  have hν := E.base.ν_pos
  have hν' := E.base.one_sub_ν_pos
  have h1p : 0 < 1 - K.p := by linarith [h.p_mem.2]
  have hUi : -E.relief K.p ≤ K.Ui := by
    refine le_trans (neg_le_neg ?_) h.equation_9_23
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.equation_9_25 h.p_mem.1) h1p.le
  have hrent : max 0 (E.base.ν * E.base.Δθ * K.qi - E.relief K.p) ≤
      E.base.ν * K.Ue + (1 - E.base.ν) * K.Ui := by
    refine max_le h.equation_9_27 ?_
    have := mul_le_mul_of_nonneg_left h.equation_9_26 hν.le
    linarith
  have hL : E.WL K.qe ≤ E.WL E.base.qL := E.base.qL_spec.2 _ h.qe_nonneg
  have hL' := mul_le_mul_of_nonneg_left hL hν.le
  have hH := E.relaxedGain_max (E.relief K.p) h.qi_nonneg
  have hpay : E.payoff K = E.base.ν * E.WL K.qe + E.relaxedGain (E.relief K.p) K.qi -
      (1 - E.base.ν) * E.c K.p - (E.base.ν * K.Ue + (1 - E.base.ν) * K.Ui -
        max 0 (E.base.ν * E.base.Δθ * K.qi - E.relief K.p)) := by
    simp only [payoff, relaxedGain]; ring
  rw [hpay, enforcedValue]
  refine ⟨by linarith [hH.1], fun h2 => ⟨?_, ?_, ?_⟩⟩
  · by_contra hne
    have := mul_lt_mul_of_pos_left ((E.base.surplus.net E.base.θL).max_strict E.base.qL_spec
      h.qe_nonneg hne) hν
    simp only [WL] at h2
    linarith [hH.1]
  · by_contra hne
    linarith [hH.2 hne]
  · linarith [hH.1]

/-- With the relief `x` the value exceeds the self-enforcing value by at most `x`, and by exactly
`x` as long as `x ≤ ν Δθ q̄^SB`. -/
theorem enforcedValue_le {p : ℝ} : E.enforcedValue p ≤
      E.selfValue + E.relief p - (1 - E.base.ν) * E.c p ∧
    (E.relief p ≤ E.base.ν * E.base.Δθ * E.base.qSB →
      E.enforcedValue p = E.selfValue + E.relief p - (1 - E.base.ν) * E.c p) := by
  have hq0 : 0 ≤ E.bestOutput (E.relief p) :=
    E.base.qSB_spec.1.trans (E.bestOutput_mem _).1
  constructor
  · rw [enforcedValue, relaxedGain, E.selfValue_eq]
    linarith [(E.virtual_max hq0).1, le_max_right 0
      (E.base.ν * E.base.Δθ * E.bestOutput (E.relief p) - E.relief p)]
  · intro h
    have hb : E.bestOutput (E.relief p) = E.base.qSB := by
      refine max_eq_left ((min_le_left _ _).trans ?_)
      rw [div_le_iff₀ E.rate_pos]
      linarith
    rw [enforcedValue, relaxedGain, E.selfValue_eq, hb, max_eq_right (by linarith)]
    ring

theorem enforcedValue_zero : E.enforcedValue 0 = E.selfValue := by
  rw [E.enforcedValue_le.2 (by
    rw [E.relief_zero]; exact mul_nonneg E.rate_pos.le E.base.qSB_spec.1), E.relief_zero,
    E.cost.zero]
  ring

/-- With enough relief the first best is implementable at the cost of enforcement; no probability
does better than the first best. -/
theorem enforcedValue_cap (p : ℝ) : E.enforcedValue p ≤
      E.base.firstBestValue - (1 - E.base.ν) * E.c p ∧
    (E.base.ν * E.base.Δθ * E.base.qH ≤ E.relief p →
      E.enforcedValue p = E.base.firstBestValue - (1 - E.base.ν) * E.c p) := by
  have hq0 : 0 ≤ E.bestOutput (E.relief p) :=
    E.base.qSB_spec.1.trans (E.bestOutput_mem _).1
  constructor
  · rw [enforcedValue, relaxedGain, E.firstBestValue_eq]
    have := mul_le_mul_of_nonneg_left (E.base.qH_spec.2 _ hq0) E.base.one_sub_ν_pos.le
    have e : ∀ x, E.base.S x - E.base.θH * x = E.WH x := fun _ => rfl
    simp only [e] at this
    linarith [le_max_left 0 (E.base.ν * E.base.Δθ * E.bestOutput (E.relief p) - E.relief p)]
  · intro h
    have hb : E.bestOutput (E.relief p) = E.base.qH := by
      have h1 : E.base.qH ≤ E.relief p / (E.base.ν * E.base.Δθ) := by
        rw [le_div_iff₀ E.rate_pos]; linarith
      unfold bestOutput
      rw [min_eq_right h1]
      exact max_eq_right E.base.claim_2_downward.1
    rw [enforcedValue, relaxedGain, E.firstBestValue_eq, hb, max_eq_left (by linarith)]
    ring

/-- **`p = 0` is a dominated choice** (Laffont-Martimort, p. 337) whenever the high-cost agent
produces in the first best: some `p > 0` gives strictly more than the best self-enforcing contract.
Neither (9.28) nor convexity of `c` is needed, only `c'(0) = 0`. -/
theorem claim_9_positive_enforcement (hq : 0 < E.base.qH) :
    ∃ p, 0 < p ∧ p < 1 ∧ E.selfValue < E.enforcedValue p := by
  have hk := E.rate_pos
  set x0 := E.base.ν * E.base.Δθ * E.base.qH with hx0
  have hx00 : 0 < x0 := mul_pos hk hq
  set G := E.base.firstBestValue - E.selfValue with hG
  have hG0 : 0 < G := (E.equation_9_21).2.2 hq
  have hν' := E.base.one_sub_ν_pos
  set r := E.l * G / x0 with hr
  have hr0 : 0 < r := div_pos (mul_pos E.l_pos hG0) hx00
  have h1 := E.cost.small (div_pos hr0 hν')
  have h2 : Set.Ioo (0 : ℝ) (x0 / (E.l + x0)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (div_pos hx00 (add_pos E.l_pos hx00))
  obtain ⟨p, hp1, hp2⟩ := (h1.and (Filter.eventually_of_mem h2 fun _ h => h)).exists
  have hp3 : p * (E.l + x0) < x0 := by
    rw [← lt_div_iff₀ (add_pos E.l_pos hx00)]; exact hp2.2
  have hp4 : p < 1 := by nlinarith [E.l_pos, hp2.1, mul_pos hp2.1 E.l_pos]
  have h1p : 0 < 1 - p := by linarith
  have hxle : E.relief p ≤ x0 := by
    rw [relief, div_le_iff₀ h1p]; linarith
  have hxge : p * E.l ≤ E.relief p := by
    rw [relief, le_div_iff₀ h1p]
    nlinarith [mul_pos hp2.1 E.l_pos, hp2.1]
  set s := E.relief p / x0 with hs
  have hs0 : 0 ≤ s := div_nonneg (E.relief_nonneg hp2.1.le hp4) hx00.le
  have hs1 : s ≤ 1 := (div_le_one hx00).2 hxle
  have hs2 : s * x0 = E.relief p := by rw [hs]; field_simp
  set q := (1 - s) * E.base.qSB + s * E.base.qH with hqdef
  have hqs := E.base.qSB_spec.1
  have hq0 : 0 ≤ q := add_nonneg (mul_nonneg (by linarith) hqs) (mul_nonneg hs0 hq.le)
  have h3 := (E.relaxedGain_max (E.relief p) hq0).1
  have h4 : (1 - s) * E.WH E.base.qSB + s * E.WH E.base.qH ≤ E.WH q := by
    have := E.WH_concave.strictConcaveOn.concaveOn.2 (Set.mem_Ici.2 hqs) (Set.mem_Ici.2 hq.le)
      (by linarith : 0 ≤ 1 - s) hs0 (by ring)
    simpa using this
  have h5 : E.relaxedGain (E.relief p) q ≥ (1 - E.base.ν) * ((1 - s) * E.WH E.base.qSB +
      s * E.WH E.base.qH) - (1 - s) * (E.base.ν * E.base.Δθ * E.base.qSB) := by
    have e : E.base.ν * E.base.Δθ * q - E.relief p =
        (1 - s) * (E.base.ν * E.base.Δθ * E.base.qSB) := by
      rw [← hs2, hqdef, hx0]; ring
    have h6 : 0 ≤ (1 - s) * (E.base.ν * E.base.Δθ * E.base.qSB) :=
      mul_nonneg (by linarith) (mul_nonneg hk.le hqs)
    unfold relaxedGain
    rw [e, max_eq_right h6]
    linarith [mul_le_mul_of_nonneg_left h4 hν'.le]
  refine ⟨p, hp2.1, hp4, ?_⟩
  have h7 : E.enforcedValue p ≥ E.selfValue + s * G - (1 - E.base.ν) * E.c p := by
    rw [enforcedValue, hG, E.selfValue_eq, E.firstBestValue_eq]
    linarith
  have h8 : (1 - E.base.ν) * E.c p < r * p := by
    have := mul_lt_mul_of_pos_left hp1 hν'
    have e : (1 - E.base.ν) * (r / (1 - E.base.ν) * p) = r * p := by field_simp
    linarith
  have h9 : r * p ≤ s * G := by
    have e : r * p = p * E.l / x0 * G := by rw [hr]; ring
    rw [e, hs]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxge hx00.le) hG0.le
  linarith

theorem enforcedValue_continuousOn : ContinuousOn E.enforcedValue (Set.Ico 0 1) := by
  have h1 : ContinuousOn E.relief (Set.Ico 0 1) := by
    unfold relief
    exact (continuousOn_id.mul continuousOn_const).div (continuousOn_const.sub continuousOn_id)
      fun x hx h => by
        have h' : 1 - x = 0 := h
        linarith [hx.2]
  have h2 : ContinuousOn (fun p => E.bestOutput (E.relief p)) (Set.Ico 0 1) := by
    unfold bestOutput
    exact continuousOn_const.sup ((h1.div_const _).inf continuousOn_const)
  have h3 : ContinuousOn (fun p => E.WH (E.bestOutput (E.relief p))) (Set.Ico 0 1) :=
    E.WH_concave.cont.comp h2 fun p _ =>
      Set.mem_Ici.2 (E.base.qSB_spec.1.trans (E.bestOutput_mem _).1)
  unfold enforcedValue relaxedGain
  exact (continuousOn_const.add ((continuousOn_const.mul h3).sub
    (continuousOn_const.sup ((continuousOn_const.mul h2).sub h1)))).sub
      (continuousOn_const.mul E.cost.cont)

/-- **An optimal enforcement-proof contract exists**, for every cost function of the model. No
further convexity of `c` is needed, because enforcement is worthless beyond the point where the
first best is implemented. -/
theorem exists_optimal : ∃ p, 0 ≤ p ∧ p < 1 ∧ E.Optimal (E.enforced p) := by
  set x0 := E.base.ν * E.base.Δθ * E.base.qH with hx0
  have hx00 : 0 ≤ x0 := mul_nonneg E.rate_pos.le E.base.qH_spec.1
  have hd : 0 < E.l + x0 := by linarith [E.l_pos]
  set p0 := x0 / (E.l + x0) with hp0
  have h0 : 0 ≤ p0 := div_nonneg hx00 hd.le
  have h1 : p0 < 1 := (div_lt_one hd).2 (by linarith [E.l_pos])
  have hrel : E.relief p0 = x0 := by
    have h2 : 1 - p0 = E.l / (E.l + x0) := by rw [hp0]; field_simp; ring
    have := E.l_pos.ne'
    rw [relief, h2, hp0]
    field_simp
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 h0)
    (E.enforcedValue_continuousOn.mono fun x hx => ⟨hx.1, hx.2.trans_lt h1⟩)
  have hp1 := hp.2.trans_lt h1
  refine ⟨p, hp.1, hp1, E.enforced_feasible hp.1 hp1, fun K hK => ?_⟩
  rw [E.enforced_payoff]
  refine (E.enforced_bound hK).1.trans ?_
  rcases le_or_gt K.p p0 with h | h
  · exact hmax ⟨hK.p_mem.1, h⟩
  · refine le_trans ?_ (hmax ⟨h0, le_rfl⟩)
    rw [(E.enforcedValue_cap p0).2 hrel.ge]
    have h3 := E.cost.strictMonoOn ⟨h0, h1⟩ ⟨hK.p_mem.1, hK.p_mem.2⟩ h
    have := mul_lt_mul_of_pos_left h3 E.base.one_sub_ν_pos
    linarith [(E.enforcedValue_cap K.p).1]

/-- Properties of **every** optimal enforcement-proof contract (Laffont-Martimort, pp. 336-337),
when the high-cost agent produces in the first best. The probability of enforcement is positive; the
penalty is maximal, (9.25) binds; the low-cost agent produces the first-best output; the high-cost
agent's rent is negative; and the principal gets strictly more than from any self-enforcing
contract. -/
theorem optimal_properties (hq : 0 < E.base.qH) {K : EnforcedContract} (h : E.Optimal K) :
    0 < K.p ∧ K.P = E.l ∧ K.qe = E.base.qL ∧ K.qi = E.bestOutput (E.relief K.p) ∧ K.Ui < 0 ∧
      E.selfValue < E.payoff K ∧ E.payoff K = E.enforcedValue K.p := by
  obtain ⟨p, hp0, hp1, hpv⟩ := E.claim_9_positive_enforcement hq
  have h1 : E.selfValue < E.payoff K := by
    have := h.2 _ (E.enforced_feasible hp0.le hp1)
    rw [E.enforced_payoff] at this
    linarith
  have hf := h.1
  have h2 := (E.enforced_bound hf)
  have h3 : E.payoff K = E.enforcedValue K.p := by
    refine le_antisymm h2.1 ?_
    have := h.2 _ (E.enforced_feasible hf.p_mem.1 hf.p_mem.2)
    rwa [E.enforced_payoff] at this
  obtain ⟨h4, h5, h6⟩ := h2.2 h3.ge
  have hKp : 0 < K.p := by
    rcases hf.p_mem.1.eq_or_lt with e | e
    · rw [h3, ← e, E.enforcedValue_zero] at h1
      exact absurd h1 (lt_irrefl _)
    · exact e
  have h1p : 0 < 1 - K.p := by linarith [hf.p_mem.2]
  refine ⟨hKp, ?_, h4, h5, ?_, h1, h3⟩
  · by_contra hne
    have hPl : K.P < E.l := lt_of_le_of_ne hf.equation_9_25 hne
    set y := max 0 (K.p * K.P / (1 - K.p)) with hy
    have hy0 : 0 ≤ y := le_max_left _ _
    have hd : 0 < E.l + y := by linarith [E.l_pos]
    set p' := y / (E.l + y) with hp'
    have hp'0 : 0 ≤ p' := div_nonneg hy0 hd.le
    have hyx : y < E.relief K.p := by
      refine max_lt (div_pos (mul_pos hKp E.l_pos) h1p) ?_
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hPl hKp) h1p
    have hp'p : p' < K.p := by
      rw [relief, lt_div_iff₀ h1p] at hyx
      rw [hp', div_lt_iff₀ hd]
      linarith
    have hp'1 := hp'p.trans hf.p_mem.2
    have hrel : p' * E.l / (1 - p') = y := by
      have e : 1 - p' = E.l / (E.l + y) := by rw [hp']; field_simp; ring
      have := E.l_pos.ne'
      rw [e, hp']
      field_simp
    have hf' : E.Feasible ⟨K.Ue, K.qe, K.Ui, K.qi, p', E.l⟩ :=
      ⟨hf.qe_nonneg, hf.qi_nonneg, ⟨hp'0, hp'1⟩, by
        simp only
        rw [hrel]
        exact (neg_le_neg (le_max_right _ _)).trans hf.equation_9_23, le_rfl,
        hf.equation_9_26, hf.incentive_high, hf.equation_9_27⟩
    have h7 := h.2 _ hf'
    have h8 := E.cost.strictMonoOn ⟨hp'0, hp'1⟩ ⟨hKp.le, hf.p_mem.2⟩ hp'p
    simp only [payoff] at h7
    nlinarith [mul_lt_mul_of_pos_left h8 E.base.one_sub_ν_pos]
  · by_contra hU
    push Not at hU
    have hf' : E.Feasible ⟨K.Ue, K.qe, K.Ui, K.qi, 0, 0⟩ :=
      ⟨hf.qe_nonneg, hf.qi_nonneg, ⟨le_rfl, one_pos⟩, by simpa using hU, E.l_pos.le,
        hf.equation_9_26, hf.incentive_high, hf.equation_9_27⟩
    have h7 := h.2 _ hf'
    have h8 := E.cost.strictMonoOn ⟨le_rfl, one_pos⟩ ⟨hKp.le, hf.p_mem.2⟩ hKp
    simp only [payoff] at h7
    nlinarith [mul_lt_mul_of_pos_left h8 E.base.one_sub_ν_pos]

/-- **The regime (9.28), with (9.29) and (9.30)** (Laffont-Martimort, pp. 336-337). If at an optimal
contract `ν Δθ q̄ > pl/(1-p)`, then (9.23) and (9.26) bind and (9.27) is slack, the outputs are
those of the optimal self-enforcing contract, the probability of enforcement solves (9.29), and the
principal's payoff is (9.30). -/
theorem equation_9_28_30 (hq : 0 < E.base.qH) {K : EnforcedContract} (h : E.Optimal K)
    (h28 : E.base.ν * E.base.Δθ * K.qi > E.relief K.p) :
    K.Ui = -E.relief K.p ∧ K.Ue = E.base.Δθ * K.qi - E.relief K.p ∧
      0 < E.base.ν * K.Ue + (1 - E.base.ν) * K.Ui ∧
      K.qe = E.base.qL ∧ K.qi = E.base.qSB ∧
      E.base.S' K.qi = E.base.θH + E.base.ν / (1 - E.base.ν) * E.base.Δθ ∧
      E.l / ((1 - E.base.ν) * (1 - K.p) ^ 2) = E.c' K.p ∧
      E.payoff K = E.base.ν * E.WL E.base.qL + (1 - E.base.ν) * E.WH E.base.qSB -
        E.base.ν * E.base.Δθ * E.base.qSB - (1 - E.base.ν) * E.c K.p + E.relief K.p := by
  obtain ⟨hp, hP, hqe, hqi, -, -, hv⟩ := E.optimal_properties hq h
  have hf := h.1
  have hν := E.base.ν_pos
  have hν' := E.base.one_sub_ν_pos
  have h1p : 0 < 1 - K.p := by linarith [hf.p_mem.2]
  have hx := E.relief_nonneg hp.le hf.p_mem.2
  have hR := ((E.enforced_bound hf).2 hv.ge).2.2
  rw [max_eq_right (by linarith)] at hR
  have h1 := hf.equation_9_23
  rw [hP] at h1
  have h1' : -E.relief K.p ≤ K.Ui := h1
  have h2 := mul_le_mul_of_nonneg_left hf.equation_9_26 hν.le
  have hUi : K.Ui = -E.relief K.p := by linarith
  have hUe : K.Ue = E.base.Δθ * K.qi - E.relief K.p := by
    have : E.base.ν * K.Ue = E.base.ν * (E.base.Δθ * K.qi - E.relief K.p) := by
      rw [hUi] at hR; linarith
    exact mul_left_cancel₀ hν.ne' this
  have hqSB : K.qi = E.base.qSB := by
    rw [hqi]
    refine max_eq_left ?_
    by_contra hc
    push Not at hc
    have e : K.qi = min (E.relief K.p / (E.base.ν * E.base.Δθ)) E.base.qH := by
      rw [hqi]; exact max_eq_right hc.le
    have e2 : K.qi ≤ E.relief K.p / (E.base.ν * E.base.Δθ) := e.le.trans (min_le_left _ _)
    rw [le_div_iff₀ E.rate_pos] at e2
    linarith
  have hqpos : 0 < E.base.qSB := by
    rw [← hqSB]
    by_contra hc
    push Not at hc
    nlinarith [E.rate_pos]
  have h30 : E.payoff K = E.selfValue + E.relief K.p - (1 - E.base.ν) * E.c K.p := by
    rw [hv]
    refine E.enforcedValue_le.2 ?_
    rw [← hqSB]; exact h28.le
  refine ⟨hUi, hUe, by rw [hR]; linarith, hqe, hqSB, by
    rw [hqSB]; exact E.base.equation_2_28 hqpos, ?_, by rw [h30, E.selfValue_eq]; ring⟩
  -- the first-order condition for `p`
  have hd1 : HasDerivAt E.relief (E.l / (1 - K.p) ^ 2) K.p := by
    have e1 : HasDerivAt (fun p : ℝ => p * E.l) E.l K.p := by
      simpa using (hasDerivAt_id K.p).mul_const E.l
    have e2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) K.p := by
      simpa using (hasDerivAt_id K.p).const_sub 1
    refine (e1.div e2 h1p.ne').congr_deriv ?_
    congr 1
    ring
  have hd := hd1.sub ((E.cost.deriv K.p hp hf.p_mem.2).const_mul (1 - E.base.ν))
  have hloc : IsLocalMax (fun p => E.relief p - (1 - E.base.ν) * E.c p) K.p := by
    have ev1 : ∀ᶠ p in nhds K.p, E.relief p < E.base.ν * E.base.Δθ * K.qi :=
      hd1.continuousAt.eventually (gt_mem_nhds h28)
    filter_upwards [ev1, lt_mem_nhds hp, gt_mem_nhds hf.p_mem.2] with p h3 h4 h5
    have h6 := h.2 _ (E.enforced_feasible h4.le h5)
    rw [E.enforced_payoff, E.enforcedValue_le.2 (by rw [← hqSB]; exact h3.le), h30] at h6
    linarith
  have h0 := hloc.hasDerivAt_eq_zero hd
  have h2p : (0 : ℝ) < (1 - K.p) ^ 2 := by positivity
  have e : E.l / ((1 - E.base.ν) * (1 - K.p) ^ 2) = E.l / (1 - K.p) ^ 2 / (1 - E.base.ν) := by
    field_simp
  rw [e, div_eq_iff hν'.ne']
  linarith

end EnforcementModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limits to enforcement: regimes and the probability of enforcement (Section 9.3)

Laffont and Martimort, pp. 336-337.

* `EnforcementModel.claim_9_regime_sufficient`, `EnforcementModel.claim_9_regime_costly`: when the
  regime (9.28) gives the solution.
* `EnforcementModel.equation_9_31`: the corrected loss, `equation_9_31_printed_false`.
* `EnforcementModel.claim_9_probability`, `equation_9_29_printed_false`: what "sufficiently convex"
  has to mean.
* `quadraticEnforcement`, `sqrtEnforcement`: instances.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

namespace EnforcementModel

variable (E : EnforcementModel)

/-- **When the regime (9.28) gives the solution** (Laffont-Martimort, pp. 336-337): if `p` maximises
`pl/(1-p) - (1-ν) c(p)` and `pl/(1-p) ≤ ν Δθ q̄^SB`, the contract `enforced p` is optimal among all
feasible contracts. -/
theorem claim_9_regime_sufficient {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1)
    (hmax : ∀ x, 0 ≤ x → x < 1 →
      E.relief x - (1 - E.base.ν) * E.c x ≤ E.relief p - (1 - E.base.ν) * E.c p)
    (h28 : E.relief p ≤ E.base.ν * E.base.Δθ * E.base.qSB) : E.Optimal (E.enforced p) := by
  refine ⟨E.enforced_feasible h0 h1, fun K hK => ?_⟩
  rw [E.enforced_payoff, E.enforcedValue_le.2 h28]
  have h2 := (E.enforced_bound hK).1
  have h3 := (E.enforcedValue_le (p := K.p)).1
  have h4 := hmax K.p hK.p_mem.1 hK.p_mem.2
  linarith

/-- **(9.31), corrected** (Laffont-Martimort, p. 337). The loss relative to full enforcement in the
regime (9.28) is `L^EP = L^SB + (1-ν) c(p) - pl/(1-p)`, and `L^EP < L^SB`. The draft prints the last
two terms with the opposite signs. -/
theorem equation_9_31 (hq : 0 < E.base.qH) {K : EnforcedContract} (h : E.Optimal K) :
    E.base.firstBestValue - E.payoff K < E.base.firstBestValue - E.selfValue ∧
      (E.base.ν * E.base.Δθ * K.qi > E.relief K.p →
        E.base.firstBestValue - E.payoff K = (E.base.firstBestValue - E.selfValue) +
          (1 - E.base.ν) * E.c K.p - E.relief K.p) := by
  refine ⟨by linarith [(E.optimal_properties hq h).2.2.2.2.2.1], fun h28 => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h1⟩ := E.equation_9_28_30 hq h h28
  rw [h1, E.selfValue_eq]
  ring

/-- **(9.31) as printed is false** (Laffont-Martimort, p. 337) at every optimal contract in the
regime (9.28): the printed right-hand side is not the loss, and it exceeds `L^SB`. -/
theorem equation_9_31_printed_false (hq : 0 < E.base.qH) {K : EnforcedContract} (h : E.Optimal K)
    (h28 : E.base.ν * E.base.Δθ * K.qi > E.relief K.p) :
    E.base.firstBestValue - E.payoff K ≠ (E.base.firstBestValue - E.selfValue) -
        (1 - E.base.ν) * E.c K.p + E.relief K.p ∧
      E.base.firstBestValue - E.selfValue < (E.base.firstBestValue - E.selfValue) -
        (1 - E.base.ν) * E.c K.p + E.relief K.p := by
  obtain ⟨h1, h2⟩ := E.equation_9_31 hq h
  have h3 := h2 h28
  exact ⟨by linarith, by linarith⟩

/-- The same model with the cost of enforcement multiplied by `k > 0`. -/
def scaleCost (k : ℝ) (hk : 0 < k) : EnforcementModel :=
  { E with
    c := fun p => k * E.c p
    c' := fun p => k * E.c' p
    cost :=
      { zero := by simp [E.cost.zero]
        cont := continuousOn_const.mul E.cost.cont
        deriv := fun p h0 h1 => (E.cost.deriv p h0 h1).const_mul k
        pos := fun p h0 h1 => mul_pos hk (E.cost.pos p h0 h1)
        convex := fun x hx y hy hxy => mul_lt_mul_of_pos_left (E.cost.convex hx hy hxy) hk
        inadaZero := by simpa using E.cost.inadaZero.const_mul k
        inadaOne := E.cost.inadaOne.const_mul_atTop hk } }

/-- **The regime (9.28) occurs when enforcement is costly enough** (Laffont-Martimort, pp. 336-337):
if `q̄^SB > 0`, then for every sufficiently large factor `k`, every optimal contract of the model
with the cost `k c` satisfies (9.28). -/
theorem claim_9_regime_costly (hqSB : 0 < E.base.qSB) : ∃ k0, 0 < k0 ∧ ∀ k (hk : 0 < k), k0 ≤ k →
    ∀ K, (E.scaleCost k hk).Optimal K →
      E.base.ν * E.base.Δθ * K.qi > (E.scaleCost k hk).relief K.p := by
  have hqH : 0 < E.base.qH := hqSB.trans_le E.base.claim_2_downward.1
  have hν' := E.base.one_sub_ν_pos
  set x1 := E.base.ν * E.base.Δθ * E.base.qSB with hx1
  have hx10 : 0 < x1 := mul_pos E.rate_pos hqSB
  have hd : 0 < E.l + x1 := add_pos E.l_pos hx10
  set p1 := x1 / (E.l + x1) with hp1
  have hp10 : 0 < p1 := div_pos hx10 hd
  have hp11 : p1 < 1 := (div_lt_one hd).2 (by linarith [E.l_pos])
  have hc1 : 0 < E.c p1 := by
    have := E.cost.strictMonoOn ⟨le_rfl, one_pos⟩ ⟨hp10.le, hp11⟩ hp10
    rwa [E.cost.zero] at this
  set L := E.base.firstBestValue - E.selfValue with hL
  have hL0 : 0 < L := E.equation_9_21.2.2 hqH
  refine ⟨L / ((1 - E.base.ν) * E.c p1), div_pos hL0 (mul_pos hν' hc1), fun k hk hk0 K hK => ?_⟩
  set F := E.scaleCost k hk with hF
  obtain ⟨h1, -, -, h2, -, h3, h4⟩ := F.optimal_properties hqH hK
  have hKp := hK.1.p_mem
  have h5 : K.p < p1 := by
    by_contra hc
    push Not at hc
    have h6 : E.c p1 ≤ E.c K.p := E.cost.strictMonoOn.monotoneOn ⟨hp10.le, hp11⟩ hKp hc
    have h7 := (F.enforcedValue_cap K.p).1
    have e1 : F.c K.p = k * E.c K.p := rfl
    have e2 : F.base.firstBestValue = E.base.firstBestValue := rfl
    have e3 : F.selfValue = E.selfValue := rfl
    have e4 : F.base.ν = E.base.ν := rfl
    rw [e1, e2, e4] at h7
    rw [h4, e3] at h3
    rw [div_le_iff₀ (mul_pos hν' hc1)] at hk0
    have h8 : k * ((1 - E.base.ν) * E.c p1) ≤ (1 - E.base.ν) * (k * E.c K.p) := by
      have := mul_le_mul_of_nonneg_left h6 (mul_pos hk hν').le
      linarith
    linarith
  have h6 : F.relief K.p < x1 := by
    have h1p : 0 < 1 - K.p := by linarith [hKp.2]
    have e : F.relief K.p = K.p * E.l / (1 - K.p) := rfl
    rw [e, div_lt_iff₀ h1p]
    rw [hp1, lt_div_iff₀ hd] at h5
    linarith
  refine h6.trans_le ?_
  have h7 : E.base.qSB ≤ K.qi := by
    rw [h2]; exact (F.bestOutput_mem _).1
  exact mul_le_mul_of_nonneg_left h7 E.rate_pos.le

/-- **What "sufficiently convex" has to mean** (Laffont-Martimort, p. 336). Suppose that
`(1 - p)² c'(p)` is strictly increasing on `(0, 1)` and unbounded. Then for every `l > 0` equation
(9.29) has exactly one solution `p^EP` in `(0, 1)`, it is the only maximiser of
`pl/(1-p) - (1-ν) c(p)` on `[0, 1)`, and it increases strictly with the assets `l`. -/
theorem claim_9_probability {c c' : ℝ → ℝ} (hc : EnforcementCost c c')
    (hconv : StrictMonoOn (fun p => (1 - p) ^ 2 * c' p) (Set.Ioo 0 1))
    (htop : ∀ B : ℝ, ∃ p, 0 < p ∧ p < 1 ∧ B < (1 - p) ^ 2 * c' p) {ν : ℝ} (hν : ν < 1) :
    ∃ P : ℝ → ℝ, (∀ l, 0 < l → (0 < P l ∧ P l < 1) ∧
        l / ((1 - ν) * (1 - P l) ^ 2) = c' (P l) ∧
        (∀ p, 0 < p → p < 1 → l / ((1 - ν) * (1 - p) ^ 2) = c' p → p = P l) ∧
        ∀ p, 0 ≤ p → p < 1 → p ≠ P l →
          p * l / (1 - p) - (1 - ν) * c p < P l * l / (1 - P l) - (1 - ν) * c (P l)) ∧
      StrictMonoOn P (Set.Ioi 0) := by
  have hν' : 0 < 1 - ν := by linarith
  have hiff : ∀ l p, 0 < p → p < 1 →
      (l / ((1 - ν) * (1 - p) ^ 2) = c' p ↔ (1 - p) ^ 2 * c' p = l / (1 - ν)) := by
    intro l p _ h1
    have h1p : 0 < 1 - p := by linarith
    have h2 : (0 : ℝ) < (1 - p) ^ 2 := by positivity
    rw [div_eq_iff (by positivity), eq_div_iff hν'.ne']
    constructor <;> intro h <;> linarith
  have hd : ∀ l p, 0 < p → p < 1 → HasDerivAt (fun p => p * l / (1 - p) - (1 - ν) * c p)
      (l / (1 - p) ^ 2 - (1 - ν) * c' p) p := by
    intro l p h0 h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    have e1 : HasDerivAt (fun p : ℝ => p * l) l p := by
      simpa using (hasDerivAt_id p).mul_const l
    have e2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    refine ((e1.div e2 h1p).sub ((hc.deriv p h0 h1).const_mul (1 - ν))).congr_deriv ?_
    congr 2
    ring
  have hsign : ∀ l p, 0 < p → p < 1 → l / (1 - p) ^ 2 - (1 - ν) * c' p =
      (1 - ν) / (1 - p) ^ 2 * (l / (1 - ν) - (1 - p) ^ 2 * c' p) := by
    intro l p _ h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    field_simp
  have hex : ∀ l, 0 < l → ∃ p, 0 < p ∧ p < 1 ∧ (1 - p) ^ 2 * c' p = l / (1 - ν) := by
    intro l hl
    obtain ⟨b, hb0, hb1, hb⟩ := htop (l / (1 - ν))
    have h1 := hc.inadaZero.eventually (gt_mem_nhds (div_pos hl hν'))
    obtain ⟨a, ha1, ha2⟩ := (h1.and (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb0)
      fun _ h => h)).exists
    have ha3 : (1 - a) ^ 2 * c' a < l / (1 - ν) := by
      have h2 := hc.pos a ha2.1 (ha2.2.trans hb1)
      have h3 : (1 - a) ^ 2 ≤ 1 := by nlinarith [ha2.1, ha2.2]
      nlinarith
    have hsub : ∀ x ∈ Set.Icc a b, 0 < x ∧ x < 1 := fun x hx =>
      ⟨ha2.1.trans_le hx.1, hx.2.trans_lt hb1⟩
    have hda := fun x (hx : x ∈ Set.Icc a b) =>
      (hd l x (hsub x hx).1 (hsub x hx).2).hasDerivWithinAt (s := Set.Icc a b)
    have hpa : 0 < l / (1 - a) ^ 2 - (1 - ν) * c' a := by
      rw [hsign l a ha2.1 (ha2.2.trans hb1)]
      have : 0 < 1 - a := by linarith [ha2.2]
      exact mul_pos (by positivity) (by linarith)
    have hpb : l / (1 - b) ^ 2 - (1 - ν) * c' b < 0 := by
      rw [hsign l b hb0 hb1]
      have : 0 < 1 - b := by linarith
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    obtain ⟨p, hp, hp0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt ha2.2.le hda hpa hpb
    have hp' := hsub p ⟨hp.1.le, hp.2.le⟩
    refine ⟨p, hp'.1, hp'.2, ?_⟩
    have hp0' := (hsign l p hp'.1 hp'.2).symm.trans hp0
    have h1p : 0 < 1 - p := by linarith [hp'.2]
    have h2 : (1 - ν) / (1 - p) ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 hp0').resolve_left h2]
  classical
  refine ⟨fun l => if h : 0 < l then (hex l h).choose else 0, fun l hl => ?_, ?_⟩
  · simp only [hl, ↓reduceDIte]
    obtain ⟨h0, h1, h2⟩ := (hex l hl).choose_spec
    set p0 := (hex l hl).choose
    refine ⟨⟨h0, h1⟩, (hiff l p0 h0 h1).2 h2, fun p hp0 hp1 hp => ?_, fun p hp0 hp1 hne => ?_⟩
    · exact hconv.injOn ⟨hp0, hp1⟩ ⟨h0, h1⟩ (((hiff l p hp0 hp1).1 hp).trans h2.symm)
    · have hcont : ContinuousOn (fun p => p * l / (1 - p) - (1 - ν) * c p) (Set.Ico 0 1) :=
        ((continuousOn_id.mul continuousOn_const).div (continuousOn_const.sub continuousOn_id)
          fun x hx h => by
        have h' : 1 - x = 0 := h
        linarith [hx.2]).sub
            (continuousOn_const.mul hc.cont)
      rcases lt_or_gt_of_ne hne with h3 | h3
      · refine strictMonoOn_of_deriv_pos (convex_Icc p p0)
          (hcont.mono fun x hx => ⟨hp0.trans hx.1, hx.2.trans_lt h1⟩) (fun x hx => ?_)
          (Set.left_mem_Icc.2 h3.le) (Set.right_mem_Icc.2 h3.le) h3
        rw [interior_Icc] at hx
        have hx0 := hp0.trans_lt hx.1
        have hx1 := hx.2.trans h1
        have : 0 < 1 - x := by linarith
        rw [(hd l x hx0 hx1).deriv, hsign l x hx0 hx1, ← h2]
        exact mul_pos (by positivity) (sub_pos.2 (hconv ⟨hx0, hx1⟩ ⟨h0, h1⟩ hx.2))
      · refine strictAntiOn_of_deriv_neg (convex_Icc p0 p)
          (hcont.mono fun x hx => ⟨h0.le.trans hx.1, hx.2.trans_lt hp1⟩) (fun x hx => ?_)
          (Set.left_mem_Icc.2 h3.le) (Set.right_mem_Icc.2 h3.le) h3
        rw [interior_Icc] at hx
        have hx0 := h0.trans hx.1
        have hx1 := hx.2.trans hp1
        have : 0 < 1 - x := by linarith
        rw [(hd l x hx0 hx1).deriv, hsign l x hx0 hx1, ← h2]
        exact mul_neg_of_pos_of_neg (by positivity)
          (sub_neg.2 (hconv ⟨h0, h1⟩ ⟨hx0, hx1⟩ hx.1))
  · intro l hl m hm hlm
    have hl' : 0 < l := hl
    have hm' : 0 < m := hm
    simp only [hl', hm', ↓reduceDIte]
    obtain ⟨a0, a1, a2⟩ := (hex l hl').choose_spec
    obtain ⟨b0, b1, b2⟩ := (hex m hm').choose_spec
    refine (hconv.lt_iff_lt ⟨a0, a1⟩ ⟨b0, b1⟩).1 ?_
    rw [a2, b2]
    exact div_lt_div_of_pos_right hlm hν'

end EnforcementModel

/-- An instance: `c(p) = p² / (1 - p)²`. It is sufficiently convex: `(1 - p)² c'(p) = 2p / (1 - p)`.
-/
theorem quadraticEnforcement :
    EnforcementCost (fun p => p ^ 2 / (1 - p) ^ 2) (fun p => 2 * p / (1 - p) ^ 3) ∧
      StrictMonoOn (fun p : ℝ => (1 - p) ^ 2 * (2 * p / (1 - p) ^ 3)) (Set.Ioo 0 1) ∧
      ∀ B : ℝ, ∃ p, 0 < p ∧ p < 1 ∧ B < (1 - p) ^ 2 * (2 * p / (1 - p) ^ 3) := by
  have e : ∀ p : ℝ, p < 1 → (1 - p) ^ 2 * (2 * p / (1 - p) ^ 3) = 2 * p / (1 - p) := by
    intro p hp
    have : (1 : ℝ) - p ≠ 0 := by linarith
    field_simp
  refine ⟨⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    positivity
  · intro p _ h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    have e1 : HasDerivAt (fun p : ℝ => p ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have e2 : HasDerivAt (fun p : ℝ => (1 - p) ^ 2) (-(2 * (1 - p))) p := by
      refine (((hasDerivAt_id p).const_sub 1).pow 2).congr_deriv ?_
      simp only [id]; ring
    refine (e1.div e2 (by positivity)).congr_deriv ?_
    field_simp
    ring
  · intro p h0 h1
    have : 0 < 1 - p := by linarith
    positivity
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    refine div_lt_div₀ (by linarith) ?_ (by linarith [hy.1]) (by positivity)
    exact pow_le_pow_left₀ hy1.le (by linarith) 3
  · have h1 : ContinuousAt (fun p : ℝ => 2 * p / (1 - p) ^ 3) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 := h1.tendsto
    simp only [mul_zero, sub_zero, one_pow, div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Filter.Tendsto (fun p : ℝ => (1 - p) ^ 3) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun p : ℝ => (1 - p) ^ 3) 1 := by fun_prop
        have h2 := this.tendsto
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        have : 0 < 1 - p := by linarith [Set.mem_Iio.1 hp]
        exact Set.mem_Ioi.2 (by positivity)
    have h3 : Filter.Tendsto (fun p : ℝ => 2 * p) (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * 1)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    simp only [div_eq_mul_inv]
    exact Filter.Tendsto.pos_mul_atTop (by norm_num) h3 (tendsto_inv_nhdsGT_zero.comp h1)
  · intro x hx y hy hxy
    simp only
    rw [e x hx.2, e y hy.2]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  · intro B
    set m := |B| + 1 with hm
    have hm0 : 0 < m := by positivity
    refine ⟨m / (m + 1), by positivity, (div_lt_one (by linarith)).2 (by linarith), ?_⟩
    rw [e _ ((div_lt_one (by linarith)).2 (by linarith))]
    have e2 : 2 * (m / (m + 1)) / (1 - m / (m + 1)) = 2 * m := by field_simp; ring
    rw [e2]
    linarith [le_abs_self B, abs_nonneg B]

/-- **(9.29) under the printed assumptions alone** (Laffont-Martimort, pp. 335-336). The cost
`c(p) = - ln(1 - p) - p` satisfies all assumptions of p. 335, with `c'(p) = p/(1 - p)`; but
`(1 - p)² c'(p) = p (1 - p)`, so (9.29) has no solution when `l/(1-ν) > 1/4`, and two solutions when
`l/(1-ν) = 3/16`. The qualification "sufficiently convex" cannot be omitted. -/
theorem equation_9_29_printed_false :
    EnforcementCost (fun p => -Real.log (1 - p) - p) (fun p => p / (1 - p)) ∧
      (∀ l ν : ℝ, ν < 1 → 1 / 4 < l / (1 - ν) → ¬ ∃ p, 0 < p ∧ p < 1 ∧
        l / ((1 - ν) * (1 - p) ^ 2) = p / (1 - p)) ∧
      ∀ l ν : ℝ, ν < 1 → l / (1 - ν) = 3 / 16 →
        l / ((1 - ν) * (1 - 1 / 4) ^ 2) = 1 / 4 / (1 - 1 / 4) ∧
          l / ((1 - ν) * (1 - 3 / 4) ^ 2) = 3 / 4 / (1 - 3 / 4) := by
  refine ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun x hx => ?_))
      continuousOn_id
    linarith [hx.2]
  · intro p _ h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    have e1 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    refine ((e1.log h1p).neg.sub (hasDerivAt_id p)).congr_deriv ?_
    field_simp
    ring
  · intro p h0 h1
    exact div_pos h0 (by linarith)
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    simp only
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  · have h1 : ContinuousAt (fun p : ℝ => p / (1 - p)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 := h1.tendsto
    simp only [sub_zero, div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Filter.Tendsto (fun p : ℝ => 1 - p) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Filter.Tendsto (fun p : ℝ => 1 - p) (nhds 1) (nhds (1 - 1)) :=
          Continuous.tendsto (by fun_prop) 1
        rw [sub_self] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact Set.mem_Ioi.2 (by linarith [Set.mem_Iio.1 hp])
    have h3 : Filter.Tendsto (fun p : ℝ => p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    simp only [div_eq_mul_inv]
    exact Filter.Tendsto.pos_mul_atTop one_pos h3 (tendsto_inv_nhdsGT_zero.comp h1)
  · rintro l ν hν hl ⟨p, h0, h1, h⟩
    have hν' : 0 < 1 - ν := by linarith
    have h1p : 0 < 1 - p := by linarith
    rw [← div_div, div_eq_div_iff (by positivity) h1p.ne'] at h
    have h2 : l / (1 - ν) = p * (1 - p) := by
      have h3 : (1 - p) * (l / (1 - ν)) = (1 - p) * (p * (1 - p)) := by linarith
      exact mul_left_cancel₀ h1p.ne' h3
    nlinarith [sq_nonneg (p - 1 / 2)]
  · intro l ν _ h
    rw [← div_div, ← div_div, h]
    norm_num

/-- A concrete model: the example of Chapter 2 with the quadratic enforcement cost. -/
noncomputable def sqrtEnforcement (ν l : ℝ) (h0 : 0 < ν) (h1 : ν < 1) (hl : 0 < l) :
    EnforcementModel :=
  ⟨BasicModel.sqrtModel ν h0 h1, _, _, l, quadraticEnforcement.1, hl⟩

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Enforcement-proof contracts without loss of generality (Proposition 9.2)

Laffont and Martimort, pp. 335-337. The book argues Proposition 9.2 only inside the class of
enforcement-proof contracts. Here a mechanism has arbitrary messages, and either type may comply
with or refuse the contract that he has chosen; after a refusal the court enforces it with
probability `p` and imposes a penalty of at most the agent's assets `l`; otherwise nothing is
produced or paid.

* `CourtMechanism`, `CourtMechanism.IsBestPlan`: mechanisms and the agent's plans.
* `EnforcementModel.proposition_9_2`: a mechanism in which some type refuses can be replaced by an
  enforcement-proof contract that is at least as good for the principal, provided that no
  refused contract, once enforced with its penalty, costs the agent more than `l/(1-p)`. This holds
  in particular when his total loss is bounded by his assets, as in (9.24)
  (`EnforcementModel.claim_9_endogenous_penalty`).
* `proposition_9_2_printed_false`: without such a bound the first sentence of the proposition is
  false. An unlimited payment stipulated in a contract that is meant to be refused is a harsher
  punishment than the court's penalty.
* `EnforcementModel.proposition_9_2_threat`: the second sentence.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- A mechanism with messages `Msg`: a transfer, an output and a penalty for refusing to execute the
contract, for each message. -/
structure CourtMechanism (Msg : Type*) where
  /-- The transfer. -/
  t : Msg → ℝ
  /-- The output. -/
  q : Msg → ℝ
  /-- The penalty imposed by the court after a refusal. -/
  P : Msg → ℝ

namespace CourtMechanism

variable {Msg : Type*} (C : CourtMechanism Msg)

/-- The payoff of an agent with the cost `θ` who sends the message `m` and complies (`d = true`) or
refuses (`d = false`), when the court enforces with probability `p`. -/
def agent (p θ : ℝ) (m : Msg) (d : Bool) : ℝ :=
  if d then C.t m - θ * C.q m else p * (C.t m - θ * C.q m - C.P m)

/-- The principal's payoff from the same behaviour; he receives the share `τ` of the penalty. -/
def principal (S : ℝ → ℝ) (p τ : ℝ) (m : Msg) (d : Bool) : ℝ :=
  if d then S (C.q m) - C.t m else p * (S (C.q m) - C.t m + τ * C.P m)

/-- The plan "message `a θ`, compliance `d θ`" is best for both types, and the agent accepts the
mechanism ex ante. -/
def IsBestPlan (p ν θL θH : ℝ) (aL aH : Msg) (dL dH : Bool) : Prop :=
  (∀ m d, C.agent p θL m d ≤ C.agent p θL aL dL) ∧
    (∀ m d, C.agent p θH m d ≤ C.agent p θH aH dH) ∧
    0 ≤ ν * C.agent p θL aL dL + (1 - ν) * C.agent p θH aH dH

/-- A contract that the type `θ` refuses costs him at most `l/(1-p)` when the court enforces it and
imposes the penalty. -/
def BoundedLoss (p l θ : ℝ) (m : Msg) (d : Bool) : Prop :=
  d = false → -(l / (1 - p)) ≤ C.t m - θ * C.q m - C.P m

end CourtMechanism

namespace EnforcementModel

variable (E : EnforcementModel)

/-- The principal's ex ante payoff from a mechanism with a plan, including the cost
`(1-ν) c(p)` of the court. -/
def courtPayoff {Msg : Type*} (C : CourtMechanism Msg) (p τ : ℝ) (aL aH : Msg) (dL dH : Bool) : ℝ :=
  E.base.ν * C.principal E.base.S p τ aL dL +
    (1 - E.base.ν) * (C.principal E.base.S p τ aH dH - E.c p)

/-- **Proposition 9.2, first sentence** (Laffont-Martimort, p. 337), with the condition it needs.
Take any mechanism whose penalties respect (9.25), a probability `p < 1` of enforcement, and a best
plan of the agent, in which either type may refuse the contract. If the refused contracts satisfy
the bound `BoundedLoss`, there is an enforcement-proof contract with the same `p`, feasible in
program (P), that gives the principal at least as much. The new contract pays each type the expected
payoff he had and asks for the expected output. -/
theorem proposition_9_2 {Msg : Type*} (C : CourtMechanism Msg) {p τ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hτ : τ ≤ 1) (hq : ∀ m, 0 ≤ C.q m) (hP : ∀ m, 0 ≤ C.P m ∧ C.P m ≤ E.l)
    {aL aH : Msg} {dL dH : Bool}
    (hplan : C.IsBestPlan p E.base.ν E.base.θL E.base.θH aL aH dL dH)
    (hH : C.BoundedLoss p E.l E.base.θH aH dH) :
    ∃ K : EnforcedContract, E.Feasible K ∧ K.p = p ∧
      E.courtPayoff C p τ aL aH dL dH ≤ E.payoff K := by
  obtain ⟨hL', hH', hpc⟩ := hplan
  have h1p : 0 < 1 - p := by linarith
  -- the probability that the contract is executed
  set k : Bool → ℝ := fun d => if d then 1 else p with hk
  have hk0 : ∀ d, 0 ≤ k d := by intro d; cases d <;> simp [hk, hp0]
  have hk1 : ∀ d, k d ≤ 1 := by intro d; cases d <;> simp [hk, hp1.le]
  have hshift : ∀ θ θ' m d, C.agent p θ m d = C.agent p θ' m d + (θ' - θ) * (k d * C.q m) := by
    intro θ θ' m d
    cases d <;> simp only [CourtMechanism.agent, hk, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hprin : ∀ θ m d, C.principal E.base.S p τ m d ≤
      E.base.S (k d * C.q m) - θ * (k d * C.q m) - C.agent p θ m d := by
    intro θ m d
    have hS : k d * E.base.S (C.q m) ≤ E.base.S (k d * C.q m) := by
      have := E.base.surplus.concaveFn.strictConcaveOn.concaveOn.2 (Set.mem_Ici.2 (hq m))
        (Set.mem_Ici.2 le_rfl) (hk0 d) (sub_nonneg.2 (hk1 d)) (by ring)
      simpa [E.base.surplus.zero] using this
    cases d
    · simp only [CourtMechanism.agent, CourtMechanism.principal, hk, Bool.false_eq_true,
        ↓reduceIte] at hS ⊢
      have := mul_nonneg hp0 (mul_nonneg (sub_nonneg.2 hτ) (hP m).1)
      linarith
    · simp only [CourtMechanism.agent, CourtMechanism.principal, hk, ↓reduceIte] at hS ⊢
      linarith
  have hUi : -(p * E.l / (1 - p)) ≤ C.agent p E.base.θH aH dH := by
    cases dH
    · have h1 := mul_le_mul_of_nonneg_left (hH rfl) hp0
      simp only [CourtMechanism.agent, Bool.false_eq_true, ↓reduceIte]
      have e : p * E.l / (1 - p) = p * (E.l / (1 - p)) := by ring
      linarith
    · have h1 := hH' aH false
      simp only [CourtMechanism.agent, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [← neg_div, div_le_iff₀ h1p]
      nlinarith [mul_le_mul_of_nonneg_left (hP aH).2 hp0]
  refine ⟨⟨C.agent p E.base.θL aL dL, k dL * C.q aL, C.agent p E.base.θH aH dH, k dH * C.q aH, p,
    E.l⟩, ⟨mul_nonneg (hk0 _) (hq _), mul_nonneg (hk0 _) (hq _), ⟨hp0, hp1⟩, hUi, le_rfl, ?_, ?_,
      hpc⟩, rfl, ?_⟩
  · have h1 := hL' aH dH
    rw [hshift E.base.θL E.base.θH] at h1
    exact h1
  · have h1 := hH' aL dL
    rw [hshift E.base.θH E.base.θL] at h1
    simp only [BasicModel.Δθ]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hprin E.base.θL aL dL) E.base.ν_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hprin E.base.θH aH dH) E.base.one_sub_ν_pos.le
    simp only [courtPayoff, payoff, WL, WH]
    linarith

/-- **Endogenous penalties, (9.24)** (Laffont-Martimort, p. 335): if the penalty is bounded by the
rent plus the assets, `P ≤ Ū + l`, the total loss is at most `l`, and the condition of
`proposition_9_2` holds. -/
theorem claim_9_endogenous_penalty {Msg : Type*} (C : CourtMechanism Msg) {p θ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) {m : Msg} {d : Bool} (h : C.P m ≤ (C.t m - θ * C.q m) + E.l) :
    C.BoundedLoss p E.l θ m d := by
  intro _
  have h1p : 0 < 1 - p := by linarith
  have h1 : E.l ≤ E.l / (1 - p) := by
    rw [le_div_iff₀ h1p]; nlinarith [E.l_pos]
  linarith

/-- **Proposition 9.2, second sentence** (Laffont-Martimort, p. 337). On the path of an optimal
enforcement-proof contract the high-cost agent complies, so the court does not intervene; and
yet, when `q̄* > 0`, the principal gets strictly more than from every self-enforcing contract. -/
theorem proposition_9_2_threat (hq : 0 < E.base.qH) : (∃ K, E.Optimal K) ∧
    ∀ K, E.Optimal K → 0 < K.p ∧ K.Ui ≥ K.p * (K.Ui - K.P) ∧ 0 ≤ K.Ue ∧ K.Ui < 0 ∧
      ∀ m, E.base.IncentiveFeasible m → E.base.payoff m < E.payoff K := by
  refine ⟨?_, fun K hK => ?_⟩
  · obtain ⟨p, -, -, h⟩ := E.exists_optimal
    exact ⟨_, h⟩
  · obtain ⟨h1, -, -, -, h2, h3, -⟩ := E.optimal_properties hq hK
    refine ⟨h1, (equation_9_22_23 hK.1.p_mem.2).2 hK.1.equation_9_23, (E.footnote_9_8 hK.1).1, h2,
      fun m hm => ?_⟩
    exact (E.base.sbMenu_optimal.2 m hm).trans_lt h3

end EnforcementModel

/-- The cost of enforcement used in the counterexample. -/
theorem quadraticEnforcement_scaled : EnforcementCost (fun p => 1 / 100 * (p ^ 2 / (1 - p) ^ 2))
    (fun p => 1 / 100 * (2 * p / (1 - p) ^ 3)) :=
  (EnforcementModel.scaleCost (sqrtEnforcement (1 / 2) 1 (by norm_num) (by norm_num) one_pos)
    (1 / 100) (by norm_num)).cost

/-- The model of the counterexample: `S(q) = 2√q`, costs `1` and `2`, `ν = 3/4`,
`c(p) = p²/(100 (1-p)²)` and assets `1/200`. -/
noncomputable def courtExample : EnforcementModel :=
  ⟨BasicModel.sqrtModel (3 / 4) (by norm_num) (by norm_num), _, _, 1 / 200,
    quadraticEnforcement_scaled, by norm_num⟩

/-- The mechanism of the counterexample. After the message `false` the contract stipulates a large
payment by the agent. -/
noncomputable def courtExampleMechanism : CourtMechanism Bool where
  t := fun m => if m then 13 / 12 else 1 / 200
  q := fun m => if m then 1 else 1 / 4
  P := fun _ => 1 / 200

/-- **Proposition 9.2 is false for exogenous penalties when a contract may stipulate any payment**
(Laffont-Martimort, p. 337). In `courtExample`, with the penalty bounded by the assets as in (9.25),
there is a mechanism in which the high-cost agent refuses his contract, so that the court enforces
it half of the time, and which gives the principal strictly more than every enforcement-proof
contract with any probability of enforcement, even if he receives no share of the penalty. -/
theorem proposition_9_2_printed_false :
    courtExampleMechanism.IsBestPlan (1 / 2) courtExample.base.ν courtExample.base.θL
        courtExample.base.θH true false true false ∧
      (∀ m, 0 ≤ courtExampleMechanism.P m ∧ courtExampleMechanism.P m ≤ courtExample.l) ∧
      ∀ K, courtExample.Feasible K → courtExample.payoff K <
        courtExample.courtPayoff courtExampleMechanism (1 / 2) 0 true false true false := by
  have hν : courtExample.base.ν = 3 / 4 := rfl
  have hL : courtExample.base.θL = 1 := rfl
  have hH : courtExample.base.θH = 2 := rfl
  have hl : courtExample.l = 1 / 200 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun K hK => ?_⟩
  · rw [hL]
    intro m d
    cases m <;> cases d <;> norm_num [CourtMechanism.agent, courtExampleMechanism]
  · rw [hH]
    intro m d
    cases m <;> cases d <;> norm_num [CourtMechanism.agent, courtExampleMechanism]
  · rw [hν, hL, hH]
    norm_num [CourtMechanism.agent, courtExampleMechanism]
  · intro m
    rw [hl]
    norm_num [courtExampleMechanism]
  · have h1 := (courtExample.enforced_bound hK).1
    have h2 := (courtExample.enforcedValue_le (p := K.p)).1
    have hqL : courtExample.base.qL = 1 :=
      sqrtSurplus.1.output_eq_of_foc one_pos (by simp [BasicModel.sqrtModel, courtExample])
    have hcV : courtExample.base.cV = 5 := by
      simp only [BasicModel.cV, BasicModel.Δθ, hν, hL, hH]; norm_num
    have hqS : courtExample.base.qSB = 1 / 25 := by
      unfold BasicModel.qSB
      rw [hcV]
      refine sqrtSurplus.1.output_eq_of_foc (by norm_num) ?_
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hS : ∀ q, courtExample.base.S q = 2 * √q := fun _ => rfl
    have hself : courtExample.selfValue = 4 / 5 := by
      rw [EnforcementModel.selfValue_eq, hqL, hqS, BasicModel.Δθ, hν]
      simp only [EnforcementModel.WL, EnforcementModel.WH, hS, hL, hH, Real.sqrt_one]
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hc : ∀ p, courtExample.c p = 1 / 100 * (p ^ 2 / (1 - p) ^ 2) := fun _ => rfl
    have hp := hK.p_mem
    have h1p : 0 < 1 - K.p := by linarith [hp.2]
    have h3 : courtExample.relief K.p - (1 - courtExample.base.ν) * courtExample.c K.p ≤
        1 / 400 := by
      have e1 : courtExample.relief K.p = 1 / 200 * (K.p / (1 - K.p)) := by
        simp only [EnforcementModel.relief, hl]; ring
      have e2 : courtExample.c K.p = 1 / 100 * (K.p / (1 - K.p)) ^ 2 := by rw [hc, div_pow]
      rw [e1, e2, hν]
      nlinarith [sq_nonneg (K.p / (1 - K.p) - 1)]
    have h4 : courtExample.courtPayoff courtExampleMechanism (1 / 2) 0 true false true false =
        12950 / 16000 := by
      have e1 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [EnforcementModel.courtPayoff, CourtMechanism.principal, courtExampleMechanism, hS,
        hc, hν, Bool.false_eq_true, ↓reduceIte, Real.sqrt_one, e1]
      norm_num
    rw [h4]
    linarith

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Renegotiation in the two-period model: separating and pooling contracts (Section 9.4)

Laffont and Martimort, pp. 338-341. The model of Chapter 2 is repeated twice with the same type and
the discount factor `δ`. A long-term contract consists of one menu for each period.

* `BasicModel.Separating`, `BasicModel.Pooling`: the two classes of renegotiation-proof contracts.
  Renegotiation-proofness is the absence of a Pareto-improving offer in period 2, given what the
  principal has learned.
* `separating_iff_outputs`: after separation this means efficient outputs in period 2.
* `equation_9_34`, `equation_9_35`, `equation_9_37`: the value of each class, attained by the
  contract of the book, with every constraint checked.
* `equation_9_38`, `proposition_9_3`: the comparison and the critical discount factor `δ₀`.
* `proposition_9_3_threshold_gt_one`: `δ₀ > 1`.
* `claim_9_full_commitment`: the full-commitment optimum is not renegotiation-proof.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-- A long-term contract: a menu for each of the two periods (Laffont-Martimort, p. 339). -/
structure LongContract where
  /-- The menu of period 1. -/
  first : Menu ℝ
  /-- The menu of period 2. -/
  second : Menu ℝ

namespace LongContract

variable (M : BasicModel) (δ : ℝ) (K : LongContract)

/-- The intertemporal rent of the efficient type. -/
def rentL : ℝ :=
  (K.first.te - M.θL * K.first.qe) + δ * (K.second.te - M.θL * K.second.qe)

/-- The intertemporal rent of the inefficient type. -/
def rentH : ℝ :=
  (K.first.ti - M.θH * K.first.qi) + δ * (K.second.ti - M.θH * K.second.qi)

/-- The principal's intertemporal payoff. -/
def value : ℝ := M.payoff K.first + δ * M.payoff K.second

/-- Outputs are nonnegative. -/
def Nonneg : Prop :=
  (0 ≤ K.first.qe ∧ 0 ≤ K.first.qi) ∧ 0 ≤ K.second.qe ∧ 0 ≤ K.second.qi

/-- Feasibility with full commitment: intertemporal incentive and participation constraints of both
types. -/
structure Commitment : Prop where
  nonneg : K.Nonneg
  equation_9_32 : K.rentL M δ ≥ K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi)
  incentive_high : K.rentH M δ ≥ K.rentL M δ - M.Δθ * (K.first.qe + δ * K.second.qe)
  equation_9_33 : 0 ≤ K.rentH M δ
  participation_low : 0 ≤ K.rentL M δ

/-- `(q, t)` cannot be renegotiated when the type `θ` is known: no other agreement is at least as
good for both parties and better for one. -/
def KnownProof (θ q t : ℝ) : Prop :=
  ¬ ∃ q' t', 0 ≤ q' ∧ M.S q - t ≤ M.S q' - t' ∧ t - θ * q ≤ t' - θ * q' ∧
    (M.S q - t < M.S q' - t' ∨ t - θ * q < t' - θ * q')

/-- **Separating renegotiation-proof contracts** (Laffont-Martimort, p. 339): the type is revealed
in period 1, and the contract of each type for period 2 cannot be renegotiated. -/
def Separating : Prop :=
  K.Commitment M δ ∧ KnownProof M M.θL K.second.qe K.second.te ∧
    KnownProof M M.θH K.second.qi K.second.ti

/-- `m` cannot be renegotiated when the principal believes that the type is efficient with
probability `b`: it is best for him among all incentive compatible menus that leave each type at
least the rent that `m` promises. -/
def BeliefProof (b : ℝ) (m : Menu ℝ) : Prop :=
  IsBest (Menu.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q)
    (exPost (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi))) (Menu.payoff M.S M.S b) m

/-- **Pooling renegotiation-proof contracts** (Laffont-Martimort, p. 340): one contract for both
types in period 1, a menu for period 2 that cannot be renegotiated at the prior belief, and the
participation constraints. -/
structure Pooling : Prop where
  nonneg : K.Nonneg
  pooled : K.first.te = K.first.ti ∧ K.first.qe = K.first.qi
  proof_second : BeliefProof M M.ν K.second
  participation_high : 0 ≤ K.rentH M δ
  participation_low : 0 ≤ K.rentL M δ

variable {M δ K}

/-- After separation, renegotiation-proofness means efficient outputs in period 2, for both types
(Laffont-Martimort, p. 339). -/
theorem separating_iff_outputs : K.Separating M δ ↔
    K.Commitment M δ ∧ K.second.qe = M.qL ∧ K.second.qi = M.qH := by
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (claim_6_efficient_bargaining le_rfl h.nonneg.2.1).1.1 h1,
      (claim_6_efficient_bargaining M.θ_lt.le h.nonneg.2.2).1.1 h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (claim_6_efficient_bargaining le_rfl h.nonneg.2.1).1.2 h1,
      (claim_6_efficient_bargaining M.θ_lt.le h.nonneg.2.2).1.2 h2⟩

variable (M)

/-- **(9.34)**: `V(q, q̄) = ν (S(q) - θL q) + (1 - ν) (S(q̄) - θH q̄ - ν/(1-ν) Δθ q̄)`. -/
noncomputable def staticValue (q y : ℝ) : ℝ :=
  M.ν * (M.S q - M.θL * q) + (1 - M.ν) * (M.S y - M.θH * y - M.ν / (1 - M.ν) * M.Δθ * y)

theorem staticValue_eq (q y : ℝ) : staticValue M q y =
    M.ν * (M.S q - M.θL * q) + ((1 - M.ν) * (M.S y - M.θH * y) - M.ν * M.Δθ * y) := by
  have := M.one_sub_ν_pos.ne'
  unfold staticValue
  field_simp

theorem staticValue_virtual (q y : ℝ) : staticValue M q y =
    M.ν * (M.S q - M.θL * q) + (1 - M.ν) * (M.S y - M.cV * y) := by
  simp only [staticValue, BasicModel.cV]; ring

theorem staticValue_pool (q : ℝ) : staticValue M q q = M.S q - M.θH * q := by
  rw [staticValue_eq, BasicModel.Δθ]; ring

/-- **(9.34)** (Laffont-Martimort, p. 340). For implementable outputs `0 ≤ q̄ ≤ q`, `V(q, q̄)` is
the largest payoff of the principal among the incentive feasible static menus with these outputs. -/
theorem equation_9_34 {q y : ℝ} (hy : 0 ≤ y) (hyq : y ≤ q) :
    (∃ m, M.IncentiveFeasible m ∧ m.qe = q ∧ m.qi = y ∧ M.payoff m = staticValue M q y) ∧
      ∀ m, M.IncentiveFeasible m → m.qe = q → m.qi = y → M.payoff m ≤ staticValue M q y := by
  have hΔ := M.Δθ_pos
  constructor
  · refine ⟨⟨M.Δθ * y + M.θL * q, q, 0 + M.θH * y, y⟩, ?_, rfl, rfl, ?_⟩
    · refine (BasicModel.equation_2_20_23 (hy.trans hyq) hy).2 ⟨by linarith, ?_, ?_, le_rfl⟩
      · have := mul_le_mul_of_nonneg_left hyq hΔ.le
        linarith
      · exact mul_nonneg hΔ.le hy
    · rw [staticValue_eq]; simp only [BasicModel.payoff, Menu.payoff]; ring
  · rintro m hm rfl rfl
    have h1 := (BasicModel.equation_2_18.2 hm).1
    have h2 := hm.2.2.2
    simp only at h2
    have h3 := mul_le_mul_of_nonneg_left h1 M.ν_pos.le
    have h4 := mul_nonneg M.one_sub_ν_pos.le h2
    rw [staticValue_eq, BasicModel.equation_2_19]
    linarith

variable {M}

/-- The principal's payoff under (9.32) and (9.33). -/
theorem value_le
    (h1 : K.rentL M δ ≥ K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi))
    (h2 : 0 ≤ K.rentH M δ) :
    K.value M δ ≤ staticValue M K.first.qe K.first.qi +
        δ * staticValue M K.second.qe K.second.qi ∧
      (K.value M δ = staticValue M K.first.qe K.first.qi +
          δ * staticValue M K.second.qe K.second.qi ↔
        K.rentH M δ = 0 ∧ K.rentL M δ = M.Δθ * (K.first.qi + δ * K.second.qi)) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have e : K.value M δ = staticValue M K.first.qe K.first.qi +
      δ * staticValue M K.second.qe K.second.qi -
      (M.ν * (K.rentL M δ - K.rentH M δ - M.Δθ * (K.first.qi + δ * K.second.qi)) +
        K.rentH M δ) := by
    simp only [value, staticValue_eq, BasicModel.payoff, Menu.payoff, rentL, rentH]
    ring
  have h3 := mul_nonneg hν.le (sub_nonneg.2 (show K.rentH M δ + M.Δθ * (K.first.qi +
    δ * K.second.qi) ≤ K.rentL M δ from h1))
  refine ⟨by rw [e]; linarith, fun h => ?_, fun ⟨h4, h5⟩ => by rw [e, h4, h5]; ring⟩
  have h4 : K.rentH M δ = 0 := by linarith
  refine ⟨h4, ?_⟩
  have h5 : M.ν * (K.rentL M δ - (K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi))) = 0 := by
    linarith
  have := (mul_eq_zero.1 h5).resolve_left hν.ne'
  linarith

theorem staticValue_le {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) :
    staticValue M q y ≤ staticValue M M.qL y ∧ staticValue M q y ≤ staticValue M q M.qSB ∧
      (q ≠ M.qL → staticValue M q y < staticValue M M.qL y) ∧
      (y ≠ M.qSB → staticValue M q y < staticValue M q M.qSB) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  simp only [staticValue_virtual]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (M.qL_spec.2 q hq) hν.le]
  · linarith [mul_le_mul_of_nonneg_left (M.qSB_spec.2 y hy) hν'.le]
  · linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec hq h) hν]
  · linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.cV).max_strict M.qSB_spec hy h) hν']

variable (M δ)

/-- The optimal separating contract of p. 340. In period 2 the efficient type is promised the rent
`Δθ q̄*` and the inefficient type zero. -/
noncomputable def separatingContract : LongContract :=
  ⟨M.sbMenu, ⟨M.Δθ * M.qH + M.θL * M.qL, M.qL, M.θH * M.qH, M.qH⟩⟩

/-- The optimal pooling contract of p. 341. -/
noncomputable def poolingContract : LongContract :=
  ⟨⟨M.θH * M.qH, M.qH, M.θH * M.qH, M.qH⟩, M.sbMenu⟩

/-- **(9.35)** (Laffont-Martimort, p. 340): the value of the best separating contract. -/
noncomputable def separatingValue : ℝ :=
  staticValue M M.qL M.qSB + δ * staticValue M M.qL M.qH

/-- **(9.37)** (Laffont-Martimort, p. 341): the value of the best pooling contract. -/
noncomputable def poolingValue : ℝ :=
  staticValue M M.qH M.qH + δ * staticValue M M.qL M.qSB

variable {M δ}

/-- **The optimal separating contract, (9.35)** (Laffont-Martimort, pp. 339-340). Among all
separating renegotiation-proof contracts, `separatingContract` is optimal, and its value is `V^S`. A
separating renegotiation-proof contract is optimal iff (9.32) and (9.33) bind and the first-period
outputs are `q̲*` and `q̄^SB`. The other two constraints are satisfied. -/
theorem equation_9_35 (hδ : 0 ≤ δ) :
    IsBest (Separating M δ) (value M δ) (separatingContract M) ∧
      (separatingContract M).value M δ = separatingValue M δ ∧
      ∀ K : LongContract, IsBest (Separating M δ) (value M δ) K ↔ K.Separating M δ ∧
        K.first.qe = M.qL ∧ K.first.qi = M.qSB ∧ K.rentH M δ = 0 ∧
          K.rentL M δ = M.Δθ * (M.qSB + δ * M.qH) := by
  have hΔ := M.Δθ_pos
  have hS := M.qSB_spec.1
  have hH := M.qH_spec.1
  have hSL := BasicModel.qSB_lt_qL (M := M)
  have hHL := M.claim_2_firstBest_order.1
  have hf : (separatingContract M).Separating M δ := by
    refine separating_iff_outputs.2 ⟨⟨⟨⟨M.qL_nonneg, hS⟩, M.qL_nonneg, hH⟩, ?_, ?_, ?_, ?_⟩,
      rfl, rfl⟩
    all_goals simp only [rentL, rentH, separatingContract, BasicModel.sbMenu]
    · apply le_of_eq; ring
    · have h1 := mul_le_mul_of_nonneg_left hSL.1 hΔ.le
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHL hδ) hΔ.le
      linarith
    · apply le_of_eq; ring
    · have h1 := mul_nonneg hΔ.le hS
      have h2 := mul_nonneg hδ (mul_nonneg hΔ.le hH)
      linarith
  have hv : (separatingContract M).value M δ = separatingValue M δ := by
    simp only [value, separatingValue, staticValue_eq, BasicModel.payoff, Menu.payoff,
      separatingContract, BasicModel.sbMenu]
    ring
  have hbound : ∀ K : LongContract, K.Separating M δ → K.value M δ ≤ separatingValue M δ ∧
      (separatingValue M δ ≤ K.value M δ → K.first.qe = M.qL ∧ K.first.qi = M.qSB ∧
        K.rentH M δ = 0 ∧ K.rentL M δ = M.Δθ * (M.qSB + δ * M.qH)) := by
    intro K hK
    obtain ⟨hc, e1, e2⟩ := separating_iff_outputs.1 hK
    obtain ⟨h1, h2⟩ := value_le hc.equation_9_32 hc.equation_9_33
    obtain ⟨a1, -, a3, -⟩ := staticValue_le (M := M) hc.nonneg.1.1 hc.nonneg.1.2
    obtain ⟨-, b2, -, b4⟩ := staticValue_le (M := M) M.qL_nonneg hc.nonneg.1.2
    rw [e1, e2] at h1 h2
    unfold separatingValue
    refine ⟨by linarith, fun h => ?_⟩
    have c1 : K.first.qe = M.qL := by by_contra hne; linarith [a3 hne]
    have c2 : K.first.qi = M.qSB := by by_contra hne; linarith [b4 hne]
    have c3 := h2.1 (le_antisymm h1 (by rw [c1, c2]; exact h))
    exact ⟨c1, c2, c3.1, by rw [c3.2, c2]⟩
  have hbest : IsBest (Separating M δ) (value M δ) (separatingContract M) :=
    ⟨hf, fun K hK => by rw [hv]; exact (hbound K hK).1⟩
  refine ⟨hbest, hv, fun K => ⟨fun h => ⟨h.1, (hbound K h.1).2 (hv ▸ h.2 _ hf)⟩, ?_⟩⟩
  rintro ⟨h, h1, h2, h3, h4⟩
  obtain ⟨hc, e1, e2⟩ := separating_iff_outputs.1 h
  refine ⟨h, fun K' hK' => (hbound K' hK').1.trans (le_of_eq ?_)⟩
  have := (value_le hc.equation_9_32 hc.equation_9_33).2.2 ⟨h3, by rw [h4, h2, e2]⟩
  rw [this, h1, h2, e1, e2, separatingValue]

/-- The optimal static menu cannot be renegotiated at the prior belief (Laffont-Martimort, p. 341).
-/
theorem sbMenu_beliefProof : BeliefProof M M.ν M.sbMenu := by
  have h := M.sbMenu_optimal
  have hf := h.1
  refine ⟨⟨hf.1, hf.2.1, le_rfl, le_rfl⟩, fun m hm => h.2 m ⟨hm.1, hm.2.1, ?_, ?_⟩⟩
  · exact hf.2.2.1.trans hm.2.2.1
  · exact hf.2.2.2.trans hm.2.2.2

/-- **(9.36)** (Laffont-Martimort, p. 340). In a pooling contract the intertemporal rents satisfy
`U̲ ≥ Ū + Δθ (q + δ q̄₂)`, where `q̄₂` is the second-period output of the inefficient type. -/
theorem equation_9_36 (hδ : 0 ≤ δ) (h : K.Pooling M δ) :
    K.rentL M δ ≥ K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi) := by
  have h1 := h.proof_second.1.2.1.1
  have h2 := mul_le_mul_of_nonneg_left h1 hδ
  simp only [rentL, rentH, h.pooled.1, h.pooled.2, BasicModel.Δθ]
  linarith

/-- **The optimal pooling contract, (9.37)** (Laffont-Martimort, pp. 340-341). Among all pooling
renegotiation-proof contracts, with any menu for period 2 that is renegotiation-proof,
`poolingContract` is optimal, and its value is `V^P`. Every optimal one has the first-period output
`q̄*` and, if `δ > 0`, the second-period outputs `q̲*` and `q̄^SB`. -/
theorem equation_9_37 (hδ : 0 ≤ δ) :
    IsBest (Pooling M δ) (value M δ) (poolingContract M) ∧
      (poolingContract M).value M δ = poolingValue M δ ∧
      ∀ K : LongContract, IsBest (Pooling M δ) (value M δ) K →
        K.first.qe = M.qH ∧ K.first.qi = M.qH ∧ K.rentH M δ = 0 ∧
          (0 < δ → K.second.qe = M.qL ∧ K.second.qi = M.qSB) := by
  have hΔ := M.Δθ_pos
  have hS := M.qSB_spec.1
  have hH := M.qH_spec.1
  have hf : (poolingContract M).Pooling M δ := by
    refine ⟨⟨⟨hH, hH⟩, M.qL_nonneg, hS⟩, ⟨rfl, rfl⟩, sbMenu_beliefProof, ?_, ?_⟩
    all_goals simp only [rentL, rentH, poolingContract, BasicModel.sbMenu]
    · apply le_of_eq; ring
    · have h1 := mul_nonneg hΔ.le hH
      have h2 := mul_nonneg hδ (mul_nonneg hΔ.le hS)
      simp only [BasicModel.Δθ] at h1 h2 ⊢
      linarith
  have hv : (poolingContract M).value M δ = poolingValue M δ := by
    simp only [value, poolingValue, staticValue_eq, BasicModel.payoff, Menu.payoff,
      poolingContract, BasicModel.sbMenu, BasicModel.Δθ]
    ring
  have hbound : ∀ K : LongContract, K.Pooling M δ → K.value M δ ≤ poolingValue M δ ∧
      (poolingValue M δ ≤ K.value M δ → K.first.qe = M.qH ∧ K.first.qi = M.qH ∧
        K.rentH M δ = 0 ∧ (0 < δ → K.second.qe = M.qL ∧ K.second.qi = M.qSB)) := by
    intro K hK
    obtain ⟨h1, h2⟩ := value_le (equation_9_36 hδ hK) hK.participation_high
    have hq := hK.nonneg.1.2
    rw [hK.pooled.2, staticValue_pool] at h1 h2
    have h3 := M.qH_spec.2 _ hq
    simp only at h3
    obtain ⟨a1, -, a3, -⟩ := staticValue_le (M := M) hK.nonneg.2.1 hK.nonneg.2.2
    obtain ⟨-, b2, -, b4⟩ := staticValue_le (M := M) M.qL_nonneg hK.nonneg.2.2
    have h4 := mul_le_mul_of_nonneg_left (a1.trans b2) hδ
    rw [poolingValue, staticValue_pool]
    refine ⟨by linarith, fun h => ?_⟩
    have c1 : K.first.qi = M.qH := by
      by_contra hne
      linarith [(M.surplus.net M.θH).max_strict M.qH_spec hq hne]
    have h5 := (h2.1 (by rw [c1] at h1 ⊢; linarith)).1
    refine ⟨hK.pooled.2.trans c1, c1, h5, fun hδ' => ?_⟩
    have h6 : staticValue M M.qL M.qSB ≤ staticValue M K.second.qe K.second.qi := by
      by_contra hne
      push Not at hne
      linarith [mul_lt_mul_of_pos_left hne hδ']
    exact ⟨by by_contra hne; linarith [a3 hne], by by_contra hne; linarith [b4 hne]⟩
  have hbest : IsBest (Pooling M δ) (value M δ) (poolingContract M) :=
    ⟨hf, fun K hK => by rw [hv]; exact (hbound K hK).1⟩
  exact ⟨hbest, hv, fun K h => (hbound K h.1).2 (hv ▸ h.2 _ hf)⟩

variable (M)

/-- **(9.38)** (Laffont-Martimort, p. 341). Both `V(q̄*, q̄*)` and `V(q̲*, q̄*)` are at most
`V(q̲*, q̄^SB)`; strictly less if `q̄* > 0`. -/
theorem equation_9_38 : max (staticValue M M.qH M.qH) (staticValue M M.qL M.qH) ≤
      staticValue M M.qL M.qSB ∧
    (0 < M.qH → staticValue M M.qH M.qH < staticValue M M.qL M.qH ∧
      staticValue M M.qL M.qH < staticValue M M.qL M.qSB) := by
  have hH := M.qH_spec.1
  obtain ⟨a1, -, a3, -⟩ := staticValue_le (M := M) hH hH
  obtain ⟨-, b2, -, b4⟩ := staticValue_le (M := M) M.qL_nonneg hH
  exact ⟨max_le (a1.trans b2) b2, fun h => ⟨a3 (M.qH_lt_qL h).ne,
    b4 (BasicModel.claim_2_downward.2 h).ne'⟩⟩

/-- **(9.39)**: the critical discount factor. -/
noncomputable def criticalDiscount : ℝ :=
  (staticValue M M.qL M.qSB - staticValue M M.qH M.qH) /
    (staticValue M M.qL M.qSB - staticValue M M.qL M.qH)

/-- **Proposition 9.3** (Laffont-Martimort, p. 341). Assume `q̄* > 0`, without which (9.39) is
`0/0`. The threshold `δ₀` of (9.39) is positive. The best separating renegotiation-proof contract
gives the principal at least as much as the best pooling one iff `δ ≤ δ₀`, and strictly more iff `δ
< δ₀`. -/
theorem proposition_9_3 (hq : 0 < M.qH) : 0 < criticalDiscount M ∧
    ∀ δ, 0 ≤ δ → ∀ KS KP : LongContract, IsBest (Separating M δ) (value M δ) KS →
      IsBest (Pooling M δ) (value M δ) KP →
        (KP.value M δ ≤ KS.value M δ ↔ δ ≤ criticalDiscount M) ∧
          (KP.value M δ < KS.value M δ ↔ δ < criticalDiscount M) := by
  obtain ⟨h1, h2⟩ := (equation_9_38 M).2 hq
  have hd : 0 < staticValue M M.qL M.qSB - staticValue M M.qL M.qH := by linarith
  refine ⟨div_pos (by linarith) hd, fun δ hδ KS KP hS hP => ?_⟩
  have eS : KS.value M δ = separatingValue M δ := by
    rw [← (equation_9_35 hδ).2.1]
    exact le_antisymm ((equation_9_35 hδ).1.2 _ hS.1) (hS.2 _ (equation_9_35 hδ).1.1)
  have eP : KP.value M δ = poolingValue M δ := by
    rw [← (equation_9_37 hδ).2.1]
    exact le_antisymm ((equation_9_37 hδ).1.2 _ hP.1) (hP.2 _ (equation_9_37 hδ).1.1)
  rw [eS, eP, criticalDiscount, le_div_iff₀ hd, lt_div_iff₀ hd, separatingValue, poolingValue]
  constructor <;> constructor <;> intro h <;> linarith

/-- **The threshold exceeds one**: `δ₀ = 1 + (V(q̲*, q̄*) - V(q̄*, q̄*)) / (V(q̲*, q̄^SB) - V(q̲*,
q̄*)) > 1`. So for every discount factor `δ ≤ 1` separation is strictly better than pooling; pooling
can only be optimal when the second period is longer than the first (footnote 14, p. 341). -/
theorem proposition_9_3_threshold_gt_one (hq : 0 < M.qH) : 1 < criticalDiscount M ∧
    criticalDiscount M = 1 + (staticValue M M.qL M.qH - staticValue M M.qH M.qH) /
      (staticValue M M.qL M.qSB - staticValue M M.qL M.qH) ∧
    ∀ δ, 0 ≤ δ → δ ≤ 1 → poolingValue M δ < separatingValue M δ := by
  obtain ⟨h1, h2⟩ := (equation_9_38 M).2 hq
  have hd : 0 < staticValue M M.qL M.qSB - staticValue M M.qL M.qH := by linarith
  have h3 : 1 < criticalDiscount M := by
    rw [criticalDiscount, lt_div_iff₀ hd]; linarith
  refine ⟨h3, ?_, fun δ h0 hδ => ?_⟩
  · rw [criticalDiscount]
    field_simp
    ring
  · have h4 := hδ.trans_lt h3
    rw [criticalDiscount, lt_div_iff₀ hd] at h4
    simp only [poolingValue, separatingValue]
    linarith

/-- **Full commitment and renegotiation** (Laffont-Martimort, pp. 338-339). With full commitment the
repetition of the optimal static menu is optimal. If `q̄* > 0`, it is not renegotiation-proof once
the types are separated. If the inefficient type's second-period output is raised to the efficient
level with his rent kept at zero, the efficient type strictly prefers to lie in period 1 (`δ > 0`).
-/
theorem claim_9_full_commitment {δ : ℝ} (hδ : 0 ≤ δ) :
    IsBest (Commitment M δ) (value M δ) ⟨M.sbMenu, M.sbMenu⟩ ∧
      (0 < M.qH → ¬ Separating M δ ⟨M.sbMenu, M.sbMenu⟩ ∧
        (0 < δ → rentL M δ ⟨M.sbMenu, M.sbMenu⟩ <
          rentH M δ ⟨M.sbMenu, ⟨M.sbMenu.te, M.sbMenu.qe, M.θH * M.qH, M.qH⟩⟩ +
            M.Δθ * (M.qSB + δ * M.qH))) := by
  have hΔ := M.Δθ_pos
  have hS := M.qSB_spec.1
  have hSL := BasicModel.qSB_lt_qL (M := M)
  refine ⟨⟨⟨⟨⟨M.qL_nonneg, hS⟩, M.qL_nonneg, hS⟩, ?_, ?_, ?_, ?_⟩, fun K hK => ?_⟩,
    fun hq => ⟨fun h => ?_, fun hδ' => ?_⟩⟩
  · simp only [rentL, rentH, BasicModel.sbMenu]; apply le_of_eq; ring
  · simp only [rentL, rentH, BasicModel.sbMenu]
    have h1 := mul_le_mul_of_nonneg_left hSL.1 hΔ.le
    have h2 := mul_le_mul_of_nonneg_left h1 hδ
    linarith
  · simp only [rentH, BasicModel.sbMenu]; apply le_of_eq; ring
  · simp only [rentL, BasicModel.sbMenu]
    have h1 := mul_nonneg hΔ.le hS
    have h2 := mul_nonneg hδ h1
    linarith
  · have h1 := (value_le hK.equation_9_32 hK.equation_9_33).1
    obtain ⟨a1, -, -, -⟩ := staticValue_le (M := M) hK.nonneg.1.1 hK.nonneg.1.2
    obtain ⟨-, b2, -, -⟩ := staticValue_le (M := M) M.qL_nonneg hK.nonneg.1.2
    obtain ⟨c1, -, -, -⟩ := staticValue_le (M := M) hK.nonneg.2.1 hK.nonneg.2.2
    obtain ⟨-, d2, -, -⟩ := staticValue_le (M := M) M.qL_nonneg hK.nonneg.2.2
    have h2 := mul_le_mul_of_nonneg_left (c1.trans d2) hδ
    have h3 : value M δ ⟨M.sbMenu, M.sbMenu⟩ =
        staticValue M M.qL M.qSB + δ * staticValue M M.qL M.qSB := by
      simp only [value, staticValue_eq, BasicModel.payoff, Menu.payoff, BasicModel.sbMenu]
      ring
    rw [h3]
    linarith
  · have h1 := (separating_iff_outputs.1 h).2.2
    exact (BasicModel.claim_2_downward.2 hq).ne h1
  · have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (BasicModel.claim_2_downward.2 hq) hδ') hΔ
    simp only [rentL, rentH, BasicModel.sbMenu]
    linarith

end LongContract

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Partial revelation in the two-period model (Section 9.4, Remarks 1 and 2)

Laffont and Martimort, pp. 341-342. In period 1 the efficient type reveals himself with probability
`α` and otherwise takes the contract of the inefficient type, after which the principal updates his
belief to `ν(1-α)/(1-να)` and the menu for period 2 has to be renegotiation-proof at this belief.

* `PartialContract.Feasible`: this class of contracts, for a given `α`.
* `claim_9_partial_value`: the best contract for a given `α` and its value `partialValue M δ α`; the
  values for `α = 0` and `α = 1` are those of pooling and separation.
* `claim_9_partial_beats_pooling`: complete pooling is never optimal.
* `claim_9_partial_interior`: for `δ ≥ δ₀` every optimal `α` is strictly between `0` and `1`.
* `claim_9_partial_printed_false`: for a smaller `δ` complete separation can be the only optimum.
* `claim_9_revelation_speed`: the optimal `α` weakly decreases with `δ` (Remark 1).
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-- A long-term contract with partial revelation: outputs and total rent after revelation, the
first-period output and the second-period menu of the pool, and the first-period transfer of the
pool. -/
structure PartialContract where
  /-- First-period output after revelation. -/
  x1 : ℝ
  /-- Second-period output after revelation. -/
  x2 : ℝ
  /-- Total discounted transfer after revelation. -/
  tx : ℝ
  /-- First-period output of the pool. -/
  y1 : ℝ
  /-- First-period transfer of the pool. -/
  ty : ℝ
  /-- Second-period menu of the pool. -/
  m : Menu ℝ

/-- The belief after the pool's choice, by Bayes' rule. -/
noncomputable def poolBelief (ν α : ℝ) : ℝ := ν * (1 - α) / (1 - ν * α)

namespace PartialContract

variable (M : BasicModel) (δ α : ℝ) (K : PartialContract)

/-- The rent of the efficient type who reveals himself. -/
def rentReveal : ℝ := K.tx - M.θL * (K.x1 + δ * K.x2)

/-- The rent of the efficient type who joins the pool. -/
def rentJoin : ℝ := K.ty - M.θL * K.y1 + δ * (K.m.te - M.θL * K.m.qe)

/-- The rent of the inefficient type. -/
def rentHigh : ℝ := K.ty - M.θH * K.y1 + δ * (K.m.ti - M.θH * K.m.qi)

/-- Contracts that implement revelation with probability `α` (Laffont-Martimort, p. 342): the
efficient type is willing to reveal himself if `α > 0` and willing to join the pool if `α < 1`; the
inefficient type participates; the second-period output after revelation is efficient; the menu of
the pool is renegotiation-proof at the updated belief. -/
structure Feasible : Prop where
  nonneg : (0 ≤ K.x1 ∧ 0 ≤ K.x2) ∧ 0 ≤ K.y1
  reveal : 0 < α → K.rentJoin M δ ≤ K.rentReveal M δ
  join : α < 1 → K.rentReveal M δ ≤ K.rentJoin M δ
  high : 0 ≤ K.rentHigh M δ
  honest : K.rentReveal M δ - M.Δθ * (K.x1 + δ * K.x2) ≤ K.rentHigh M δ
  known : LongContract.KnownProof M M.θL K.x2 0
  pool : LongContract.BeliefProof M (poolBelief M.ν α) K.m

/-- The principal's payoff. -/
def value : ℝ :=
  M.ν * (α * (M.S K.x1 + δ * M.S K.x2 - K.tx) +
      (1 - α) * (M.S K.y1 - K.ty + δ * (M.S K.m.qe - K.m.te))) +
    (1 - M.ν) * (M.S K.y1 - K.ty + δ * (M.S K.m.qi - K.m.ti))

end PartialContract

namespace BasicModelPartial

variable (M : BasicModel)

/-- The virtual cost at the belief after the pool's choice. -/
noncomputable def poolCost (α : ℝ) : ℝ := M.θH + M.ν * (1 - α) / (1 - M.ν) * M.Δθ

/-- The virtual cost of the pool's first-period output. -/
noncomputable def firstCost (α : ℝ) : ℝ := M.θH + M.ν * α / (1 - M.ν * α) * M.Δθ

/-- The pool's first-period output. -/
noncomputable def q1 (α : ℝ) : ℝ := output M.S (firstCost M α)

/-- The inefficient type's second-period output. -/
noncomputable def q2 (α : ℝ) : ℝ := output M.S (poolCost M α)

/-- The value of period 1. -/
noncomputable def firstValue (α : ℝ) : ℝ :=
  M.ν * α * (M.S M.qL - M.θL * M.qL) +
    (1 - M.ν * α) * (M.S (q1 M α) - firstCost M α * q1 M α)

/-- The value of period 2. -/
noncomputable def secondValue (α : ℝ) : ℝ := LongContract.staticValue M M.qL (q2 M α)

/-- The value of the best contract with revelation probability `α`. -/
noncomputable def partialValue (δ α : ℝ) : ℝ := firstValue M α + δ * secondValue M α

variable {M} {α : ℝ}

theorem one_sub_mul_pos (h1 : α ≤ 1) : 0 < 1 - M.ν * α := by
  have h2 := M.ν_pos
  have h3 := M.ν_lt
  nlinarith

theorem poolBelief_mem (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 ≤ poolBelief M.ν α ∧ poolBelief M.ν α ≤ M.ν ∧ 1 - poolBelief M.ν α =
      (1 - M.ν) / (1 - M.ν * α) ∧ 0 < 1 - poolBelief M.ν α := by
  have h := one_sub_mul_pos (M := M) h1
  have h2 := M.ν_pos
  have h3 := M.one_sub_ν_pos
  have e : 1 - poolBelief M.ν α = (1 - M.ν) / (1 - M.ν * α) := by
    unfold poolBelief
    field_simp
    ring
  refine ⟨div_nonneg (mul_nonneg h2.le (by linarith)) h.le, ?_, e, e ▸ div_pos h3 h⟩
  unfold poolBelief
  rw [div_le_iff₀ h]
  nlinarith [mul_nonneg h2.le (mul_nonneg h0 h3.le)]

theorem firstCost_ge (h0 : 0 ≤ α) (h1 : α ≤ 1) : M.θH ≤ firstCost M α := by
  have := mul_nonneg (div_nonneg (mul_nonneg M.ν_pos.le h0) (one_sub_mul_pos (M := M) h1).le)
    M.Δθ_pos.le
  unfold firstCost
  linarith

theorem poolCost_mem (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    M.θH ≤ poolCost M α ∧ poolCost M α ≤ M.cV := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hΔ := M.Δθ_pos
  unfold poolCost BasicModel.cV
  constructor
  · have := mul_nonneg (div_nonneg (mul_nonneg hν.le (sub_nonneg.2 h1)) hν'.le) hΔ.le
    linarith
  · have h2 : M.ν * (1 - α) / (1 - M.ν) ≤ M.ν / (1 - M.ν) :=
      div_le_div_of_nonneg_right (by nlinarith) hν'.le
    linarith [mul_le_mul_of_nonneg_right h2 hΔ.le]

theorem q1_spec (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    OutputMax (fun x => M.S x - firstCost M α * x) (q1 M α) :=
  M.surplus.output_spec (M.attain_of_le (M.θ_lt.le.trans (firstCost_ge h0 h1)))

theorem q2_spec (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    OutputMax (fun x => M.S x - poolCost M α * x) (q2 M α) :=
  M.surplus.output_spec (M.attain_of_le (M.θ_lt.le.trans (poolCost_mem h0 h1).1))

/-- The second-period output of the inefficient type lies between `q̄^SB` and `q̄*`. -/
theorem q2_mem (h0 : 0 ≤ α) (h1 : α ≤ 1) : M.qSB ≤ q2 M α ∧ q2 M α ≤ M.qH :=
  ⟨M.surplus.output_anti (poolCost_mem h0 h1).2 (q2_spec h0 h1) M.qSB_spec,
    M.surplus.output_anti (poolCost_mem h0 h1).1 M.qH_spec (q2_spec h0 h1)⟩

/-- With no revelation the values are those of pooling, with complete revelation those of
separation. -/
theorem partialValue_ends (δ : ℝ) : partialValue M δ 0 = LongContract.poolingValue M δ ∧
    partialValue M δ 1 = LongContract.separatingValue M δ := by
  have hν' := M.one_sub_ν_pos.ne'
  have a1 : q1 M 0 = M.qH := by simp [q1, firstCost, BasicModel.qH]
  have a2 : q2 M 0 = M.qSB := by simp [q2, poolCost, BasicModel.qSB, BasicModel.cV]
  have a3 : q1 M 1 = M.qSB := by simp [q1, firstCost, BasicModel.qSB, BasicModel.cV]
  have a4 : q2 M 1 = M.qH := by simp [q2, poolCost, BasicModel.qH]
  constructor
  · rw [partialValue, firstValue, secondValue, a1, a2, LongContract.poolingValue,
      LongContract.staticValue_pool]
    simp [firstCost]
  · rw [partialValue, firstValue, secondValue, a3, a4, LongContract.separatingValue,
      LongContract.staticValue_virtual M M.qL M.qSB]
    simp [firstCost, BasicModel.cV]

/-- The period-1 objective of the pool: the virtual surplus with `firstCost`. -/
theorem firstValue_pool (h1 : α ≤ 1) (y : ℝ) :
    M.ν * (1 - α) * (M.S y - M.θL * y) + (1 - M.ν) * (M.S y - M.θH * y) - M.ν * M.Δθ * y =
      (1 - M.ν * α) * (M.S y - firstCost M α * y) := by
  have := (one_sub_mul_pos (M := M) h1).ne'
  unfold firstCost
  rw [BasicModel.Δθ]
  field_simp
  ring

/-- The period-2 objective at the belief of the pool. -/
theorem pool_objective (h0 : 0 ≤ α) (h1 : α ≤ 1) (y : ℝ) :
    (1 - poolBelief M.ν α) * (M.S y - M.θH * y) - poolBelief M.ν α * M.Δθ * y =
      (1 - poolBelief M.ν α) * (M.S y - poolCost M α * y) := by
  have h2 := (one_sub_mul_pos (M := M) h1).ne'
  have h3 := M.one_sub_ν_pos.ne'
  rw [(poolBelief_mem (M := M) h0 h1).2.2.1]
  unfold poolCost poolBelief
  field_simp
  ring

/-- **Renegotiation-proofness at the updated belief** forces the inefficient type's second-period
output up to at least the output that is optimal at that belief (Laffont-Martimort, p. 342). -/
theorem beliefProof_output (h0 : 0 ≤ α) (h1 : α ≤ 1) {m : Menu ℝ}
    (h : LongContract.BeliefProof M (poolBelief M.ν α) m) : q2 M α ≤ m.qi := by
  by_contra hc
  push Not at hc
  obtain ⟨b0, -, -, b1⟩ := poolBelief_mem (M := M) h0 h1
  obtain ⟨⟨⟨hz, hw⟩, ⟨i1, i2⟩, -⟩, hbest⟩ := h
  have hz' : 0 ≤ m.qe := hz
  have hw' : 0 ≤ m.qi := hw
  have hΔ := M.Δθ_pos
  have e : M.Δθ = M.θH - M.θL := rfl
  have hmon : m.qi ≤ m.qe := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hΔ]
  have hs := q2_spec (M := M) h0 h1
  have hgain := (M.surplus.net (poolCost M α)).max_strict hs hw' hc.ne
  have hgain' := mul_lt_mul_of_pos_left hgain b1
  rw [← pool_objective h0 h1, ← pool_objective h0 h1] at hgain'
  have hr : 0 ≤ poolBelief M.ν α * (M.Δθ * (q2 M α - m.qi)) :=
    mul_nonneg b0 (mul_nonneg hΔ.le (by linarith))
  -- the new output of the efficient type
  obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, q2 M α ≤ z ∧ M.S m.qe - M.θL * m.qe ≤ M.S z - M.θL * z ∧
      m.qe ≤ z := by
    rcases le_total (q2 M α) m.qe with h2 | h2
    · exact ⟨m.qe, h2, le_rfl, le_rfl⟩
    · have h3 := (q2_mem (M := M) h0 h1).2.trans M.claim_2_firstBest_order.1
      exact ⟨M.qL, h3, M.qL_spec.2 _ hz', h2.trans h3⟩
  set a := max (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi + M.Δθ * q2 M α) with ha
  have ha1 : a ≤ m.te - M.θL * m.qe + M.Δθ * (q2 M α - m.qi) := by
    refine max_le ?_ ?_
    · have := mul_nonneg hΔ.le (sub_nonneg.2 hc.le)
      linarith
    · rw [e]; linarith
  have h5 := hbest ⟨a + M.θL * z, z, m.ti - M.θH * m.qi + M.θH * q2 M α, q2 M α⟩ (by
      refine ⟨⟨hs.1.trans hz1, hs.1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · have h6 := le_max_right (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi + M.Δθ * q2 M α)
        rw [← ha, e] at h6
        simp only
        linarith
      · have h6 : a ≤ m.ti - M.θH * m.qi + M.Δθ * z := by
          refine max_le ?_ ?_
          · have := mul_le_mul_of_nonneg_left hz3 hΔ.le
            rw [e] at this ⊢
            linarith
          · linarith [mul_le_mul_of_nonneg_left hz1 hΔ.le]
        rw [e] at h6
        simp only
        linarith
      · have h6 := le_max_left (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi + M.Δθ * q2 M α)
        simp only
        linarith
      · simp only; linarith)
  simp only [Menu.payoff] at h5
  have h9 := mul_le_mul_of_nonneg_left hz2 b0
  have h10 := mul_le_mul_of_nonneg_left ha1 b0
  linarith

variable (M α) (δ : ℝ)

/-- The best contract with revelation probability `α`. -/
noncomputable def partialContract : PartialContract :=
  ⟨M.qL, M.qL, M.θL * (M.qL + δ * M.qL) + M.Δθ * (q1 M α + δ * q2 M α), q1 M α, M.θH * q1 M α,
    ⟨M.Δθ * q2 M α + M.θL * M.qL, M.qL, M.θH * q2 M α, q2 M α⟩⟩

variable {M α δ}

/-- The pool's menu of the best contract is renegotiation-proof at the updated belief. -/
theorem partialMenu_proof (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    LongContract.BeliefProof M (poolBelief M.ν α) (partialContract M α δ).m := by
  obtain ⟨b0, -, -, b1⟩ := poolBelief_mem (M := M) h0 h1
  have hΔ := M.Δθ_pos
  have hs := q2_spec (M := M) h0 h1
  have h3 := (q2_mem (M := M) h0 h1).2.trans M.claim_2_firstBest_order.1
  refine ⟨⟨⟨M.qL_nonneg, hs.1⟩, ⟨?_, ?_⟩, le_rfl, le_rfl⟩, ?_⟩
  · simp only [partialContract, BasicModel.Δθ]; apply le_of_eq; ring
  · have := mul_le_mul_of_nonneg_left h3 hΔ.le
    simp only [partialContract]
    rw [BasicModel.Δθ] at this ⊢
    linarith
  · rintro m' ⟨⟨hz, hw⟩, ⟨i1, -⟩, p1, p2⟩
    simp only [partialContract] at i1 p1 p2
    have e : M.Δθ = M.θH - M.θL := rfl
    have h4 : M.Δθ * m'.qi ≤ m'.te - M.θL * m'.qe := by rw [e]; linarith
    have h5 : 0 ≤ m'.ti - M.θH * m'.qi := by linarith
    have h6 := M.qL_spec.2 _ hz
    have h7 := mul_le_mul_of_nonneg_left (hs.2 _ hw) b1.le
    simp only at h6 h7
    rw [← pool_objective h0 h1, ← pool_objective h0 h1] at h7
    have h8 := mul_le_mul_of_nonneg_left h4 b0
    have h9 := mul_le_mul_of_nonneg_left h6 b0
    have h10 := mul_nonneg b1.le h5
    simp only [Menu.payoff, partialContract]
    linarith

/-- **The best contract with partial revelation** (Laffont-Martimort, p. 342). For every `α ∈ [0,
1]`, `partialContract M α δ` is feasible with revelation probability `α`, gives `partialValue M δ
α`, and no feasible contract with this probability gives more. The efficient type is indifferent
between revealing himself and joining the pool. -/
theorem claim_9_partial_value (hδ : 0 ≤ δ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (partialContract M α δ).Feasible M δ α ∧
      (partialContract M α δ).value M δ α = partialValue M δ α ∧
      (partialContract M α δ).rentReveal M δ = (partialContract M α δ).rentJoin M δ ∧
      ∀ K : PartialContract, K.Feasible M δ α → K.value M δ α ≤ partialValue M δ α := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hΔ := M.Δθ_pos
  have hs1 := q1_spec (M := M) h0 h1
  have hs2 := q2_spec (M := M) h0 h1
  have m2 := q2_mem (M := M) h0 h1
  have hHL := M.claim_2_firstBest_order.1
  have m1 : q1 M α ≤ M.qH := M.surplus.output_anti (firstCost_ge h0 h1) M.qH_spec hs1
  have hval : ∀ y w, M.ν * (α * ((M.S M.qL - M.θL * M.qL) + δ * (M.S M.qL - M.θL * M.qL)) +
        (1 - α) * ((M.S y - M.θL * y) + δ * (M.S M.qL - M.θL * M.qL))) +
      (1 - M.ν) * ((M.S y - M.θH * y) + δ * (M.S w - M.θH * w)) - M.ν * M.Δθ * (y + δ * w) =
      M.ν * α * (M.S M.qL - M.θL * M.qL) + (1 - M.ν * α) * (M.S y - firstCost M α * y) +
        δ * LongContract.staticValue M M.qL w := by
    intro y w
    rw [← firstValue_pool h1, LongContract.staticValue_eq]
    ring
  have hrent : (partialContract M α δ).rentReveal M δ = (partialContract M α δ).rentJoin M δ := by
    simp only [PartialContract.rentReveal, PartialContract.rentJoin, partialContract,
      BasicModel.Δθ]
    ring
  refine ⟨⟨⟨⟨M.qL_nonneg, M.qL_nonneg⟩, hs1.1⟩, fun _ => hrent.ge, fun _ => hrent.le, ?_, ?_,
    (claim_6_efficient_bargaining le_rfl M.qL_nonneg).1.2 rfl, partialMenu_proof h0 h1⟩, ?_, hrent,
    ?_⟩
  · simp only [PartialContract.rentHigh, partialContract]; apply le_of_eq; ring
  · simp only [PartialContract.rentHigh, PartialContract.rentReveal, partialContract]
    have h2 := mul_le_mul_of_nonneg_left (m1.trans hHL) hΔ.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (m2.2.trans hHL) hδ) hΔ.le
    linarith
  · rw [partialValue, firstValue, secondValue, ← hval]
    simp only [PartialContract.value, partialContract, BasicModel.Δθ]
    ring
  · intro K hK
    have hx1 := M.qL_spec.2 _ hK.nonneg.1.1
    have hx2 := M.qL_spec.2 _ hK.nonneg.1.2
    have hz := M.qL_spec.2 _ hK.pool.1.1.1
    have hw := beliefProof_output h0 h1 hK.pool
    have i1 := hK.pool.1.2.1.1
    have hh := hK.high
    have hA : α * K.rentJoin M δ ≤ α * K.rentReveal M δ := by
      rcases h0.eq_or_lt with e | e
      · rw [← e]; simp
      · exact mul_le_mul_of_nonneg_left (hK.reveal e) h0
    have hJ : K.rentHigh M δ + M.Δθ * (K.y1 + δ * K.m.qi) ≤ K.rentJoin M δ := by
      have := mul_le_mul_of_nonneg_left i1 hδ
      simp only [PartialContract.rentHigh, PartialContract.rentJoin, BasicModel.Δθ]
      linarith
    have hy := mul_le_mul_of_nonneg_left (hs1.2 _ hK.nonneg.2) (one_sub_mul_pos (M := M) h1).le
    have hW : LongContract.staticValue M M.qL K.m.qi ≤
        LongContract.staticValue M M.qL (q2 M α) := by
      simp only [LongContract.staticValue_virtual]
      rcases hw.eq_or_lt with e | e
      · rw [e]
      · have := mul_lt_mul_of_pos_left ((M.surplus.net M.cV).lt_of_max_lt M.qSB_spec m2.1 e) hν'
        linarith
    have hW' := mul_le_mul_of_nonneg_left hW hδ
    have hv : K.value M δ α = M.ν * (α * ((M.S K.x1 - M.θL * K.x1) +
          δ * (M.S K.x2 - M.θL * K.x2) - K.rentReveal M δ) +
        (1 - α) * ((M.S K.y1 - M.θL * K.y1) + δ * (M.S K.m.qe - M.θL * K.m.qe) -
          K.rentJoin M δ)) + (1 - M.ν) * ((M.S K.y1 - M.θH * K.y1) +
            δ * (M.S K.m.qi - M.θH * K.m.qi) - K.rentHigh M δ) := by
      simp only [PartialContract.value, PartialContract.rentReveal, PartialContract.rentJoin,
        PartialContract.rentHigh]
      ring
    have h2 := hval K.y1 K.m.qi
    simp only at hx1 hx2 hz hy
    have b1 := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hν.le h0)
    have b2 := mul_le_mul_of_nonneg_left hx2 (mul_nonneg (mul_nonneg hν.le h0) hδ)
    have b3 := mul_le_mul_of_nonneg_left hz
      (mul_nonneg (mul_nonneg hν.le (sub_nonneg.2 h1)) hδ)
    have b4 := mul_le_mul_of_nonneg_left hA hν.le
    have b5 := mul_le_mul_of_nonneg_left hJ hν.le
    rw [hv, partialValue, firstValue, secondValue]
    linarith

/-- **Complete pooling is never optimal** (Laffont-Martimort, p. 342): if `q̄* > 0`, a small
probability of revelation gives the principal more than the best pooling contract. The gain in
period 1 is of the order of `α`, the loss in period 2 of smaller order. -/
theorem claim_9_partial_beats_pooling (hq : 0 < M.qH) (hδ : 0 ≤ δ) :
    ∃ α, 0 < α ∧ α < 1 ∧ partialValue M δ 0 < partialValue M δ α := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hΔ := M.Δθ_pos
  set G := (M.S M.qL - M.θL * M.qL) - (M.S M.qH - M.θL * M.qH) with hG
  have hG0 : 0 < G := sub_pos.2
    ((M.surplus.net M.θL).max_strict M.qL_spec M.qH_spec.1 (M.qH_lt_qL hq).ne)
  -- second-period outputs converge to the second best
  have hc : Filter.Tendsto (poolCost M) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.cV) := by
    have h1 : Continuous (poolCost M) := by unfold poolCost; fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [poolCost, BasicModel.cV] using h2
  have hI : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT one_pos
  have hlim : Filter.Tendsto (q2 M) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.qSB) :=
    M.surplus.output_tendsto hc (Filter.eventually_of_mem hI fun a ha => q2_spec ha.1.le ha.2.le)
      M.qSB_spec
  have hlim2 : Filter.Tendsto (fun a => δ * (M.Δθ * (q2 M a - M.qSB)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((hlim.sub_const M.qSB).const_mul M.Δθ).const_mul δ
  obtain ⟨a, ha1, ha2⟩ := ((hlim2.eventually (gt_mem_nhds hG0)).and
    (Filter.eventually_of_mem hI fun _ h => h)).exists
  refine ⟨a, ha2.1, ha2.2, ?_⟩
  have hs1 := q1_spec (M := M) ha2.1.le ha2.2.le
  have hs2 := q2_spec (M := M) ha2.1.le ha2.2.le
  have h1 := mul_le_mul_of_nonneg_left (hs1.2 M.qH M.qH_spec.1)
    (one_sub_mul_pos (M := M) ha2.2.le).le
  simp only at h1
  rw [← firstValue_pool ha2.2.le] at h1
  have h2 := mul_le_mul_of_nonneg_left (hs2.2 M.qSB M.qSB_spec.1) hν'.le
  have e : ∀ y, (1 - M.ν) * (M.S y - poolCost M a * y) =
      (1 - M.ν) * (M.S y - M.cV * y) + M.ν * a * M.Δθ * y := by
    intro y
    unfold poolCost BasicModel.cV
    field_simp
    ring
  simp only [e] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hδ
  have h4 := mul_lt_mul_of_pos_left ha1 (mul_pos hν ha2.1)
  rw [(partialValue_ends δ).1, partialValue, firstValue, secondValue, LongContract.poolingValue,
    LongContract.staticValue_pool, LongContract.staticValue_virtual,
    LongContract.staticValue_virtual]
  rw [hG, BasicModel.Δθ] at h4
  rw [BasicModel.Δθ] at h1 h3
  linarith

theorem partialValue_continuousOn (δ : ℝ) :
    ContinuousOn (partialValue M δ) (Set.Icc 0 1) := by
  have c1 : ContinuousOn (firstCost M) (Set.Icc 0 1) := by
    unfold firstCost
    refine continuousOn_const.add (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => ?_) continuousOn_const)
    exact (one_sub_mul_pos (M := M) hx.2).ne'
  have c2 : ContinuousOn (poolCost M) (Set.Icc 0 1) := by
    unfold poolCost; fun_prop
  have k1 : ContinuousOn (q1 M) (Set.Icc 0 1) := fun x hx =>
    M.surplus.output_tendsto (c1 x hx)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha => q1_spec ha.1 ha.2)
      (q1_spec hx.1 hx.2)
  have k2 : ContinuousOn (q2 M) (Set.Icc 0 1) := fun x hx =>
    M.surplus.output_tendsto (c2 x hx)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha => q2_spec ha.1 ha.2)
      (q2_spec hx.1 hx.2)
  have s1 := M.surplus.cont.comp k1 fun x hx => Set.mem_Ici.2 (q1_spec hx.1 hx.2).1
  have s2 := M.surplus.cont.comp k2 fun x hx => Set.mem_Ici.2 (q2_spec hx.1 hx.2).1
  unfold partialValue firstValue secondValue LongContract.staticValue
  refine ContinuousOn.add (ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
    (s1.sub (c1.mul k1)))) (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul ((s2.sub (continuousOn_const.mul k2)).sub
        (continuousOn_const.mul k2)))))

/-- **Randomization is optimal when pooling is at least as good as separation** (Laffont-Martimort,
p. 342). An optimal probability of revelation exists for every `δ ≥ 0`, it is never `0`, and for
`δ ≥ δ₀` it lies strictly between `0` and `1`: the efficient type must randomize. -/
theorem claim_9_partial_interior (hq : 0 < M.qH) (hδ : 0 ≤ δ) :
    (∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ β ≤ partialValue M δ α) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, (∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ β ≤ partialValue M δ α) →
        0 < α ∧ (LongContract.criticalDiscount M ≤ δ → α < 1) := by
  obtain ⟨b, hb0, hb1, hb⟩ := claim_9_partial_beats_pooling (M := M) hq hδ
  constructor
  · obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
      (partialValue_continuousOn (M := M) δ)
    exact ⟨a, ha, fun β hβ => hmax hβ⟩
  · intro α hα hmax
    have h1 := hmax b ⟨hb0.le, hb1.le⟩
    refine ⟨?_, fun hc => ?_⟩
    · rcases hα.1.eq_or_lt with e | e
      · rw [← e] at h1; linarith
      · exact e
    · rcases hα.2.eq_or_lt with e | e
      · exfalso
        obtain ⟨h2, h3⟩ := (LongContract.equation_9_38 M).2 hq
        rw [LongContract.criticalDiscount, div_le_iff₀ (by linarith)] at hc
        rw [e, (partialValue_ends δ).2] at h1
        rw [(partialValue_ends δ).1] at hb
        simp only [LongContract.poolingValue, LongContract.separatingValue] at h1 hb
        linarith
      · exact e

/-- The value of period 1 increases strictly with the probability of revelation. -/
theorem firstValue_strictMono (hq : 0 < M.qH) {α' : ℝ} (h0 : 0 ≤ α) (h : α < α') (h1 : α' ≤ 1) :
    firstValue M α < firstValue M α' := by
  have hs := q1_spec (M := M) h0 (h.le.trans h1)
  have hs' := q1_spec (M := M) (h0.trans h.le) h1
  have m1 := M.surplus.output_anti (firstCost_ge h0 (h.le.trans h1)) M.qH_spec hs
  have h2 := mul_le_mul_of_nonneg_left (hs'.2 (q1 M α) hs.1) (one_sub_mul_pos (M := M) h1).le
  simp only at h2
  rw [← firstValue_pool h1] at h2
  have h3 := (M.surplus.net M.θL).max_strict M.qL_spec hs.1 (m1.trans_lt (M.qH_lt_qL hq)).ne
  have h4 := mul_lt_mul_of_pos_left h3 (mul_pos M.ν_pos (sub_pos.2 h))
  unfold firstValue
  rw [← firstValue_pool (h.le.trans h1)]
  linarith

/-- **Remark 1** (Laffont-Martimort, p. 341): revelation is slower the larger the discount factor.
If `q̄* > 0`, `α` is an optimal probability of revelation for `δ` and `α'` one for `δ' > δ`, then
`α' ≤ α`. -/
theorem claim_9_revelation_speed (hq : 0 < M.qH) {δ' α' : ℝ} (hδ : δ < δ')
    (h : α ∈ Set.Icc (0 : ℝ) 1) (h' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ β ≤ partialValue M δ α)
    (hm' : ∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ' β ≤ partialValue M δ' α') : α' ≤ α := by
  by_contra hc
  push Not at hc
  have h1 := hm α' h'
  have h2 := hm' α h
  unfold partialValue at h1 h2
  have h3 : secondValue M α ≤ secondValue M α' := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hcost : poolCost M α' < poolCost M α := by
    have h4 : M.ν * (1 - α') / (1 - M.ν) < M.ν * (1 - α) / (1 - M.ν) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) M.ν_pos) M.one_sub_ν_pos
    unfold poolCost
    linarith [mul_lt_mul_of_pos_right h4 M.Δθ_pos]
  have m1 := q2_mem (M := M) h.1 h.2
  have hs := q2_spec (M := M) h.1 h.2
  have hs' := q2_spec (M := M) h'.1 h'.2
  have h5 : q2 M α < q2 M α' := by
    refine lt_of_le_of_ne (M.surplus.output_anti hcost.le hs' hs) fun he => ?_
    have h7 : secondValue M α = secondValue M α' := by rw [secondValue, secondValue, he]
    have h8 := firstValue_strictMono hq h.1 hc h'.2
    rw [h7] at h1
    linarith
  have h6 := mul_lt_mul_of_pos_left ((M.surplus.net M.cV).lt_of_max_lt M.qSB_spec m1.1 h5)
    M.one_sub_ν_pos
  simp only [secondValue, LongContract.staticValue_virtual] at h3
  linarith

/-- **"It is optimal to randomize" is not true for every `δ`** (Laffont-Martimort, p. 342). In the
example of Chapter 2 with `ν = 1/2`, for every `δ ≤ 1` complete separation gives strictly more than
any smaller probability of revelation. -/
theorem claim_9_partial_printed_false {δ α : ℝ} (hδ1 : δ ≤ 1) (h0 : 0 ≤ α)
    (h1 : α < 1) :
    partialValue (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) δ α <
      partialValue (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) δ 1 := by
  set N := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num) with hN
  have hout : ∀ c : ℝ, 0 < c → output N.S c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have hS : ∀ c : ℝ, 0 < c → N.S (1 / c ^ 2) = 2 / c := by
    intro c hc
    have : N.S (1 / c ^ 2) = 2 * √(1 / c ^ 2) := rfl
    rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc.le]
    ring
  have hν : N.ν = 1 / 2 := rfl
  have hL : N.θL = 1 := rfl
  have hH : N.θH = 2 := rfl
  have hW : N.S N.qL - N.θL * N.qL = 1 := by
    rw [BasicModel.qL, hL, hout 1 one_pos, hS 1 one_pos]; norm_num
  have hA : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → firstValue N a = 2 / (4 - a) := by
    intro a ha0 ha1
    have h2 : (0 : ℝ) < 2 - a := by linarith
    have h4 : (0 : ℝ) < 4 - a := by linarith
    have e : firstCost N a = (4 - a) / (2 - a) := by
      rw [firstCost, BasicModel.Δθ, hν, hL, hH]
      field_simp
      ring
    have hc : 0 < firstCost N a := e ▸ div_pos h4 h2
    rw [firstValue, hW, hν, q1, hout _ hc, hS _ hc, e]
    field_simp
    ring
  have hB : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      secondValue N a = 1 / 2 + 1 / 2 * (2 / (3 - a) - 3 / (3 - a) ^ 2) := by
    intro a ha0 ha1
    have h3 : (0 : ℝ) < 3 - a := by linarith
    have e : poolCost N a = 3 - a := by
      rw [poolCost, BasicModel.Δθ, hν, hL, hH]; ring
    rw [secondValue, LongContract.staticValue_eq, hW, q2, e, hout _ h3, hS _ h3, BasicModel.Δθ, hν,
      hL, hH]
    field_simp
    ring
  unfold partialValue
  rw [hA α h0 h1.le, hA 1 zero_le_one le_rfl, hB α h0 h1.le, hB 1 zero_le_one le_rfl]
  have h3 : (0 : ℝ) < 3 - α := by linarith
  have h4 : (0 : ℝ) < 4 - α := by linarith
  have e1 : 2 / (4 - (1 : ℝ)) - 2 / (4 - α) = 2 * (1 - α) / (3 * (4 - α)) := by
    field_simp
    ring
  have e2 : (2 / (3 - α) - 3 / (3 - α) ^ 2) - (2 / (3 - 1) - 3 / (3 - (1 : ℝ)) ^ 2) =
      (1 - α) * (3 + α) / (4 * (3 - α) ^ 2) := by
    field_simp
    ring
  have hx : 0 < 1 - α := by linarith
  have k1 : (1 - α) / 6 ≤ 2 * (1 - α) / (3 * (4 - α)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have k2 : (1 - α) * (3 + α) / (4 * (3 - α) ^ 2) ≤ (1 - α) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 3 + α ≤ (3 - α) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hx.le]
  have k3 : 0 ≤ (1 - α) * (3 + α) / (4 * (3 - α) ^ 2) := by positivity
  have k4 := mul_le_mul_of_nonneg_right hδ1 k3
  rw [← e2] at k2 k4
  generalize 2 / (3 - α) - 3 / (3 - α) ^ 2 = u at *
  generalize 2 / (3 - 1) - 3 / (3 - (1 : ℝ)) ^ 2 = v at *
  nlinarith

end BasicModelPartial

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The renegotiation-proofness principle (Section 9.4, footnote 12)

Laffont and Martimort, p. 338: the principal loses nothing by offering only contracts that will not
be renegotiated. The draft states this without a model. Here is a two-period game and a proof.

**The game.** The types, the prior and the surplus are those of `BasicModel`.
1. A contract `OptionContract I` has finitely many options `i : I`. Option `i` gives the output
   `q i` and the transfer `t i` in period 1 and promises a menu for period 2, any set of pairs
   `(transfer, output)`. Each type chooses an option, possibly at random.
2. The principal observes the option, has the belief `β i`, and offers a new menu, any finite set;
   the empty set means that he does not renegotiate. Each type keeps the promised menu or accepts
   the new one, and then chooses a pair in the menu that he has.

**Equilibrium** (`OptionContract.IsEquilibrium`, a perfect Bayesian equilibrium). Beliefs follow
Bayes' rule after every option that is chosen with positive probability and are arbitrary after the
others; the principal's offer is optimal after every option; each type's reply is optimal after
every offer; each type chooses only options that are best for him; and both types participate.

**Choices that the draft leaves open.**
* Ties of the agent may be broken in any way, on and off the path, for or against the principal.
* The two types reply separately, so an offer may be accepted by one type only.
* Offers and replies in period 2 are deterministic; only the choice of the option in period 1 may
  be random.

**Results.**
* `stage_beliefProof`: the outcome of the renegotiation stage cannot be improved upon at the current
  belief, in the sense of `LongContract.BeliefProof`. This is derived from the optimality of the
  offer.
* `OptionContract.footnote_9_12`: the principle. `OptionContract.claim_9_no_loss`: the principal's
  possible payoffs with all contracts and with renegotiation-proof contracts are the same set.
* `OptionContract.proof_of_noRenegotiation`, `OptionContract.option_equilibrium`: a contract has an
  equilibrium without renegotiation only if it is renegotiation-proof; and conversely, given the
  reports.

The module `RenegotiationClasses` applies this to the contracts of Section 9.4.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-! ### The renegotiation stage -/

/-- The payoff of the type `θ` from the pair `x = (transfer, output)`. -/
def typeRent (θ : ℝ) (x : ℝ × ℝ) : ℝ := x.1 - θ * x.2

/-- The replies of the two types to an offer: whether each accepts, and the pair that he chooses. -/
structure StageReply where
  /-- Whether the efficient type accepts the offer. -/
  acceptL : Bool
  /-- Whether the inefficient type accepts the offer. -/
  acceptH : Bool
  /-- The pair chosen by the efficient type. -/
  xL : ℝ × ℝ
  /-- The pair chosen by the inefficient type. -/
  xH : ℝ × ℝ

/-- The pairs that result, written as a menu. -/
def StageReply.outcome (ρ : StageReply) : Menu ℝ := ⟨ρ.xL.1, ρ.xL.2, ρ.xH.1, ρ.xH.2⟩

/-- Possible offers: finitely many pairs with nonnegative outputs, possibly none. -/
def StageOffer (O : Set (ℝ × ℝ)) : Prop := O.Finite ∧ ∀ x ∈ O, 0 ≤ x.2

/-- A best reply of the type `θ` with the promised menu `A` and the offer `O`: the pair belongs to
the menu that he has after accepting (`a = true`) or not, and no pair in either menu is better for
him. -/
def BestReply (θ : ℝ) (A O : Set (ℝ × ℝ)) (a : Bool) (x : ℝ × ℝ) : Prop :=
  x ∈ (if a then O else A) ∧ ∀ y ∈ A ∪ O, typeRent θ y ≤ typeRent θ x

variable (M : BasicModel)

/-- **Equilibrium of the renegotiation stage** at the belief `b` and the promised menu `A`: `O` is
the offer and `ρ` the replies to every possible offer. Replies are optimal, and so is the offer. -/
structure StageEq (b : ℝ) (A O : Set (ℝ × ℝ)) (ρ : Set (ℝ × ℝ) → StageReply) : Prop where
  offer : StageOffer O
  low : ∀ O', StageOffer O' → BestReply M.θL A O' (ρ O').acceptL (ρ O').xL
  high : ∀ O', StageOffer O' → BestReply M.θH A O' (ρ O').acceptH (ρ O').xH
  best : ∀ O', StageOffer O' →
    Menu.payoff M.S M.S b (ρ O').outcome ≤ Menu.payoff M.S M.S b (ρ O).outcome

variable {M}

theorem BestReply.mem {θ : ℝ} {A O : Set (ℝ × ℝ)} {a : Bool} {x : ℝ × ℝ}
    (h : BestReply θ A O a x) : x ∈ A ∪ O := by
  have := h.1
  cases a
  · exact Or.inl this
  · exact Or.inr this

theorem stage_payoff (b : ℝ) (m : Menu ℝ) :
    Menu.payoff M.S M.S b m = b * (M.S m.qe - m.te) + (1 - b) * (M.S m.qi - m.ti) := rfl

/-- The menus over which `LongContract.BeliefProof` maximises. -/
theorem stage_feasible_iff {uL uH : ℝ} {m : Menu ℝ} :
    Menu.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost uL uH) m ↔
      (0 ≤ m.qe ∧ 0 ≤ m.qi) ∧
        (typeRent M.θL (m.ti, m.qi) ≤ typeRent M.θL (m.te, m.qe) ∧
          typeRent M.θH (m.te, m.qe) ≤ typeRent M.θH (m.ti, m.qi)) ∧
        uL ≤ typeRent M.θL (m.te, m.qe) ∧ uH ≤ typeRent M.θH (m.ti, m.qi) := Iff.rfl

/-- Best replies to any offer form an incentive compatible menu. -/
theorem reply_feasible {A O : Set (ℝ × ℝ)} (hA : ∀ x ∈ A, 0 ≤ x.2) (hO : StageOffer O)
    {ρ : StageReply} (hL : BestReply M.θL A O ρ.acceptL ρ.xL)
    (hH : BestReply M.θH A O ρ.acceptH ρ.xH) {uL uH : ℝ} (h1 : uL ≤ typeRent M.θL ρ.xL)
    (h2 : uH ≤ typeRent M.θH ρ.xH) :
    Menu.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost uL uH)
      ρ.outcome := by
  have hn : ∀ x ∈ A ∪ O, 0 ≤ x.2 := fun x hx => hx.elim (hA x) (hO.2 x)
  exact stage_feasible_iff.2 ⟨⟨hn _ hL.mem, hn _ hH.mem⟩, ⟨hL.2 _ hH.mem, hH.2 _ hL.mem⟩, h1, h2⟩

/-- **Strict incentives at a small cost.** For every incentive compatible menu `m` and all small
`ε > 0` there is an offer such that each type, if his alternatives are not better than his pair in
`m`, must take the intended pair of the offer; it costs the principal at most `2 ε` more
than `m`. -/
theorem strict_offer {m : Menu ℝ}
    (h1 : typeRent M.θL (m.ti, m.qi) ≤ typeRent M.θL (m.te, m.qe))
    (h2 : typeRent M.θH (m.te, m.qe) ≤ typeRent M.θH (m.ti, m.qi)) :
    ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε < ε0 → ∃ eL eH, (0 < eL ∧ eL ≤ 2 * ε) ∧ (0 < eH ∧ eH ≤ 2 * ε) ∧
      ((m.te + eL, m.qe) = (m.ti + eH, m.qi) ∨
        (typeRent M.θL (m.ti + eH, m.qi) < typeRent M.θL (m.te + eL, m.qe) ∧
          typeRent M.θH (m.te + eL, m.qe) < typeRent M.θH (m.ti + eH, m.qi))) := by
  unfold typeRent at h1 h2 ⊢
  simp only at h1 h2 ⊢
  rcases h2.lt_or_eq with h3 | h3
  · refine ⟨(m.ti - M.θH * m.qi) - (m.te - M.θH * m.qe), by linarith, fun ε he hlt => ?_⟩
    exact ⟨2 * ε, ε, ⟨by linarith, le_rfl⟩, ⟨he, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
  · rcases h1.lt_or_eq with h4 | h4
    · refine ⟨(m.te - M.θL * m.qe) - (m.ti - M.θL * m.qi), by linarith, fun ε he hlt => ?_⟩
      exact ⟨ε, 2 * ε, ⟨he, by linarith⟩, ⟨by linarith, le_rfl⟩,
        Or.inr ⟨by linarith, by linarith⟩⟩
    · have h5 : (M.θH - M.θL) * (m.qe - m.qi) = 0 := by linarith
      have h6 : m.qe = m.qi := by
        have := (mul_eq_zero.1 h5).resolve_left (sub_pos.2 M.θ_lt).ne'
        linarith
      have h7 : m.te = m.ti := by rw [h6] at h3; linarith
      refine ⟨1, one_pos, fun ε he _ => ⟨ε, ε, ⟨he, by linarith⟩, ⟨he, by linarith⟩, Or.inl ?_⟩⟩
      rw [h6, h7]

/-- **The outcome of the renegotiation stage is renegotiation-proof.** At any belief, whatever the
promised menu and however the agent breaks ties, no incentive compatible menu that leaves both types
at least their equilibrium rents gives the principal more than the outcome of the stage. Otherwise
he could offer it with slightly higher transfers that make all choices strict. -/
theorem stage_beliefProof {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) {A O : Set (ℝ × ℝ)}
    (hA : ∀ x ∈ A, 0 ≤ x.2) {ρ : Set (ℝ × ℝ) → StageReply} (h : StageEq M b A O ρ) :
    LongContract.BeliefProof M b (ρ O).outcome := by
  have hLO := h.low O h.offer
  have hHO := h.high O h.offer
  refine ⟨reply_feasible hA h.offer hLO hHO le_rfl le_rfl, fun m hm => ?_⟩
  obtain ⟨hq, ⟨hic1, hic2⟩, hr1, hr2⟩ := stage_feasible_iff.1 hm
  change typeRent M.θL (ρ O).xL ≤ _ at hr1
  change typeRent M.θH (ρ O).xH ≤ _ at hr2
  obtain ⟨ε0, hε0, hoff⟩ := strict_offer hic1 hic2
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, he, heε, heη⟩ : ∃ ε, 0 < ε ∧ ε < ε0 ∧ 2 * ε ≤ η := by
    refine ⟨min (ε0 / 2) (η / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · linarith [min_le_right (ε0 / 2) (η / 2)]
  obtain ⟨eL, eH, ⟨hL0, hL1⟩, ⟨hH0, hH1⟩, hcase⟩ := hoff ε he heε
  set yL : ℝ × ℝ := (m.te + eL, m.qe) with hyL
  set yH : ℝ × ℝ := (m.ti + eH, m.qi) with hyH
  have hO' : StageOffer {yL, yH} := by
    refine ⟨Set.toFinite _, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact hq.1
    · exact hq.2
  have hgL : typeRent M.θL (ρ O).xL < typeRent M.θL yL := by
    refine hr1.trans_lt ?_
    simp only [typeRent, hyL]; linarith
  have hgH : typeRent M.θH (ρ O).xH < typeRent M.θH yH := by
    refine hr2.trans_lt ?_
    simp only [typeRent, hyH]; linarith
  have hL := h.low _ hO'
  have hH := h.high _ hO'
  have hxL : (ρ {yL, yH}).xL = yL := by
    have h1 := hL.2 yL (Or.inr (Or.inl rfl))
    rcases hL.mem with h2 | h2 | h2
    · linarith [hLO.2 _ (Or.inl h2)]
    · exact h2
    · rcases hcase with h3 | h3
      · exact h2.trans h3.symm
      · rw [Set.mem_singleton_iff.1 h2] at h1
        exact absurd h3.1 h1.not_gt
  have hxH : (ρ {yL, yH}).xH = yH := by
    have h1 := hH.2 yH (Or.inr (Or.inr rfl))
    rcases hH.mem with h2 | h2 | h2
    · linarith [hHO.2 _ (Or.inl h2)]
    · rcases hcase with h3 | h3
      · exact h2.trans h3
      · rw [h2] at h1
        exact absurd h3.2 h1.not_gt
    · exact h2
  have h1 := h.best _ hO'
  have ho : (ρ {yL, yH}).outcome = ⟨m.te + eL, m.qe, m.ti + eH, m.qi⟩ := by
    unfold StageReply.outcome
    rw [hxL, hxH]
  rw [ho, stage_payoff] at h1
  rw [stage_payoff]
  have h2 := mul_le_mul_of_nonneg_left hL1 hb.1
  have h3 := mul_le_mul_of_nonneg_left hH1 (sub_nonneg.2 hb.2)
  have h4 : b * (M.S m.qe - (m.te + eL)) + (1 - b) * (M.S m.qi - (m.ti + eH)) ≤
      Menu.payoff M.S M.S b (ρ O).outcome := h1
  linarith

/-- A best reply to a finite offer exists if the promised menu has a best pair. -/
theorem bestReply_exists {θ : ℝ} {A O : Set (ℝ × ℝ)} (hO : StageOffer O) {a : ℝ × ℝ} (ha : a ∈ A)
    (hmax : ∀ y ∈ A, typeRent θ y ≤ typeRent θ a) : ∃ d x, BestReply θ A O d x := by
  rcases O.eq_empty_or_nonempty with rfl | hne
  · exact ⟨false, a, ha, fun y hy => hy.elim (hmax y) fun h => h.elim⟩
  · obtain ⟨o, ho, homax⟩ := Set.exists_max_image O (typeRent θ) hO.1 hne
    rcases le_total (typeRent θ o) (typeRent θ a) with h | h
    · exact ⟨false, a, ha, fun y hy => hy.elim (hmax y) fun h2 => (homax y h2).trans h⟩
    · exact ⟨true, o, ho, fun y hy => hy.elim (fun h2 => (hmax y h2).trans h) (homax y)⟩

/-- **Equilibria of the stage from renegotiation-proof menus.** Let the menu `m` be
renegotiation-proof at the belief `b`, let its pairs be best replies to the offer `O`, and let the
promised menu `A` already give both types these rents. Then some equilibrium of the stage has the
offer `O` and the outcome `m`, whatever the replies to other offers are. -/
theorem stage_exists {b : ℝ} {A O : Set (ℝ × ℝ)} (hA : ∀ x ∈ A, 0 ≤ x.2) (hO : StageOffer O)
    {m : Menu ℝ} {aL aH : Bool} (hL : BestReply M.θL A O aL (m.te, m.qe))
    (hH : BestReply M.θH A O aH (m.ti, m.qi))
    (hAL : ∃ a ∈ A, typeRent M.θL (m.te, m.qe) ≤ typeRent M.θL a)
    (hAH : ∃ a ∈ A, typeRent M.θH (m.ti, m.qi) ≤ typeRent M.θH a)
    (hm : LongContract.BeliefProof M b m) :
    ∃ ρ, StageEq M b A O ρ ∧ ρ O = ⟨aL, aH, (m.te, m.qe), (m.ti, m.qi)⟩ := by
  classical
  obtain ⟨a, ha, ha'⟩ := hAL
  obtain ⟨c, hc, hc'⟩ := hAH
  have hr : ∀ O', StageOffer O' → ∃ ρ : StageReply, BestReply M.θL A O' ρ.acceptL ρ.xL ∧
      BestReply M.θH A O' ρ.acceptH ρ.xH := by
    intro O' hO'
    obtain ⟨d, x, h1⟩ := bestReply_exists hO' ha fun y hy => (hL.2 y (Or.inl hy)).trans ha'
    obtain ⟨d', x', h2⟩ := bestReply_exists hO' hc fun y hy => (hH.2 y (Or.inl hy)).trans hc'
    exact ⟨⟨d, d', x, x'⟩, h1, h2⟩
  let r0 : StageReply := ⟨aL, aH, (m.te, m.qe), (m.ti, m.qi)⟩
  let ρ : Set (ℝ × ℝ) → StageReply := fun O' =>
    if O' = O then r0 else if h : StageOffer O' then (hr O' h).choose else r0
  have hρO : ρ O = r0 := ite_eq_left rfl
  have hρ : ∀ O', StageOffer O' → BestReply M.θL A O' (ρ O').acceptL (ρ O').xL ∧
      BestReply M.θH A O' (ρ O').acceptH (ρ O').xH := by
    intro O' hO'
    by_cases he : O' = O
    · subst he
      rw [hρO]
      exact ⟨hL, hH⟩
    · have : ρ O' = (hr O' hO').choose := by
        simp only [ρ, he, ↓reduceIte, hO', ↓reduceDIte]
      rw [this]
      exact (hr O' hO').choose_spec
  refine ⟨ρ, ⟨hO, fun O' h => (hρ O' h).1, fun O' h => (hρ O' h).2, fun O' h => ?_⟩, hρO⟩
  rw [hρO]
  refine hm.2 _ (reply_feasible hA h (hρ O' h).1 (hρ O' h).2 ?_ ?_)
  · exact ha'.trans ((hρ O' h).1.2 a (Or.inl ha))
  · exact hc'.trans ((hρ O' h).2.2 c (Or.inl hc))

/-! ### The two-period game -/

/-- **A long-term contract** with the options `i : I` for period 1: a transfer, an output and a
promised menu for period 2. -/
structure OptionContract (I : Type*) where
  /-- The transfer of period 1. -/
  t : I → ℝ
  /-- The output of period 1. -/
  q : I → ℝ
  /-- The menu promised for period 2. -/
  menu : I → Set (ℝ × ℝ)

/-- Strategies and beliefs in the game after a contract has been signed. -/
structure Continuation (I : Type*) where
  /-- The probabilities with which the efficient type chooses the options. -/
  σL : I → ℝ
  /-- The probabilities with which the inefficient type chooses the options. -/
  σH : I → ℝ
  /-- The probability of the efficient type in the principal's belief after each option. -/
  β : I → ℝ
  /-- The principal's offer after each option. -/
  offer : I → Set (ℝ × ℝ)
  /-- The replies after each option and each offer. -/
  reply : I → Set (ℝ × ℝ) → StageReply

namespace OptionContract

variable {I : Type*} (M) (δ : ℝ) (C : OptionContract I) (E : Continuation I)

/-- Outputs are nonnegative. -/
def Valid : Prop := ∀ i, 0 ≤ C.q i ∧ ∀ x ∈ C.menu i, 0 ≤ x.2

/-- The pairs chosen in period 2 after the option `i`, on the path of `E`. -/
def final (E : Continuation I) (i : I) : Menu ℝ := (E.reply i (E.offer i)).outcome

/-- The efficient type's intertemporal rent from the option `i`, given a final menu for each option.
-/
def optionRentL (m : I → Menu ℝ) (i : I) : ℝ :=
  typeRent M.θL (C.t i, C.q i) + δ * typeRent M.θL ((m i).te, (m i).qe)

/-- The inefficient type's intertemporal rent from the option `i`. -/
def optionRentH (m : I → Menu ℝ) (i : I) : ℝ :=
  typeRent M.θH (C.t i, C.q i) + δ * typeRent M.θH ((m i).ti, (m i).qi)

variable [Fintype I]

/-- Optimal choices of the option, with participation. -/
structure ReportEq (σL σH : I → ℝ) (m : I → Menu ℝ) : Prop where
  probL : (∀ i, 0 ≤ σL i) ∧ ∑ i, σL i = 1
  probH : (∀ i, 0 ≤ σH i) ∧ ∑ i, σH i = 1
  reportL : ∀ i, 0 < σL i → ∀ j, C.optionRentL M δ m j ≤ C.optionRentL M δ m i
  reportH : ∀ i, 0 < σH i → ∀ j, C.optionRentH M δ m j ≤ C.optionRentH M δ m i
  acceptL : ∀ i, 0 < σL i → 0 ≤ C.optionRentL M δ m i
  acceptH : ∀ i, 0 < σH i → 0 ≤ C.optionRentH M δ m i

/-- Beliefs are probabilities and follow Bayes' rule; after an option that nobody chooses the
equation holds for every belief. -/
def BeliefEq (σL σH β : I → ℝ) : Prop :=
  ∀ i, (0 ≤ β i ∧ β i ≤ 1) ∧ β i * (M.ν * σL i + (1 - M.ν) * σH i) = M.ν * σL i

/-- **Equilibrium** of the game after the contract `C` has been signed. -/
structure IsEquilibrium : Prop where
  reports : C.ReportEq M δ E.σL E.σH (final E)
  beliefs : BeliefEq M E.σL E.σH E.β
  stage : ∀ i, StageEq M (E.β i) (C.menu i) (E.offer i) (E.reply i)

/-- The principal's expected intertemporal payoff for given reports and final menus. -/
def reportValue (σL σH : I → ℝ) (m : I → Menu ℝ) : ℝ :=
  ∑ i, (M.ν * σL i * (M.S (C.q i) - C.t i + δ * (M.S (m i).qe - (m i).te)) +
    (1 - M.ν) * σH i * (M.S (C.q i) - C.t i + δ * (M.S (m i).qi - (m i).ti)))

/-- The principal's payoff in the equilibrium `E`. -/
def value : ℝ := C.reportValue M δ E.σL E.σH (final E)

/-- No renegotiation takes place, after any option. -/
def NoRenegotiation (E : Continuation I) : Prop := ∀ i, E.offer i = ∅

omit [Fintype I] in
/-- **Renegotiation-proof contracts**: after every option the two types have best pairs in the
promised menu such that, at the principal's belief, no incentive compatible menu that both types
weakly accept gives him strictly more. -/
def RenegotiationProof (β : I → ℝ) : Prop :=
  ∀ i, ∃ m : Menu ℝ, BestReply M.θL (C.menu i) ∅ false (m.te, m.qe) ∧
    BestReply M.θH (C.menu i) ∅ false (m.ti, m.qi) ∧ LongContract.BeliefProof M (β i) m

variable {M δ C E}

/-- **Construction of equilibria.** Given optimal reports and correct beliefs for the final menus
`m`, where `m i` is renegotiation-proof at the belief `β i`, consists of best replies to the offer
`O i`, and gives no type more than the promised menu, there is an equilibrium with these offers,
reports, beliefs and final menus. -/
theorem option_equilibrium (hC : C.Valid) {σL σH β : I → ℝ} {m : I → Menu ℝ}
    (hr : C.ReportEq M δ σL σH m) (hβ : BeliefEq M σL σH β) {O : I → Set (ℝ × ℝ)}
    {aL aH : I → Bool} (hO : ∀ i, StageOffer (O i))
    (hL : ∀ i, BestReply M.θL (C.menu i) (O i) (aL i) ((m i).te, (m i).qe))
    (hH : ∀ i, BestReply M.θH (C.menu i) (O i) (aH i) ((m i).ti, (m i).qi))
    (hAL : ∀ i, ∃ a ∈ C.menu i, typeRent M.θL ((m i).te, (m i).qe) ≤ typeRent M.θL a)
    (hAH : ∀ i, ∃ a ∈ C.menu i, typeRent M.θH ((m i).ti, (m i).qi) ≤ typeRent M.θH a)
    (hm : ∀ i, LongContract.BeliefProof M (β i) (m i)) :
    ∃ E : Continuation I, C.IsEquilibrium M δ E ∧ E.σL = σL ∧ E.σH = σH ∧ E.β = β ∧
      E.offer = O ∧ final E = m ∧ ∀ i, (E.reply i (O i)).acceptL = aL i ∧
        (E.reply i (O i)).acceptH = aH i := by
  choose ρ h1 h2 using fun i =>
    stage_exists (hC i).2 (hO i) (hL i) (hH i) (hAL i) (hAH i) (hm i)
  have hf : final ⟨σL, σH, β, O, ρ⟩ = m := by
    funext i
    simp only [final, h2, StageReply.outcome]
  exact ⟨⟨σL, σH, β, O, ρ⟩, ⟨by rw [hf]; exact hr, hβ, h1⟩, rfl, rfl, rfl, rfl, hf,
    fun i => by simp only [h2]; exact ⟨trivial, trivial⟩⟩

/-- The same without renegotiation: the promised menus contain the final pairs. -/
theorem proof_equilibrium (hC : C.Valid) {σL σH β : I → ℝ} {m : I → Menu ℝ}
    (hr : C.ReportEq M δ σL σH m) (hβ : BeliefEq M σL σH β)
    (hL : ∀ i, BestReply M.θL (C.menu i) ∅ false ((m i).te, (m i).qe))
    (hH : ∀ i, BestReply M.θH (C.menu i) ∅ false ((m i).ti, (m i).qi))
    (hm : ∀ i, LongContract.BeliefProof M (β i) (m i)) :
    ∃ E : Continuation I, C.IsEquilibrium M δ E ∧ NoRenegotiation E ∧ E.σL = σL ∧ E.σH = σH ∧
      E.β = β ∧ final E = m := by
  obtain ⟨E, h1, h2, h3, h4, h5, h6, -⟩ := option_equilibrium (O := fun _ => ∅) hC hr hβ
    (fun _ => ⟨Set.finite_empty, fun _ h => h.elim⟩) hL hH (fun i => ⟨_, (hL i).1, le_rfl⟩)
    (fun i => ⟨_, (hH i).1, le_rfl⟩) hm
  exact ⟨E, h1, fun i => congrFun h5 i, h2, h3, h4, h6⟩

/-- **Contracts that are not renegotiated are renegotiation-proof.** If some equilibrium has no
renegotiation after any option, the contract is renegotiation-proof at its beliefs. -/
theorem proof_of_noRenegotiation (hC : C.Valid) (h : C.IsEquilibrium M δ E)
    (hE : NoRenegotiation E) : C.RenegotiationProof M E.β := by
  intro i
  have h1 := h.stage i
  have h2 := stage_beliefProof (h.beliefs i).1 (hC i).2 h1
  have h3 := h1.low _ h1.offer
  have h4 := h1.high _ h1.offer
  rw [hE i] at h2 h3 h4
  have key : ∀ {θ : ℝ} {a : Bool} {x : ℝ × ℝ}, BestReply θ (C.menu i) ∅ a x →
      BestReply θ (C.menu i) ∅ false x := by
    intro θ a x hx
    cases a
    · exact hx
    · exact hx.1.elim
  exact ⟨_, key h3, key h4, h2⟩

variable (C E)

/-- **The substituted contract**: the same options in period 1, and for period 2 the promise of the
two pairs that result from renegotiation. -/
def renegotiated : OptionContract I :=
  ⟨C.t, C.q, fun i => {((final E i).te, (final E i).qe), ((final E i).ti, (final E i).qi)}⟩

variable {C E}

/-- **The renegotiation-proofness principle** (Laffont-Martimort, footnote 12, p. 338). Take any
contract and any equilibrium of the game that follows, in which renegotiation may take place after
every option. The contract that promises from the start the pairs resulting from renegotiation is
renegotiation-proof at the same beliefs, and it has an equilibrium in which no renegotiation takes
place after any option, with the same reports, beliefs and final allocation. So both types get the
same rent from every option, and the principal gets the same payoff. -/
theorem footnote_9_12 (hC : C.Valid) (h : C.IsEquilibrium M δ E) :
    (C.renegotiated E).Valid ∧ (C.renegotiated E).RenegotiationProof M E.β ∧
      ∃ E' : Continuation I, (C.renegotiated E).IsEquilibrium M δ E' ∧ NoRenegotiation E' ∧
        E'.σL = E.σL ∧ E'.σH = E.σH ∧ E'.β = E.β ∧ final E' = final E ∧
        (C.renegotiated E).optionRentL M δ (final E') = C.optionRentL M δ (final E) ∧
        (C.renegotiated E).optionRentH M δ (final E') = C.optionRentH M δ (final E) ∧
        (C.renegotiated E).value M δ E' = C.value M δ E := by
  have hp : ∀ i, LongContract.BeliefProof M (E.β i) (final E i) := fun i =>
    stage_beliefProof (h.beliefs i).1 (hC i).2 (h.stage i)
  have hV : (C.renegotiated E).Valid := by
    intro i
    refine ⟨(hC i).1, fun x hx => ?_⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := stage_feasible_iff.1 (hp i).1
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hL : ∀ i, BestReply M.θL ((C.renegotiated E).menu i) ∅ false
      ((final E i).te, (final E i).qe) := by
    intro i
    obtain ⟨-, ⟨h1, -⟩, -⟩ := stage_feasible_iff.1 (hp i).1
    refine ⟨Or.inl rfl, fun y hy => ?_⟩
    rcases hy with (rfl | rfl) | hy
    · exact le_rfl
    · exact h1
    · exact hy.elim
  have hH : ∀ i, BestReply M.θH ((C.renegotiated E).menu i) ∅ false
      ((final E i).ti, (final E i).qi) := by
    intro i
    obtain ⟨-, ⟨-, h1⟩, -⟩ := stage_feasible_iff.1 (hp i).1
    refine ⟨Or.inr rfl, fun y hy => ?_⟩
    rcases hy with (rfl | rfl) | hy
    · exact h1
    · exact le_rfl
    · exact hy.elim
  have hr : (C.renegotiated E).ReportEq M δ E.σL E.σH (final E) :=
    ⟨h.reports.probL, h.reports.probH, h.reports.reportL, h.reports.reportH, h.reports.acceptL,
      h.reports.acceptH⟩
  obtain ⟨E', h1, h2, h3, h4, h5, h6⟩ := proof_equilibrium hV hr h.beliefs hL hH hp
  refine ⟨hV, fun i => ⟨_, hL i, hH i, hp i⟩, E', h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
  · rw [h6]; rfl
  · rw [h6]; rfl
  · unfold value; rw [h3, h4, h6]; rfl

/-- The principal's payoff is the expected surplus minus the expected rents, and hence at most the
first-best surplus of both periods. -/
theorem value_le_firstBest (hδ : 0 ≤ δ) (hC : C.Valid) (h : C.IsEquilibrium M δ E) :
    C.value M δ E ≤ (1 + δ) * (M.ν * (M.S M.qL - M.θL * M.qL) +
      (1 - M.ν) * (M.S M.qH - M.θH * M.qH)) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hterm : ∀ i, M.ν * E.σL i * (M.S (C.q i) - C.t i +
        δ * (M.S (final E i).qe - (final E i).te)) +
      (1 - M.ν) * E.σH i * (M.S (C.q i) - C.t i + δ * (M.S (final E i).qi - (final E i).ti)) ≤
      E.σL i * (M.ν * ((1 + δ) * (M.S M.qL - M.θL * M.qL))) +
        E.σH i * ((1 - M.ν) * ((1 + δ) * (M.S M.qH - M.θH * M.qH))) := by
    intro i
    obtain ⟨⟨q1, q2⟩, -⟩ :=
      stage_feasible_iff.1 (stage_beliefProof (h.beliefs i).1 (hC i).2 (h.stage i)).1
    have a1 := M.qL_spec.2 _ (hC i).1
    have a2 := M.qH_spec.2 _ (hC i).1
    have a3 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q1) hδ
    have a4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ q2) hδ
    change δ * (M.S (final E i).qe - M.θL * (final E i).qe) ≤ _ at a3
    change δ * (M.S (final E i).qi - M.θH * (final E i).qi) ≤ _ at a4
    simp only at a1 a2 a3 a4
    have b1 : M.ν * E.σL i * (M.S (C.q i) - C.t i +
        δ * (M.S (final E i).qe - (final E i).te)) ≤
        M.ν * E.σL i * ((1 + δ) * (M.S M.qL - M.θL * M.qL)) := by
      rcases (h.reports.probL.1 i).eq_or_lt with e | e
      · rw [← e]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos hν e).le
        have := h.reports.acceptL i e
        simp only [optionRentL, typeRent] at this
        linarith
    have b2 : (1 - M.ν) * E.σH i * (M.S (C.q i) - C.t i +
        δ * (M.S (final E i).qi - (final E i).ti)) ≤
        (1 - M.ν) * E.σH i * ((1 + δ) * (M.S M.qH - M.θH * M.qH)) := by
      rcases (h.reports.probH.1 i).eq_or_lt with e | e
      · rw [← e]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos hν' e).le
        have := h.reports.acceptH i e
        simp only [optionRentH, typeRent] at this
        linarith
    linarith
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h.reports.probL.2,
    h.reports.probH.2]
  ring

/-- The principal's equilibrium payoffs over all contracts with the options `I`. -/
def values (M : BasicModel) (δ : ℝ) (I : Type*) [Fintype I] : Set ℝ :=
  {v | ∃ (C : OptionContract I) (E : Continuation I), C.Valid ∧ C.IsEquilibrium M δ E ∧
    C.value M δ E = v}

/-- The principal's payoffs over renegotiation-proof contracts, in equilibria without
renegotiation. -/
def proofValues (M : BasicModel) (δ : ℝ) (I : Type*) [Fintype I] : Set ℝ :=
  {v | ∃ (C : OptionContract I) (E : Continuation I), C.Valid ∧ C.IsEquilibrium M δ E ∧
    C.RenegotiationProof M E.β ∧ NoRenegotiation E ∧ C.value M δ E = v}

/-- **No loss from renegotiation-proof contracts** (Laffont-Martimort, footnote 12, p. 338). For
every finite set of options, all contracts and renegotiation-proof contracts give the principal the
same set of equilibrium payoffs, and so the same supremum. The set is bounded above, and it is not
empty if there is at least one option. -/
theorem claim_9_no_loss (M : BasicModel) (δ : ℝ) (I : Type*) [Fintype I] (hδ : 0 ≤ δ) :
    proofValues M δ I = values M δ I ∧
    sSup (proofValues M δ I) = sSup (values M δ I) ∧ BddAbove (values M δ I) ∧
      (Nonempty I → (values M δ I).Nonempty) := by
  have he : proofValues M δ I = values M δ I := by
    ext v
    constructor
    · rintro ⟨C, E, h1, h2, -, -, h3⟩
      exact ⟨C, E, h1, h2, h3⟩
    · rintro ⟨C, E, h1, h2, h3⟩
      obtain ⟨a1, a2, E', b1, b2, -, -, b3, -, -, -, b4⟩ := footnote_9_12 h1 h2
      exact ⟨C.renegotiated E, E', a1, b1, b3 ▸ a2, b2, b4.trans h3⟩
  refine ⟨he, by rw [he], ⟨(1 + δ) * (M.ν * (M.S M.qL - M.θL * M.qL) +
    (1 - M.ν) * (M.S M.qH - M.θH * M.qH)), ?_⟩, fun ⟨k⟩ => ?_⟩
  · rintro v ⟨C, E, h1, h2, rfl⟩
    exact value_le_firstBest hδ h1 h2
  · classical
    let C : OptionContract I :=
      ⟨fun _ => 0, fun _ => 0, fun _ => {(M.sbMenu.te, M.sbMenu.qe), (M.sbMenu.ti, M.sbMenu.qi)}⟩
    have hf := (LongContract.sbMenu_beliefProof (M := M)).1
    have hs := M.sbMenu_optimal.1.2.2
    obtain ⟨⟨q1, q2⟩, ⟨i1, i2⟩, -⟩ := stage_feasible_iff.1 hf
    have hp : (∀ i, (0 : ℝ) ≤ if i = k then 1 else 0) ∧ ∑ i, (if i = k then (1 : ℝ) else 0) = 1 :=
      ⟨fun i => by split_ifs <;> norm_num, by simp⟩
    obtain ⟨E, hE, -⟩ := proof_equilibrium (C := C) (M := M) (δ := δ)
      (σL := fun i => if i = k then 1 else 0) (σH := fun i => if i = k then 1 else 0)
      (β := fun _ => M.ν) (m := fun _ => M.sbMenu)
      (fun i => ⟨le_rfl, fun x hx => by
        rcases hx with rfl | rfl
        · exact q1
        · exact q2⟩)
      ⟨hp, hp, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
        fun _ _ => by
          have := mul_nonneg hδ hs.1
          simp only [optionRentL, typeRent, C]
          simp only at this
          linarith,
        fun _ _ => by
          have := mul_nonneg hδ hs.2
          simp only [optionRentH, typeRent, C]
          simp only at this
          linarith⟩
      (fun i => ⟨⟨M.ν_pos.le, M.ν_lt.le⟩, by dsimp only; ring⟩)
      (fun i => ⟨Or.inl rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact le_rfl
        · exact i1
        · exact hy.elim⟩)
      (fun i => ⟨Or.inr rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact i2
        · exact le_rfl
        · exact hy.elim⟩)
      (fun _ => LongContract.sbMenu_beliefProof)
    exact ⟨_, C, E, fun i => ⟨le_rfl, fun x hx => by
        rcases hx with rfl | rfl
        · exact q1
        · exact q2⟩, hE, rfl⟩

end OptionContract

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Separating, pooling and semi-separating contracts in the renegotiation game (Section 9.4)

Laffont and Martimort, pp. 338-342. The game is that of `RenegotiationProof`.

* `LongContract.separating_iff_equilibrium`, `LongContract.pooling_iff_equilibrium`: the two classes
  of the book are exactly the contracts that have an equilibrium without renegotiation, with
  truthful reports and with one option in period 1.
* `PartialContract.feasible_equilibrium`: semi-separating contracts have such an equilibrium, with a
  random choice of the efficient type and beliefs by Bayes' rule.
* `LongContract.claim_9_commitment_not_proof`, `LongContract.claim_9_commitment_not_truthful`: the
  full-commitment contract is renegotiated, and then truthful reports are not an equilibrium.
* `LongContract.claim_9_commitment_renegotiated`: an equilibrium of it with renegotiation, and the
  renegotiation-proof contract that replaces it; `commitment_renegotiated_example`: numbers.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-- A single pair, promised to both types. -/
def flatMenu (x : ℝ × ℝ) : Menu ℝ := ⟨x.1, x.2, x.1, x.2⟩

variable {M : BasicModel}

/-- If the efficient type has positive probability, he does not produce less than the first best
after renegotiation. -/
theorem beliefProof_low {b : ℝ} {m : Menu ℝ} (hb : 0 < b) (h : LongContract.BeliefProof M b m) :
    M.qL ≤ m.qe := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := stage_feasible_iff.1 h.1
  simp only [typeRent] at h3 h4
  by_contra hc
  have hlt := not_le.1 hc
  have h5 := mul_lt_mul_of_pos_left hlt M.Δθ_pos
  have h6 := (M.surplus.net M.θL).max_strict M.qL_spec h1 hlt.ne
  have h7 := h.2 ⟨m.te + M.θL * (M.qL - m.qe), M.qL, m.ti, m.qi⟩ (stage_feasible_iff.2
    ⟨⟨M.qL_nonneg, h2⟩, ⟨by simp only [typeRent]; linarith, by
      simp only [typeRent, BasicModel.Δθ] at h5 ⊢; linarith⟩, by simp only [typeRent]; linarith,
      le_rfl⟩)
  rw [stage_payoff, stage_payoff] at h7
  have h8 := mul_lt_mul_of_pos_left h6 hb
  linarith

/-- If the principal is sure that the type is inefficient, this type's output is the first best. -/
theorem beliefProof_zero {m : Menu ℝ} (h : LongContract.BeliefProof M 0 m) : m.qi = M.qH := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := stage_feasible_iff.1 h.1
  simp only [typeRent] at h3 h4
  by_contra hc
  have h6 := (M.surplus.net M.θH).max_strict M.qH_spec h2 hc
  have hH := M.qH_nonneg
  rcases le_total (m.te - M.θL * m.qe) (m.ti + M.θH * (M.qH - m.qi) - M.θL * M.qH) with h5 | h5
  · have h7 := h.2 ⟨m.ti + M.θH * (M.qH - m.qi), M.qH, m.ti + M.θH * (M.qH - m.qi), M.qH⟩
      (stage_feasible_iff.2 ⟨⟨hH, hH⟩, ⟨le_rfl, le_rfl⟩, h5, by simp only [typeRent]; linarith⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith
  · have h7 := h.2 ⟨m.te, m.qe, m.ti + M.θH * (M.qH - m.qi), M.qH⟩
      (stage_feasible_iff.2 ⟨⟨h1, hH⟩, ⟨h5, by simp only [typeRent]; linarith⟩, le_rfl,
        by simp only [typeRent]; linarith⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith

/-- If the principal is sure that the type is efficient, this type's output is the first best. -/
theorem beliefProof_one {m : Menu ℝ} (h : LongContract.BeliefProof M 1 m) : m.qe = M.qL := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := stage_feasible_iff.1 h.1
  simp only [typeRent] at h3 h4
  by_contra hc
  have h6 := (M.surplus.net M.θL).max_strict M.qL_spec h1 hc
  have hL := M.qL_nonneg
  rcases le_total (m.ti - M.θH * m.qi) (m.te + M.θL * (M.qL - m.qe) - M.θH * M.qL) with h5 | h5
  · have h7 := h.2 ⟨m.te + M.θL * (M.qL - m.qe), M.qL, m.te + M.θL * (M.qL - m.qe), M.qL⟩
      (stage_feasible_iff.2 ⟨⟨hL, hL⟩, ⟨le_rfl, le_rfl⟩, by simp only [typeRent]; linarith, h5⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith
  · have h7 := h.2 ⟨m.te + M.θL * (M.qL - m.qe), M.qL, m.ti, m.qi⟩
      (stage_feasible_iff.2 ⟨⟨hL, h2⟩, ⟨by simp only [typeRent]; linarith, h5⟩,
        by simp only [typeRent]; linarith, le_rfl⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith

/-- For a principal who knows that the type is efficient, a single pair is renegotiation-proof iff
no other agreement is better for one party and not worse for the other. -/
theorem known_low_iff {x : ℝ × ℝ} (hx : 0 ≤ x.2) :
    LongContract.BeliefProof M 1 (flatMenu x) ↔ LongContract.KnownProof M M.θL x.2 x.1 := by
  refine Iff.trans ⟨beliefProof_one, fun h => ⟨stage_feasible_iff.2 ⟨⟨hx, hx⟩, ⟨le_rfl, le_rfl⟩,
    le_rfl, le_rfl⟩, fun m hm => ?_⟩⟩ (claim_6_efficient_bargaining le_rfl hx).1.symm
  obtain ⟨⟨h1, -⟩, -, h2, -⟩ := stage_feasible_iff.1 hm
  have h3 := M.qL_spec.2 _ h1
  change x.2 = M.qL at h
  simp only [typeRent, flatMenu] at h2 h3
  rw [stage_payoff, stage_payoff]
  simp only [flatMenu]
  rw [h] at h2 ⊢
  linarith

/-- The same for a principal who knows that the type is inefficient. -/
theorem known_high_iff {x : ℝ × ℝ} (hx : 0 ≤ x.2) :
    LongContract.BeliefProof M 0 (flatMenu x) ↔ LongContract.KnownProof M M.θH x.2 x.1 := by
  refine Iff.trans ⟨beliefProof_zero, fun h => ⟨stage_feasible_iff.2 ⟨⟨hx, hx⟩, ⟨le_rfl, le_rfl⟩,
    le_rfl, le_rfl⟩, fun m hm => ?_⟩⟩ (claim_6_efficient_bargaining M.θ_lt.le hx).1.symm
  obtain ⟨⟨-, h1⟩, -, -, h2⟩ := stage_feasible_iff.1 hm
  have h3 := M.qH_spec.2 _ h1
  change x.2 = M.qH at h
  simp only [typeRent, flatMenu] at h2 h3
  rw [stage_payoff, stage_payoff]
  simp only [flatMenu]
  rw [h] at h2 ⊢
  linarith

/-- A single promised pair is the best reply if nothing is offered. -/
theorem bestReply_single {θ : ℝ} {a : Bool} {x y : ℝ × ℝ} :
    BestReply θ {y} ∅ a x ↔ a = false ∧ x = y := by
  constructor
  · intro h
    cases a
    · exact ⟨rfl, h.1⟩
    · exact h.1.elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun z hz => hz.elim (fun h => (congrArg (typeRent θ) h).le) fun h => h.elim⟩

/-- The final menu if a single pair was promised and there is no renegotiation. -/
theorem final_single {I : Type*} [Fintype I] {δ : ℝ} {C : OptionContract I} {E : Continuation I}
    (h : C.IsEquilibrium M δ E) {i : I} (hi : E.offer i = ∅) {x : ℝ × ℝ} (hx : C.menu i = {x}) :
    OptionContract.final E i = flatMenu x := by
  have h1 := (h.stage i).low _ (h.stage i).offer
  have h2 := (h.stage i).high _ (h.stage i).offer
  rw [hi, hx, bestReply_single] at h1 h2
  simp only [OptionContract.final, hi, StageReply.outcome, h1.2, h2.2, flatMenu]

/-- Truthful reports: the efficient type chooses `true`, the inefficient type `false`. -/
def truthL (i : Bool) : ℝ := if i then 1 else 0

/-- Truthful reports of the inefficient type. -/
def truthH (i : Bool) : ℝ := if i then 0 else 1

/-- Truthful reports reveal the type. -/
theorem truth_belief {β : Bool → ℝ} (h : OptionContract.BeliefEq M truthL truthH β) :
    β true = 1 ∧ β false = 0 := by
  have h1 := (h true).2
  have h2 := (h false).2
  simp only [truthL, truthH, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
    zero_add] at h1 h2
  exact ⟨mul_right_cancel₀ M.ν_pos.ne' (h1.trans (one_mul _).symm),
    (mul_eq_zero.1 h2).resolve_right M.one_sub_ν_pos.ne'⟩

namespace LongContract

variable (M) (δ : ℝ) (K : LongContract)

/-- A long-term contract as options: the agent reports his type in period 1, and one pair per type
is promised for period 2. -/
def reportOptions : OptionContract Bool where
  t i := if i then K.first.te else K.first.ti
  q i := if i then K.first.qe else K.first.qi
  menu i := if i then {(K.second.te, K.second.qe)} else {(K.second.ti, K.second.qi)}

/-- A pooling contract as an option: one contract in period 1 and the promise of a menu. -/
def poolOption : OptionContract Unit where
  t _ := K.first.te
  q _ := K.first.qe
  menu _ := {(K.second.te, K.second.qe), (K.second.ti, K.second.qi)}

variable {M δ K}

theorem reportOptions_valid : K.reportOptions.Valid ↔ K.Nonneg := by
  simp only [OptionContract.Valid, Bool.forall_bool, reportOptions, Nonneg, ↓reduceIte,
    Bool.false_eq_true, Set.mem_singleton_iff, forall_eq]
  tauto

/-- The final menus if the contract is not renegotiated. -/
def reportFinal (K : LongContract) (i : Bool) : Menu ℝ :=
  if i then flatMenu (K.second.te, K.second.qe) else flatMenu (K.second.ti, K.second.qi)

theorem reportOptions_reports (hK : K.Nonneg) :
    K.reportOptions.ReportEq M δ truthL truthH K.reportFinal ↔ K.Commitment M δ := by
  constructor
  · intro h
    have h1 := h.reportL true (by simp [truthL]) false
    have h2 := h.reportH false (by simp [truthH]) true
    have h3 := h.acceptL true (by simp [truthL])
    have h4 := h.acceptH false (by simp [truthH])
    simp only [OptionContract.optionRentL, OptionContract.optionRentH, typeRent, reportOptions,
      reportFinal, flatMenu, ↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4
    refine ⟨hK, ?_, ?_, ?_, ?_⟩ <;> simp only [rentL, rentH, BasicModel.Δθ] <;> linarith
  · rintro ⟨-, h1, h2, h3, h4⟩
    simp only [rentL, rentH, BasicModel.Δθ] at h1 h2 h3 h4
    refine ⟨⟨?_, by simp [truthL]⟩, ⟨?_, by simp [truthH]⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Bool.forall_bool, truthL, truthH, OptionContract.optionRentL,
        OptionContract.optionRentH, typeRent, reportOptions, reportFinal, flatMenu, ↓reduceIte,
        Bool.false_eq_true, lt_self_iff_false, zero_lt_one, le_refl, zero_le_one, true_and,
        and_true, false_implies, forall_const] <;> linarith

/-- **Separating contracts** (Laffont-Martimort, p. 339). A contract is separating and
renegotiation-proof in the sense of the book iff the game that follows has an equilibrium in which
both types report truthfully in period 1 and the principal never renegotiates. The principal's
payoff is the same. -/
theorem separating_iff_equilibrium : K.Separating M δ ↔ K.Nonneg ∧
    ∃ E : Continuation Bool, K.reportOptions.IsEquilibrium M δ E ∧
      OptionContract.NoRenegotiation E ∧ E.σL = truthL ∧ E.σH = truthH ∧
      K.reportOptions.value M δ E = K.value M δ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hK := h1.nonneg
    obtain ⟨E, a1, a2, a3, a4, -, a5⟩ := OptionContract.proof_equilibrium
      (β := truthL) (reportOptions_valid.2 hK) ((reportOptions_reports hK).2 h1)
      (fun i => by cases i <;> norm_num [truthL, truthH])
      (fun i => by cases i <;> exact bestReply_single.2 ⟨rfl, rfl⟩)
      (fun i => by cases i <;> exact bestReply_single.2 ⟨rfl, rfl⟩)
      (fun i => by
        cases i
        · exact (known_high_iff hK.2.2).2 h3
        · exact (known_low_iff hK.2.1).2 h2)
    refine ⟨hK, E, a1, a2, a3, a4, ?_⟩
    simp only [OptionContract.value, a3, a4, a5, OptionContract.reportValue, Fintype.sum_bool,
      truthL, truthH, reportOptions, reportFinal, flatMenu, value, BasicModel.payoff, Menu.payoff,
      ↓reduceIte, Bool.false_eq_true]
    ring
  · rintro ⟨hK, E, h1, h2, h3, h4, -⟩
    have hf : OptionContract.final E = K.reportFinal := by
      funext i
      cases i
      · exact final_single h1 (h2 _) rfl
      · exact final_single h1 (h2 _) rfl
    have hr := h1.reports
    have hb := h1.beliefs
    rw [h3, h4] at hr hb
    rw [hf] at hr
    obtain ⟨b1, b2⟩ := truth_belief hb
    have hp := fun i => stage_beliefProof (h1.beliefs i).1 (reportOptions_valid.2 hK i).2
      (h1.stage i)
    have p1 : BeliefProof M (E.β true) (OptionContract.final E true) := hp true
    have p2 : BeliefProof M (E.β false) (OptionContract.final E false) := hp false
    rw [hf, b1] at p1
    rw [hf, b2] at p2
    exact ⟨(reportOptions_reports hK).1 hr, (known_low_iff hK.2.1).1 p1,
      (known_high_iff hK.2.2).1 p2⟩

/-- **Pooling contracts** (Laffont-Martimort, p. 340). A contract with one option in period 1 is
pooling and renegotiation-proof in the sense of the book iff the game that follows has an
equilibrium in which the principal does not renegotiate and each type takes his pair in period 2. -/
theorem pooling_iff_equilibrium : K.Pooling M δ ↔
    K.Nonneg ∧ (K.first.te = K.first.ti ∧ K.first.qe = K.first.qi) ∧
      ∃ E : Continuation Unit, K.poolOption.IsEquilibrium M δ E ∧
        OptionContract.NoRenegotiation E ∧ OptionContract.final E = (fun _ => K.second) ∧
        K.poolOption.value M δ E = K.value M δ := by
  have hV : K.Nonneg → K.poolOption.Valid := by
    rintro ⟨⟨h1, -⟩, h2, h3⟩ -
    refine ⟨h1, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact h2
    · exact h3
  constructor
  · rintro ⟨hK, h1, h2, h3, h4⟩
    obtain ⟨-, ⟨i1, i2⟩, -⟩ := stage_feasible_iff.1 h2.1
    obtain ⟨E, a1, a2, a3, a4, -, a5⟩ := OptionContract.proof_equilibrium (M := M) (δ := δ)
      (σL := fun _ => 1) (σH := fun _ => 1) (β := fun _ => M.ν) (m := fun _ => K.second) (hV hK)
      ⟨⟨fun _ => zero_le_one, by simp⟩, ⟨fun _ => zero_le_one, by simp⟩, fun _ _ _ => le_rfl,
        fun _ _ _ => le_rfl, fun _ _ => h4, fun _ _ => by
          simp only [rentH, ← h1.1, ← h1.2] at h3
          exact h3⟩
      (fun _ => ⟨⟨M.ν_pos.le, M.ν_lt.le⟩, by ring⟩)
      (fun _ => ⟨Or.inl rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact le_rfl
        · exact i1
        · exact hy.elim⟩)
      (fun _ => ⟨Or.inr rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact i2
        · exact le_rfl
        · exact hy.elim⟩)
      (fun _ => h2)
    refine ⟨hK, h1, E, a1, a2, a5, ?_⟩
    simp only [OptionContract.value, a3, a4, a5, OptionContract.reportValue,
      Finset.univ_unique, Finset.sum_singleton, poolOption, value, BasicModel.payoff,
      Menu.payoff, ← h1.1, ← h1.2]
    ring
  · rintro ⟨hK, h1, E, a1, -, a3, -⟩
    have sL := a1.reports.probL.2
    have sH := a1.reports.probH.2
    simp only [Finset.univ_unique, Finset.sum_singleton] at sL sH
    have hb := (a1.beliefs ()).2
    have hr := a1.reports
    rw [a3] at hr
    have uL := hr.acceptL () (by rw [show E.σL () = 1 from sL]; exact one_pos)
    have uH := hr.acceptH () (by rw [show E.σH () = 1 from sH]; exact one_pos)
    rw [show E.σL () = 1 from sL, show E.σH () = 1 from sH] at hb
    have hp : BeliefProof M (E.β ()) (OptionContract.final E ()) :=
      stage_beliefProof (a1.beliefs ()).1 (hV hK ()).2 (a1.stage ())
    rw [a3, show E.β () = M.ν by linarith] at hp
    refine ⟨hK, h1, hp, ?_, uL⟩
    simp only [rentH, ← h1.1, ← h1.2]
    exact uH

/-! ### The full-commitment contract is renegotiated -/

/-- **The full-commitment contract is not renegotiation-proof** (Laffont-Martimort, pp. 338-339).
The second-best menu, repeated with truthful reports, is not renegotiation-proof, whatever the
beliefs, if the first-best output of the inefficient type is positive: after the report `false` the
principal gains by a higher output of one of the types. So the principal renegotiates in every
equilibrium. -/
theorem claim_9_commitment_not_proof (hH : 0 < M.qH) :
    (∀ β : Bool → ℝ, 0 ≤ β false →
      ¬ (reportOptions ⟨M.sbMenu, M.sbMenu⟩).RenegotiationProof M β) ∧
    ∀ E, (reportOptions ⟨M.sbMenu, M.sbMenu⟩).IsEquilibrium M δ E →
      ¬ OptionContract.NoRenegotiation E := by
  have hS : M.qSB < M.qH := BasicModel.claim_2_downward.2 hH
  have h1 : ∀ β : Bool → ℝ, 0 ≤ β false →
      ¬ (reportOptions ⟨M.sbMenu, M.sbMenu⟩).RenegotiationProof M β := by
    intro β hβ h
    obtain ⟨m, hL, hH', hm⟩ := h false
    have e1 : (m.te, m.qe) = (M.sbMenu.ti, M.qSB) := (bestReply_single.1 hL).2
    have e2 : (m.ti, m.qi) = (M.sbMenu.ti, M.qSB) := (bestReply_single.1 hH').2
    rcases hβ.eq_or_lt with h0 | h0
    · rw [← h0] at hm
      exact hS.ne ((congrArg Prod.snd e2).symm.trans (beliefProof_zero hm))
    · have h2 := beliefProof_low h0 hm
      rw [show m.qe = M.qSB from congrArg Prod.snd e1] at h2
      exact absurd (hS.trans (BasicModel.qH_lt_qL hH)) h2.not_gt
  refine ⟨h1, fun E hE hn => h1 E.β (hE.beliefs false).1.1 ?_⟩
  exact OptionContract.proof_of_noRenegotiation (reportOptions_valid.2 ⟨⟨M.qL_nonneg, M.qSB_nonneg⟩,
    M.qL_nonneg, M.qSB_nonneg⟩) hE hn

/-- **Truthful reports break down** (Laffont-Martimort, p. 338). After the full-commitment contract
no equilibrium has truthful reports: the report `false` would reveal the inefficient type, the
principal would raise his output to the first best, and the efficient type would report `false` to
get the higher rent. -/
theorem claim_9_commitment_not_truthful (hδ : 0 < δ) (hH : 0 < M.qH) {E : Continuation Bool}
    (hE : (reportOptions ⟨M.sbMenu, M.sbMenu⟩).IsEquilibrium M δ E) :
    ¬ (E.σL = truthL ∧ E.σH = truthH) := by
  rintro ⟨h1, h2⟩
  have hV : (reportOptions ⟨M.sbMenu, M.sbMenu⟩).Valid := reportOptions_valid.2
    ⟨⟨M.qL_nonneg, M.qSB_nonneg⟩, M.qL_nonneg, M.qSB_nonneg⟩
  have hS : M.qSB < M.qH := BasicModel.claim_2_downward.2 hH
  have hb := hE.beliefs
  have hr := hE.reports
  rw [h1, h2] at hb hr
  obtain ⟨b1, b2⟩ := truth_belief hb
  have p2 : BeliefProof M (E.β false) (OptionContract.final E false) :=
    stage_beliefProof (hE.beliefs false).1 (hV false).2 (hE.stage false)
  have p1 : BeliefProof M (E.β true) (OptionContract.final E true) :=
    stage_beliefProof (hE.beliefs true).1 (hV true).2 (hE.stage true)
  rw [b2] at p2
  rw [b1] at p1
  have q2 := beliefProof_zero p2
  obtain ⟨⟨n1, -⟩, -⟩ := stage_feasible_iff.1 p1.1
  obtain ⟨-, ⟨i1, -⟩, -⟩ := stage_feasible_iff.1 p2.1
  -- the inefficient type keeps at least the promised rent
  have r2 : typeRent M.θH (M.sbMenu.ti, M.sbMenu.qi) ≤ typeRent M.θH
      ((OptionContract.final E false).ti, (OptionContract.final E false).qi) :=
    ((hE.stage false).high _ (hE.stage false).offer).2 _ (Or.inl rfl)
  -- after the report `true` the principal cannot gain, so the efficient type's rent is as promised
  have hem : StageOffer ∅ := ⟨Set.finite_empty, fun _ h => h.elim⟩
  have e1 : (E.reply true ∅).xL = (M.sbMenu.te, M.sbMenu.qe) :=
    (bestReply_single.1 ((hE.stage true).low ∅ hem)).2
  have r1 := (hE.stage true).best ∅ hem
  rw [b1, stage_payoff, stage_payoff] at r1
  simp only [StageReply.outcome, e1] at r1
  have s1 := M.qL_spec.2 _ n1
  have t1 := hr.reportL true (by simp [truthL]) false
  simp only [OptionContract.optionRentL, typeRent, reportOptions, ↓reduceIte,
    Bool.false_eq_true] at t1 i1 r2
  simp only [OptionContract.final, StageReply.outcome] at t1 i1 r2 q2 s1
  simp only [BasicModel.sbMenu] at t1 r1 r2
  have u1 : (E.reply true (E.offer true)).xL.1 - M.θL * (E.reply true (E.offer true)).xL.2 ≤
      M.Δθ * M.qSB := by linarith
  have u2 : M.Δθ * M.qH ≤ (E.reply false (E.offer false)).xL.1 -
      M.θL * (E.reply false (E.offer false)).xL.2 := by
    rw [q2] at i1 r2
    simp only [BasicModel.Δθ]
    linarith
  have u3 := mul_lt_mul_of_pos_left hS M.Δθ_pos
  have u4 := mul_lt_mul_of_pos_left (u1.trans_lt (u3.trans_le u2)) hδ
  simp only [BasicModel.Δθ] at t1 u4
  linarith

/-- **An equilibrium with renegotiation, and the renegotiation-proof contract that replaces it.**
After the full-commitment contract both types may choose the inefficient type's option. The
principal then has the prior belief and offers the second-best menu, which both types accept, and he
gains strictly. The substituted contract of `OptionContract.footnote_9_12` promises this menu from
the start; it is renegotiation-proof and gives the same payoff, the first-period pooling payoff plus
`δ` times the second-best payoff. -/
theorem claim_9_commitment_renegotiated (hδ : 0 ≤ δ) (hH : 0 < M.qH) :
    ∃ E : Continuation Bool, (reportOptions ⟨M.sbMenu, M.sbMenu⟩).IsEquilibrium M δ E ∧
      E.β false = M.ν ∧ E.σL false = 1 ∧ E.σH false = 1 ∧
      ((E.reply false (E.offer false)).acceptL = true ∧
        (E.reply false (E.offer false)).acceptH = true) ∧
      OptionContract.final E false = M.sbMenu ∧
      M.payoff (flatMenu (M.sbMenu.ti, M.sbMenu.qi)) < M.payoff (OptionContract.final E false) ∧
      ((reportOptions ⟨M.sbMenu, M.sbMenu⟩).renegotiated E).RenegotiationProof M E.β ∧
      ∃ E', ((reportOptions ⟨M.sbMenu, M.sbMenu⟩).renegotiated E).IsEquilibrium M δ E' ∧
        OptionContract.NoRenegotiation E' ∧ OptionContract.final E' = OptionContract.final E ∧
        ((reportOptions ⟨M.sbMenu, M.sbMenu⟩).renegotiated E).value M δ E' =
          (M.S M.qSB - M.θH * M.qSB) + δ * M.payoff M.sbMenu := by
  have hS : M.qSB < M.qL := (BasicModel.claim_2_downward.2 hH).trans (BasicModel.qH_lt_qL hH)
  have hV : (reportOptions ⟨M.sbMenu, M.sbMenu⟩).Valid := reportOptions_valid.2
    ⟨⟨M.qL_nonneg, M.qSB_nonneg⟩, M.qL_nonneg, M.qSB_nonneg⟩
  have hΔ := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  have hΔ' := mul_lt_mul_of_pos_left hS M.Δθ_pos
  have hd := mul_nonneg hδ hΔ
  have hd' := mul_le_mul_of_nonneg_left hΔ'.le hδ
  simp only [BasicModel.Δθ] at hΔ hΔ' hd hd'
  obtain ⟨E, a1, a2, a3, a4, a5, a6, a7⟩ := OptionContract.option_equilibrium (M := M) (δ := δ)
    (C := reportOptions ⟨M.sbMenu, M.sbMenu⟩) (σL := truthH) (σH := truthH)
    (β := fun i => if i then 1 else M.ν)
    (m := fun i => if i then flatMenu (M.sbMenu.te, M.sbMenu.qe) else M.sbMenu)
    (O := fun i => if i then ∅ else {(M.sbMenu.te, M.sbMenu.qe), (M.sbMenu.ti, M.sbMenu.qi)})
    (aL := fun i => !i) (aH := fun i => !i) hV
    (by
      refine ⟨⟨?_, by simp [truthH]⟩, ⟨?_, by simp [truthH]⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Bool.forall_bool, truthH, OptionContract.optionRentL,
          OptionContract.optionRentH, typeRent, reportOptions, flatMenu, ↓reduceIte,
          Bool.false_eq_true, lt_self_iff_false, zero_lt_one, le_refl, zero_le_one, true_and,
          and_true, false_implies, forall_const, BasicModel.sbMenu, BasicModel.Δθ] <;> linarith)
    (by
      intro i
      cases i
      · exact ⟨⟨M.ν_pos.le, M.ν_lt.le⟩, by simp [truthH]⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by simp [truthH]⟩)
    (by
      intro i
      cases i
      · refine ⟨(Set.finite_singleton _).insert _, fun x hx => ?_⟩
        rcases hx with rfl | rfl
        · exact M.qL_nonneg
        · exact M.qSB_nonneg
      · exact ⟨Set.finite_empty, fun _ h => h.elim⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inl rfl, fun y hy => ?_⟩
        rcases hy with rfl | rfl | rfl <;>
          simp only [typeRent, ↓reduceIte, Bool.false_eq_true, BasicModel.sbMenu,
            BasicModel.Δθ] <;> linarith
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inr rfl, fun y hy => ?_⟩
        rcases hy with rfl | rfl | rfl <;>
          simp only [typeRent, ↓reduceIte, Bool.false_eq_true, BasicModel.sbMenu,
            BasicModel.Δθ] <;> linarith
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · refine ⟨_, rfl, ?_⟩
        simp only [typeRent, ↓reduceIte, Bool.false_eq_true, BasicModel.sbMenu, BasicModel.Δθ]
        linarith
      · exact ⟨_, rfl, le_rfl⟩)
    (by
      intro i
      cases i
      · exact ⟨_, rfl, le_rfl⟩
      · exact ⟨_, rfl, le_rfl⟩)
    (by
      intro i
      cases i
      · exact sbMenu_beliefProof
      · exact (known_low_iff M.qL_nonneg).2 ((claim_6_efficient_bargaining le_rfl
          M.qL_nonneg).1.2 rfl))
  obtain ⟨-, b2, E', c1, c2, -, -, -, c6, -, -, c9⟩ := OptionContract.footnote_9_12 hV a1
  have hf : OptionContract.final E false = M.sbMenu := by rw [a6]; rfl
  refine ⟨E, a1, by rw [a4]; rfl, by rw [a2]; rfl, by rw [a3]; rfl, ?_, hf, ?_, b2, E', c1, c2, c6,
    ?_⟩
  · have := a7 false
    rw [a5]
    exact this
  · rw [hf]
    have h1 := (M.surplus.net M.θL).max_strict M.qL_spec M.qSB_nonneg hS.ne
    have h2 := mul_lt_mul_of_pos_left h1 M.ν_pos
    simp only [BasicModel.payoff, Menu.payoff, flatMenu, BasicModel.sbMenu, BasicModel.Δθ]
    linarith
  · rw [c9]
    simp only [OptionContract.value, a2, a3, a6, OptionContract.reportValue, Fintype.sum_bool,
      truthH, reportOptions, BasicModel.payoff, Menu.payoff, ↓reduceIte, Bool.false_eq_true]
    simp only [BasicModel.sbMenu]
    ring

/-- The hypotheses of the last three theorems hold in a concrete model, `S(q) = 2 √q` with the costs
`1` and `2` and equal probabilities. There `q̄^SB = 1/9`, `q̄* = 1/4` and `q̲* = 1`, and without
discounting the renegotiated contract gives the principal `4/9 + 2/3 = 10/9`. -/
theorem commitment_renegotiated_example :
    ∃ N : BasicModel, 0 < N.qH ∧ N.qSB = 1 / 9 ∧ N.qH = 1 / 4 ∧ N.qL = 1 ∧
      (N.S N.qSB - N.θH * N.qSB) + 1 * N.payoff N.sbMenu = 10 / 9 := by
  set N := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num) with hN
  have hout : ∀ c : ℝ, 0 < c → output N.S c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have hS : ∀ c : ℝ, 0 < c → N.S (1 / c ^ 2) = 2 / c := by
    intro c hc
    have : N.S (1 / c ^ 2) = 2 * √(1 / c ^ 2) := rfl
    rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc.le]
    ring
  have hν : N.ν = 1 / 2 := rfl
  have hL : N.θL = 1 := rfl
  have hH : N.θH = 2 := rfl
  have hc : N.cV = 3 := by rw [BasicModel.cV, BasicModel.Δθ, hν, hL, hH]; norm_num
  have q1 : N.qL = 1 / 1 ^ 2 := by rw [BasicModel.qL, hL, hout 1 one_pos]
  have q2 : N.qH = 1 / 2 ^ 2 := by rw [BasicModel.qH, hH, hout 2 two_pos]
  have q3 : N.qSB = 1 / 3 ^ 2 := by rw [BasicModel.qSB, hc, hout 3 three_pos]
  refine ⟨N, by rw [q2]; norm_num, by rw [q3]; norm_num, by rw [q2]; norm_num,
    by rw [q1]; norm_num, ?_⟩
  simp only [BasicModel.payoff, Menu.payoff, BasicModel.sbMenu, BasicModel.Δθ, hν, hL, hH]
  rw [q1, q3, hS 1 one_pos, hS 3 three_pos]
  norm_num

end LongContract

namespace PartialContract

/-- A semi-separating contract as options: the option `true` reveals the efficient type, the option
`false` is the pool. The whole transfer after revelation is paid in period 1. -/
def partialOptions (K : PartialContract) : OptionContract Bool where
  t i := if i then K.tx else K.ty
  q i := if i then K.x1 else K.y1
  menu i := if i then {(0, K.x2)} else {(K.m.te, K.m.qe), (K.m.ti, K.m.qi)}

/-- **Semi-separating contracts** (Laffont-Martimort, p. 342). A feasible semi-separating contract
has an equilibrium in which the efficient type reveals himself with probability `α` and joins the
pool otherwise, the inefficient type joins the pool, and the principal never renegotiates. The
principal's payoff is the same. -/
theorem feasible_equilibrium {δ α : ℝ} {K : PartialContract} (hδ : 0 ≤ δ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (h : K.Feasible M δ α) :
    ∃ E : Continuation Bool, K.partialOptions.IsEquilibrium M δ E ∧
      OptionContract.NoRenegotiation E ∧ E.σL true = α ∧ E.σH true = 0 ∧
      E.β true = 1 ∧ E.β false = poolBelief M.ν α ∧
      K.partialOptions.value M δ E = K.value M δ α := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hd : 0 < 1 - M.ν * α := by nlinarith
  obtain ⟨⟨n1, n2⟩, ⟨i1, i2⟩, -⟩ := stage_feasible_iff.1 h.pool.1
  have hy := mul_nonneg M.Δθ_pos.le h.nonneg.2
  have hq := mul_nonneg hδ (mul_nonneg M.Δθ_pos.le n2)
  have hi := mul_le_mul_of_nonneg_left i1 hδ
  have hj : 0 ≤ K.rentJoin M δ := by
    have := h.high
    simp only [rentHigh, rentJoin, typeRent, BasicModel.Δθ] at *
    linarith
  obtain ⟨E, a1, a2, a3, a4, a5, a6⟩ := OptionContract.proof_equilibrium (M := M) (δ := δ)
    (C := K.partialOptions) (σL := fun i => if i then α else 1 - α) (σH := truthH)
    (β := fun i => if i then 1 else poolBelief M.ν α)
    (m := fun i => if i then flatMenu (0, K.x2) else K.m)
    (by
      intro i
      cases i
      · refine ⟨h.nonneg.2, fun x hx => ?_⟩
        rcases hx with rfl | rfl
        · exact n1
        · exact n2
      · refine ⟨h.nonneg.1.1, fun x hx => ?_⟩
        rw [show x = (0, K.x2) from hx]
        exact h.nonneg.1.2)
    (by
      have e1 := h.reveal
      have e2 := h.join
      have e3 := h.high
      have e4 := h.honest
      simp only [rentHigh, rentJoin, rentReveal, BasicModel.Δθ] at e1 e2 e3 e4 hj
      refine ⟨⟨?_, by simp⟩, ⟨?_, by simp [truthH]⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Bool.forall_bool, truthH, OptionContract.optionRentL,
          OptionContract.optionRentH, typeRent, partialOptions, flatMenu, ↓reduceIte,
          Bool.false_eq_true, lt_self_iff_false, zero_lt_one, le_refl, zero_le_one, true_and,
          and_true, false_implies, forall_const, sub_pos]
      · exact ⟨by linarith, h0⟩
      · exact ⟨fun h2 => by linarith [e2 h2], fun h2 => by linarith [e1 h2]⟩
      · linarith
      · exact ⟨fun _ => by linarith, fun h2 => by linarith [e1 h2]⟩
      · linarith)
    (by
      intro i
      cases i
      · refine ⟨⟨div_nonneg (mul_nonneg hν.le (by linarith)) hd.le,
          (div_le_one hd).2 (by linarith)⟩, ?_⟩
        simp only [truthH, poolBelief, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
      · exact ⟨⟨zero_le_one, le_rfl⟩, by simp [truthH]⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inl rfl, fun y hy => ?_⟩
        rcases hy with (rfl | rfl) | hy
        · exact le_rfl
        · exact i1
        · exact hy.elim
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inr rfl, fun y hy => ?_⟩
        rcases hy with (rfl | rfl) | hy
        · exact i2
        · exact le_rfl
        · exact hy.elim
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · exact h.pool
      · exact (known_low_iff h.nonneg.1.2).2 h.known)
  refine ⟨E, a1, a2, by rw [a3]; rfl, by rw [a4]; rfl, by rw [a5]; rfl, by rw [a5]; rfl, ?_⟩
  simp only [OptionContract.value, a3, a4, a6, OptionContract.reportValue, Fintype.sum_bool,
    truthH, partialOptions, flatMenu, value, ↓reduceIte, Bool.false_eq_true]
  ring

end PartialContract

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The hold-up problem under adverse selection (Section 9.5.1)

Laffont and Martimort, pp. 343-344. The mixed model of Section 7.3.3, except that the principal
offers the contract after the agent has chosen his effort and learned his cost.

* `MixedModel.holdUpOutput`, `equation_9_40`, `claim_9_rent_decreasing`: the principal's response to
  a conjecture `b` about the probability of the low cost.
* `MixedModel.HoldUpEq`: Nash equilibrium between the agent's (possibly mixed) effort and the
  principal's contract, optimal among all incentive feasible contracts at the correct belief.
* `proposition_9_4`: exactly one equilibrium exists, and it is described in all cases.
* `claim_9_under_investment`: comparison with full commitment, Section 7.3.3.
* `claim_9_under_investment_printed_false`: no under-investment at `ψ/Δν = Δθ q̄(ν₁)`.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazard Incentives.MixedModels

namespace MixedModel

variable (M : Incentives.MixedModels.MixedModel)

/-- The output `q̄(b)` of the high-cost agent that is optimal at the belief `b`. -/
noncomputable def holdUpOutput (b : ℝ) : ℝ := output M.S (M.θH + b / (1 - b) * M.Δθ)

/-- The principal's best contract at the belief `b`: the rents are `Δθ q̄(b)` and `0`. -/
noncomputable def holdUpContract (b : ℝ) : RentContract ℝ :=
  ⟨M.Δθ * holdUpOutput M b, M.qL, 0, holdUpOutput M b⟩

/-- The probability of the low cost when effort is exerted with probability `ε`. -/
def mixProb (ε : ℝ) : ℝ := ε * M.effort.p1 + (1 - ε) * M.effort.p0

/-- The adverse selection model at the belief `b`. -/
def beliefModel (b : ℝ) (h0 : 0 < b) (h1 : b < 1) : BasicModel :=
  ⟨M.S, M.S', M.θL, M.θH, b, M.surplus, M.θL_pos, M.θ_lt, h0, h1, M.attain⟩

/-- The agent's expected utility when he exerts effort with probability `ε`. -/
def effortValue (K : RentContract ℝ) (ε : ℝ) : ℝ :=
  mixProb M ε * K.Ue + (1 - mixProb M ε) * K.Ui - ε * M.effort.psi

/-- **Equilibrium of the hold-up game** (Laffont-Martimort, pp. 343-344). The agent exerts effort
with probability `ε`, which is optimal given the contract `K`; and `K` is optimal for the principal
among all incentive feasible contracts, given the probability of the low cost that `ε` generates. -/
structure HoldUpEq (ε : ℝ) (K : RentContract ℝ) : Prop where
  mem : 0 ≤ ε ∧ ε ≤ 1
  effort : ∀ x, 0 ≤ x → x ≤ 1 → effortValue M K x ≤ effortValue M K ε
  contract : IsBest (M.base.prog.Feasible (exPost 0 0))
    (fun K => mixProb M ε * (M.surplusL K.qe - K.Ue) +
      (1 - mixProb M ε) * (M.surplusH K.qi - K.Ui)) K

variable {M}

theorem mixProb_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    M.effort.p0 ≤ mixProb M ε ∧ mixProb M ε ≤ M.effort.p1 ∧ mixProb M ε < 1 := by
  have h2 := M.effort.p0_lt_p1
  have h3 := M.effort.p1_lt_one
  unfold mixProb
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem mixProb_one : mixProb M 1 = M.effort.p1 := by simp [mixProb]

theorem mixProb_zero : mixProb M 0 = M.effort.p0 := by simp [mixProb]

/-- The principal's best response at the belief `b ∈ (0, 1)` is `holdUpContract M b`, and no other
contract is optimal. -/
theorem holdUp_response {b : ℝ} (h0 : 0 < b) (h1 : b < 1) (K : RentContract ℝ) :
    IsBest (M.base.prog.Feasible (exPost 0 0))
      (fun K => b * (M.surplusL K.qe - K.Ue) + (1 - b) * (M.surplusH K.qi - K.Ui)) K ↔
        K = holdUpContract M b := by
  set N := beliefModel M b h0 h1 with hN
  have h := Program.optimal_iff (P := N.prog) N.ν_pos N.ν_lt N.prog_privateValues N.prog_dom
    (K := K) (ue := 0) (ui := 0)
  have h2 : N.prog.IsOptimal (exPost 0 0) K ↔ IsBest (M.base.prog.Feasible (exPost 0 0))
      (fun K => b * (M.surplusL K.qe - K.Ue) + (1 - b) * (M.surplusH K.qi - K.Ui)) K := Iff.rfl
  rw [← h2, h, N.prog_virtual_max_iff, N.prog_We_max_iff]
  obtain ⟨Ue, qe, Ui, qi⟩ := K
  have e1 : N.qSB = holdUpOutput M b := rfl
  have e2 : N.qL = M.qL := rfl
  have e3 : ∀ q, N.prog.Φ q = M.Δθ * q := by
    intro q
    change M.θH * q - M.θL * q = (M.θH - M.θL) * q
    ring
  rw [e1, e2, holdUpContract, RentContract.mk.injEq]
  simp only [e3, zero_add]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem holdUpOutput_spec {b : ℝ} (h0 : 0 < b) (h1 : b < 1) :
    OutputMax (fun x => M.S x - (M.θH + b / (1 - b) * M.Δθ) * x) (holdUpOutput M b) :=
  (beliefModel M b h0 h1).qSB_spec

/-- **(9.40)** (Laffont-Martimort, p. 343): `S'(q̄(b)) = θH + b/(1-b) Δθ`, if `q̄(b) > 0`. -/
theorem equation_9_40 {b : ℝ} (h0 : 0 < b) (h1 : b < 1) (hq : 0 < holdUpOutput M b) :
    M.S' (holdUpOutput M b) = M.θH + b / (1 - b) * M.Δθ :=
  (M.surplus.output_iff_foc hq).1 (holdUpOutput_spec h0 h1)

/-- **p. 343** (Laffont-Martimort): the output `q̄(b)` and the rent `Δθ q̄(b)` decrease with the
belief, strictly as long as the output is positive. -/
theorem claim_9_rent_decreasing {b d : ℝ} (h0 : 0 < b) (hbd : b < d) (h1 : d < 1) :
    holdUpOutput M d ≤ holdUpOutput M b ∧
      (0 < holdUpOutput M b → holdUpOutput M d < holdUpOutput M b ∧
        M.Δθ * holdUpOutput M d < M.Δθ * holdUpOutput M b) := by
  have hcost : M.θH + b / (1 - b) * M.Δθ < M.θH + d / (1 - d) * M.Δθ := by
    have h2 : b / (1 - b) < d / (1 - d) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith [mul_lt_mul_of_pos_right h2 M.Δθ_pos]
  have s1 := holdUpOutput_spec (M := M) h0 (hbd.trans h1)
  have s2 := holdUpOutput_spec (M := M) (h0.trans hbd) h1
  refine ⟨M.surplus.output_anti hcost.le s1 s2, fun hq => ?_⟩
  have := M.surplus.output_strictAnti hcost s1 s2 hq
  exact ⟨this, mul_lt_mul_of_pos_left this M.Δθ_pos⟩

/-- **The agent's best response** (Laffont-Martimort, p. 344), for the rents `Δθ q̄` and `0`: `ε =
1` if `Δν Δθ q̄ > ψ`, `ε = 0` if `Δν Δθ q̄ < ψ`, and every `ε ∈ [0, 1]` if they are equal. -/
theorem claim_9_effort_response {K : RentContract ℝ} (hK : K.Ui = 0) {ε : ℝ}
    (hε : 0 ≤ ε ∧ ε ≤ 1) : (∀ x, 0 ≤ x → x ≤ 1 → effortValue M K x ≤ effortValue M K ε) ↔
      (M.reward < K.Ue → ε = 1) ∧ (K.Ue < M.reward → ε = 0) := by
  have hd := M.effort.dp_pos
  have e : ∀ x, effortValue M K x = M.effort.p0 * K.Ue + x * (M.effort.dp * (K.Ue - M.reward)) := by
    intro x
    have h1 := M.dp_mul_reward
    have h2 : M.effort.dp = M.effort.p1 - M.effort.p0 := rfl
    simp only [effortValue, mixProb, hK]
    rw [mul_sub, h1, h2]
    ring
  simp only [e]
  constructor
  · intro h
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have h1 := h 1 zero_le_one le_rfl
      have h2 := mul_pos hd (sub_pos.2 hlt)
      by_contra hne
      have h3 : ε < 1 := lt_of_le_of_ne hε.2 hne
      nlinarith
    · have h1 := h 0 le_rfl zero_le_one
      have h2 := mul_pos hd (sub_pos.2 hlt)
      by_contra hne
      have h3 : 0 < ε := lt_of_le_of_ne hε.1 (Ne.symm hne)
      nlinarith
  · rintro ⟨h1, h2⟩ x hx0 hx1
    rcases lt_trichotomy M.reward K.Ue with h | h | h
    · rw [h1 h]
      have := mul_pos hd (sub_pos.2 h)
      nlinarith
    · rw [h]; simp
    · rw [h2 h]
      have := mul_pos hd (sub_pos.2 h)
      nlinarith

/-- The equilibria are the solutions `ε` of three conditions, with the contract
`holdUpContract M (ν(ε))`. -/
theorem holdUpEq_iff (hν : 0 < M.effort.p0) (ε : ℝ) (K : RentContract ℝ) : HoldUpEq M ε K ↔
    (0 ≤ ε ∧ ε ≤ 1) ∧ K = holdUpContract M (mixProb M ε) ∧
      (M.reward < M.Δθ * holdUpOutput M (mixProb M ε) → ε = 1) ∧
      (M.Δθ * holdUpOutput M (mixProb M ε) < M.reward → ε = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hm := mixProb_mem (M := M) h1.1 h1.2
    have hK := (holdUp_response (hν.trans_le hm.1) hm.2.2 K).1 h3
    refine ⟨h1, hK, ?_⟩
    have h4 := (claim_9_effort_response (K := K) (by rw [hK]; rfl) h1).1 h2
    rw [hK] at h4
    exact h4
  · rintro ⟨h1, hK, h2⟩
    have hm := mixProb_mem (M := M) h1.1 h1.2
    refine ⟨h1, ?_, (holdUp_response (hν.trans_le hm.1) hm.2.2 K).2 hK⟩
    refine (claim_9_effort_response (K := K) (by rw [hK]; rfl) h1).2 ?_
    rw [hK]
    exact h2

theorem holdUpOutput_continuousOn : ContinuousOn (holdUpOutput M) (Set.Ioo 0 1) := by
  intro b hb
  have hc : ContinuousAt (fun b : ℝ => M.θH + b / (1 - b) * M.Δθ) b := by
    have : (1 : ℝ) - b ≠ 0 := by linarith [hb.2]
    fun_prop (disch := assumption)
  exact M.surplus.output_tendsto (hc.continuousWithinAt)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => holdUpOutput_spec hx.1 hx.2)
    (holdUpOutput_spec hb.1 hb.2)

/-- **Proposition 9.4** (Laffont-Martimort, p. 344), complete form. Let `ν₀ > 0`. The game has
exactly one equilibrium `(ε, K)`. The contract is `holdUpContract` at the belief `ν(ε)`, and
* if `Δθ q̄(ν₁) > ψ/Δν`, the agent exerts effort for sure;
* if `Δθ q̄(ν₀) < ψ/Δν`, he exerts none;
* if `Δθ q̄(ν₁) ≤ ψ/Δν ≤ Δθ q̄(ν₀)`, then `Δθ q̄(ν(ε)) = ψ/Δν`; he randomizes, `0 < ε < 1`, iff both
  inequalities are strict, while `ε = 1` at the lower and `ε = 0` at the upper end. -/
theorem proposition_9_4 (hν : 0 < M.effort.p0) :
    (∃! x : ℝ × RentContract ℝ, HoldUpEq M x.1 x.2) ∧ ∀ ε K, HoldUpEq M ε K →
      K = holdUpContract M (mixProb M ε) ∧
      (M.reward < M.Δθ * holdUpOutput M M.effort.p1 → ε = 1 ∧ K.qi = holdUpOutput M M.effort.p1) ∧
      (M.Δθ * holdUpOutput M M.effort.p0 < M.reward →
        ε = 0 ∧ K.qi = holdUpOutput M M.effort.p0) ∧
      (M.Δθ * holdUpOutput M M.effort.p1 ≤ M.reward →
        M.reward ≤ M.Δθ * holdUpOutput M M.effort.p0 →
          M.Δθ * holdUpOutput M (mixProb M ε) = M.reward ∧
          (ε = 1 ↔ M.Δθ * holdUpOutput M M.effort.p1 = M.reward) ∧
          (ε = 0 ↔ M.Δθ * holdUpOutput M M.effort.p0 = M.reward)) := by
  have hΔ := M.Δθ_pos
  have hr := M.reward_pos
  have hp := M.effort.p0_lt_p1
  set g : ℝ → ℝ := fun ε => M.Δθ * holdUpOutput M (mixProb M ε) with hg
  have g1 : g 1 = M.Δθ * holdUpOutput M M.effort.p1 := by simp only [hg, mixProb_one]
  have g0 : g 0 = M.Δθ * holdUpOutput M M.effort.p0 := by simp only [hg, mixProb_zero]
  have hanti : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → g y ≤ g x ∧ (0 < g x → g y < g x) := by
    intro x y h0 hxy h1
    have m1 := mixProb_mem (M := M) h0 (hxy.le.trans h1)
    have m2 := mixProb_mem (M := M) (h0.trans hxy.le) h1
    have hm : mixProb M x < mixProb M y := by unfold mixProb; nlinarith
    obtain ⟨a1, a2⟩ := claim_9_rent_decreasing (M := M) (hν.trans_le m1.1) hm m2.2.2
    exact ⟨mul_le_mul_of_nonneg_left a1 hΔ.le, fun h => (a2 (pos_of_mul_pos_right h hΔ.le)).2⟩
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_const.mul (holdUpOutput_continuousOn.comp ?_ fun x hx => ?_)
    · unfold mixProb; fun_prop
    · have m := mixProb_mem (M := M) hx.1 hx.2
      exact ⟨hν.trans_le m.1, m.2.2⟩
  have hex : ∃ ε, (0 ≤ ε ∧ ε ≤ 1) ∧ (M.reward < g ε → ε = 1) ∧ (g ε < M.reward → ε = 0) := by
    rcases lt_or_ge M.reward (g 1) with h | h
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ => rfl, fun h' => absurd h' h.not_gt⟩
    · rcases lt_or_ge (g 0) M.reward with h' | h'
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h'' => absurd h'' h'.not_gt, fun _ => rfl⟩
      · obtain ⟨ε, hε, he⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h, h'⟩
        exact ⟨ε, hε, fun h'' => absurd he h''.ne', fun h'' => absurd he h''.ne⟩
  have huniq : ∀ x y, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (M.reward < g x → x = 1) →
      (g x < M.reward → x = 0) → (M.reward < g y → y = 1) → (g y < M.reward → y = 0) →
        ¬ x < y := by
    intro x y hx hy h1 h2 h3 h4 hxy
    have h5 : g x ≤ M.reward := by
      by_contra hc
      push Not at hc
      linarith [h1 hc, hy.2]
    have h6 : M.reward ≤ g y := by
      by_contra hc
      push Not at hc
      linarith [h4 hc, hx.1]
    obtain ⟨a1, a2⟩ := hanti x y hx.1 hxy hy.2
    linarith [a2 (by linarith)]
  refine ⟨?_, fun ε K h => ?_⟩
  · obtain ⟨ε, h1, h2⟩ := hex
    refine ⟨(ε, holdUpContract M (mixProb M ε)), (holdUpEq_iff hν _ _).2 ⟨h1, rfl, h2⟩, ?_⟩
    rintro ⟨x, K⟩ hx
    obtain ⟨k1, k2, k3⟩ := (holdUpEq_iff hν _ _).1 hx
    have : x = ε := le_antisymm (not_lt.1 (huniq ε x h1 k1 h2.1 h2.2 k3.1 k3.2))
      (not_lt.1 (huniq x ε k1 h1 k3.1 k3.2 h2.1 h2.2))
    simp only at k2
    rw [k2, this]
  · obtain ⟨h1, hK, h2, h3⟩ := (holdUpEq_iff hν _ _).1 h
    have h2' : M.reward < g ε → ε = 1 := h2
    have h3' : g ε < M.reward → ε = 0 := h3
    have hge : g 1 ≤ g ε := by
      rcases h1.2.eq_or_lt with e | e
      · rw [e]
      · exact (hanti ε 1 h1.1 e le_rfl).1
    have hle : g ε ≤ g 0 := by
      rcases h1.1.eq_or_lt with e | e
      · rw [← e]
      · exact (hanti 0 ε le_rfl e h1.2).1
    refine ⟨hK, fun h4 => ?_, fun h4 => ?_, fun h4 h5 => ?_⟩
    · rw [← g1] at h4
      have := h2' (h4.trans_le hge)
      refine ⟨this, ?_⟩
      rw [hK, this, mixProb_one]; rfl
    · rw [← g0] at h4
      have := h3' (hle.trans_lt h4)
      refine ⟨this, ?_⟩
      rw [hK, this, mixProb_zero]; rfl
    · rw [← g1] at h4
      rw [← g0] at h5
      have he : g ε = M.reward := by
        rcases lt_trichotomy (g ε) M.reward with h6 | h6 | h6
        · have := h3' h6
          rw [this] at h6
          exact absurd h5 h6.not_ge
        · exact h6
        · have := h2' h6
          rw [this] at h6
          exact absurd h4 h6.not_ge
      refine ⟨he, ?_, ?_⟩
      · rw [← g1]
        constructor
        · intro e; rw [← e]; exact he
        · intro e
          by_contra hne
          have := (hanti ε 1 h1.1 (lt_of_le_of_ne h1.2 hne) le_rfl).2 (by rw [he]; exact hr)
          linarith
      · rw [← g0]
        constructor
        · intro e; rw [← e]; exact he
        · intro e
          by_contra hne
          have := (hanti 0 ε le_rfl (lt_of_le_of_ne h1.1 (Ne.symm hne)) h1.2).2
            (by rw [e]; exact hr)
          linarith

/-- **Under-investment** (Laffont-Martimort, p. 344). Suppose that inducing effort is optimal with
full commitment, as in Section 7.3.3 (footnote 16). Without commitment the agent exerts effort with
a probability below one iff `ψ/Δν > Δθ q̄(ν₁)`, a strict inequality. If `ψ/Δν ≤ Δθ q̄(ν₁)`, the
equilibrium outcome is the optimal contract with full commitment. -/
theorem claim_9_under_investment (hν : 0 < M.effort.p0) {ε : ℝ} {K : RentContract ℝ}
    (h : HoldUpEq M ε K) : (ε < 1 ↔ M.Δθ * holdUpOutput M M.effort.p1 < M.reward) ∧
      (M.EffortEfficient → M.reward ≤ M.Δθ * holdUpOutput M M.effort.p1 →
        ε = 1 ∧ M.LimitedOptimal K) := by
  obtain ⟨hK, h1, h2, h3⟩ := (proposition_9_4 hν).2 ε K h
  have hkey : M.reward ≤ M.Δθ * holdUpOutput M M.effort.p1 → ε = 1 := by
    intro h4
    rcases h4.eq_or_lt with e | e
    · have h5 : M.reward ≤ M.Δθ * holdUpOutput M M.effort.p0 := by
        rw [e]
        exact mul_le_mul_of_nonneg_left (claim_9_rent_decreasing hν M.effort.p0_lt_p1
          M.effort.p1_lt_one).1 M.Δθ_pos.le
      exact (h3 e.ge h5).2.1.2 e.symm
    · exact (h1 e).1
  refine ⟨⟨fun h4 => ?_, fun h4 => ?_⟩, fun h63 h4 => ⟨hkey h4, ?_⟩⟩
  · by_contra hc
    push Not at hc
    exact h4.ne (hkey hc)
  · rcases h.mem.2.eq_or_lt with e | e
    · have := ((holdUpEq_iff hν ε K).1 h).2.2.2
      rw [e, mixProb_one] at this
      exact absurd (this h4) one_ne_zero
    · exact e
  · rw [hK, hkey h4, mixProb_one]
    have h5 := (M.proposition_7_5 h63 ((M.limited_optimal_iff _).2 rfl)).2.2.1 h4
    have h6 := (M.limited_optimal_iff M.limitedContract).2 rfl
    rw [h5] at h6
    exact h6

theorem sqrtMixed_holdUp {ψ : ℝ} (h : 0 < ψ) :
    holdUpOutput (sqrtMixed ψ h) (1 / 2) = 1 / 9 ∧
      holdUpOutput (sqrtMixed ψ h) (1 / 4) = 9 / 49 := by
  have o : ∀ c : ℝ, 0 < c → output (fun q => 2 * √q) c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have e : ∀ b, holdUpOutput (sqrtMixed ψ h) b = output (fun q => 2 * √q) (2 + b / (1 - b)) := by
    intro b
    have v := (Incentives.MixedModels.MixedModel.sqrtMixed_values h).2.2.2.1
    rw [holdUpOutput, v, mul_one]
    rfl
  constructor
  · rw [e, o _ (by norm_num)]; norm_num
  · rw [e, o _ (by norm_num)]; norm_num

/-- **Under-investment occurs**: with `ψ = 1/20` in the example of Section 7.3.3, inducing effort is
strictly better than not inducing it under full commitment, while without commitment the agent
exerts no effort in the only equilibrium. -/
theorem claim_9_under_investment_instance : ∃ M : Incentives.MixedModels.MixedModel,
    M.EffortEfficient ∧ M.payoff false M.noEffortContract < M.payoff true M.limitedContract ∧
      0 < M.effort.p0 ∧ ∀ ε K, HoldUpEq M ε K → ε = 0 := by
  have h0 : (0 : ℝ) < 1 / 20 := by norm_num
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := Incentives.MixedModels.MixedModel.sqrtMixed_values h0
  obtain ⟨w1, w2⟩ := sqrtMixed_holdUp h0
  have hp0 : (sqrtMixed (1 / 20) h0).effort.p0 = 1 / 4 := rfl
  have hp1 : (sqrtMixed (1 / 20) h0).effort.p1 = 1 / 2 := rfl
  have hν : 0 < (sqrtMixed (1 / 20) h0).effort.p0 := by rw [hp0]; norm_num
  refine ⟨sqrtMixed (1 / 20) h0, v8.2 (by norm_num), ?_, hν, fun ε K h => ?_⟩
  · have hS : ∀ q, (sqrtMixed (1 / 20) h0).surplusH q = 2 * √q - 2 * q := fun _ => rfl
    have a1 : (sqrtMixed (1 / 20) h0).effortOutput = 1 / 5 := by
      rw [Incentives.MixedModels.MixedModel.effortOutput, v4, v5]; norm_num
    have a2 : (sqrtMixed (1 / 20) h0).qiOpt = 1 / 5 := by
      rw [Incentives.MixedModels.MixedModel.qiOpt, Incentives.MixedModels.MixedModel.qSB, v3, a1,
        v2]
      norm_num
    have a3 : (sqrtMixed (1 / 20) h0).qeOpt = 1 := by
      rw [Incentives.MixedModels.MixedModel.qeOpt, a1, v1]; norm_num
    have a4 : (sqrtMixed (1 / 20) h0).qiZero = 9 / 49 := by
      have : output (sqrtMixed (1 / 20) h0).S (sqrtMixed (1 / 20) h0).costZero = 9 / 49 := by
        rw [← w2]; rfl
      rw [Incentives.MixedModels.MixedModel.qiZero, this, a1]; norm_num
    have s1 : √(9 / 49 : ℝ) = 3 / 7 := by
      rw [show (9 / 49 : ℝ) = (3 / 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have s2 : (11 / 25 : ℝ) ≤ √(1 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
    rw [one_div, Real.sqrt_inv] at s2
    simp only [Incentives.MixedModels.MixedModel.payoff, Binary.prob, Bool.false_eq_true,
      ↓reduceIte, hp0, hp1, Incentives.MixedModels.MixedModel.noEffortContract,
      Incentives.MixedModels.MixedModel.limitedContract, a2, a3, a4, v1, v4, v5, v6, hS, s1]
    norm_num
    linarith
  · refine ((proposition_9_4 hν).2 ε K h).2.2.1 ?_ |>.1
    rw [hp0, w2, v4, v5]
    norm_num

/-- **"When `ψ/Δν ≥ Δθ q̄(ν₁)`, under-investment occurs" fails at equality** (Laffont-Martimort, p.
344): with `ψ = 1/36` in the example, `ψ/Δν = Δθ q̄(ν₁) = 1/9`, effort is optimal with full
commitment, and without commitment the agent exerts effort for sure. -/
theorem claim_9_under_investment_printed_false : ∃ M : Incentives.MixedModels.MixedModel,
    M.EffortEfficient ∧ M.payoff false M.noEffortContract < M.payoff true M.limitedContract ∧
      0 < M.effort.p0 ∧ M.reward = M.Δθ * holdUpOutput M M.effort.p1 ∧
      (∃ K, HoldUpEq M 1 K) ∧ ∀ ε K, HoldUpEq M ε K → ε = 1 ∧ M.LimitedOptimal K := by
  have h0 : (0 : ℝ) < 1 / 36 := by norm_num
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ :=
    Incentives.MixedModels.MixedModel.sqrtMixed_values h0
  obtain ⟨w1, w2⟩ := sqrtMixed_holdUp h0
  have hp0 : (sqrtMixed (1 / 36) h0).effort.p0 = 1 / 4 := rfl
  have hp1 : (sqrtMixed (1 / 36) h0).effort.p1 = 1 / 2 := rfl
  have hν : 0 < (sqrtMixed (1 / 36) h0).effort.p0 := by
    change (0 : ℝ) < 1 / 4; norm_num
  have h63 := v8.2 (by norm_num)
  have he : (sqrtMixed (1 / 36) h0).reward =
      (sqrtMixed (1 / 36) h0).Δθ * holdUpOutput (sqrtMixed (1 / 36) h0)
        (sqrtMixed (1 / 36) h0).effort.p1 := by
    have : (sqrtMixed (1 / 36) h0).effort.p1 = 1 / 2 := rfl
    rw [this, w1, v4, v5]; norm_num
  have hall : ∀ ε K, HoldUpEq (sqrtMixed (1 / 36) h0) ε K →
      ε = 1 ∧ (sqrtMixed (1 / 36) h0).LimitedOptimal K :=
    fun ε K h => (claim_9_under_investment hν h).2 h63 he.le
  obtain ⟨⟨ε, K⟩, h, -⟩ := (proposition_9_4 hν).1
  refine ⟨_, h63, ?_, hν, he, ⟨K, ?_⟩, hall⟩
  · have hS : ∀ q, (sqrtMixed (1 / 36) h0).surplusH q = 2 * √q - 2 * q := fun _ => rfl
    have a1 : (sqrtMixed (1 / 36) h0).effortOutput = 1 / 9 := by
      rw [Incentives.MixedModels.MixedModel.effortOutput, v4, v5]; norm_num
    have a2 : (sqrtMixed (1 / 36) h0).qiOpt = 1 / 9 := by
      rw [Incentives.MixedModels.MixedModel.qiOpt, Incentives.MixedModels.MixedModel.qSB, v3, a1,
        v2]
      norm_num
    have a3 : (sqrtMixed (1 / 36) h0).qeOpt = 1 := by
      rw [Incentives.MixedModels.MixedModel.qeOpt, a1, v1]; norm_num
    have a4 : (sqrtMixed (1 / 36) h0).qiZero = 1 / 9 := by
      have : output (sqrtMixed (1 / 36) h0).S (sqrtMixed (1 / 36) h0).costZero = 9 / 49 := by
        rw [← w2]; rfl
      rw [Incentives.MixedModels.MixedModel.qiZero, this, a1]; norm_num
    have s1 : √(1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Incentives.MixedModels.MixedModel.payoff, Binary.prob, Bool.false_eq_true,
      ↓reduceIte, hp0, hp1, Incentives.MixedModels.MixedModel.noEffortContract,
      Incentives.MixedModels.MixedModel.limitedContract, a2, a3, a4, v1, v4, v5, v6, hS, s1]
    norm_num
  · have := (hall ε K h).1
    exact this ▸ h

end MixedModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The hold-up problem with a nonverifiable state (Section 9.5.2)

Laffont and Martimort, pp. 344-346. Principal and agent both learn the state before they bargain
over the gains from trade; nothing is contracted before the agent invests.

* `claim_9_bargained_shares`: with the Nash solution each party gets half of the first-best surplus.
* `equation_9_41`: when the agent invests, for any bargaining share `s`.
* `proposition_9_5`: under-investment, and for which disutilities it occurs.
* `claim_9_residual_agent`: no under-investment if the agent has all the bargaining power.
* `equation_9_42`, `claim_9_status_quo`: the contract `(t₀, q₀)` that solves the hold-up problem.
* `claim_9_principal_investment_printed_false`: this contract does not induce the principal to
  invest efficiently.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazard Incentives.NonVerifiability
open Incentives.MixedModels (sqrtMixed)

namespace MixedModel

variable (M : Incentives.MixedModels.MixedModel)

/-- The first-best surplus `W*` at the low cost. -/
noncomputable def bestL : ℝ := M.surplusL M.qL

/-- The first-best surplus `W̄*` at the high cost. -/
noncomputable def bestH : ℝ := M.surplusH M.qH

/-- The expected first-best surplus at the effort `e`. -/
noncomputable def expectedBest (e : Bool) : ℝ :=
  M.effort.prob e * bestL M + (1 - M.effort.prob e) * bestH M

/-- The agent's expected utility at the effort `e` when he gets the share `s` of the surplus in the
ex post bargaining (Laffont-Martimort, p. 345, with `s = 1/2`). -/
noncomputable def bargainValue (s : ℝ) (e : Bool) : ℝ :=
  s * expectedBest M e - M.effort.disutility e

/-- Effort is undersupplied: it is socially optimal, but the agent prefers not to exert it. -/
def UnderInvestment (s : ℝ) : Prop :=
  M.EffortEfficient ∧ bargainValue M s true < bargainValue M s false

/-- The same model with the disutility `ψ` of effort. -/
def withPsi (ψ : ℝ) (h : 0 < ψ) : Incentives.MixedModels.MixedModel :=
  { M with effort := { M.effort with psi := ψ, psi_pos := h } }

variable {M}

/-- **p. 345** (Laffont-Martimort): with the Nash bargaining solution (6.1)-(6.3) the agent gets
half of the first-best surplus in each state, so his expected utility is `bargainValue M (1/2)`. -/
theorem claim_9_bargained_shares {tL qL' tH qH' : ℝ}
    (hL : IsRational M.base M.θL qL' tL ∧ ∀ q t, IsRational M.base M.θL q t →
      (M.S q - t) * (t - M.θL * q) ≤ (M.S qL' - tL) * (tL - M.θL * qL'))
    (hH : IsRational M.base M.θH qH' tH ∧ ∀ q t, IsRational M.base M.θH q t →
      (M.S q - t) * (t - M.θH * q) ≤ (M.S qH' - tH) * (tH - M.θH * qH')) (e : Bool) :
    M.effort.prob e * (tL - M.θL * qL') + (1 - M.effort.prob e) * (tH - M.θH * qH') -
        M.effort.disutility e = bargainValue M (1 / 2) e ∧
      M.effort.prob e * (M.S qL' - tL) + (1 - M.effort.prob e) * (M.S qH' - tH) =
        1 / 2 * expectedBest M e := by
  obtain ⟨a1, a2⟩ := (equation_6_1_2 (M := M.base) (θ := M.θL) le_rfl).1 hL
  obtain ⟨b1, b2⟩ := (equation_6_1_2 (M := M.base) (θ := M.θH) M.θ_lt.le).1 hH
  have e1 : qL' = M.qL := a1
  have e2 : qH' = M.qH := b1
  have e3 : tL = (M.S M.qL + M.θL * M.qL) / 2 := a2
  have e4 : tH = (M.S M.qH + M.θH * M.qH) / 2 := b2
  simp only [bargainValue, expectedBest, bestL, bestH, Incentives.MixedModels.MixedModel.surplusL,
    Incentives.MixedModels.MixedModel.surplusH, e1, e2, e3, e4]
  constructor <;> ring

theorem bargainValue_diff (s : ℝ) : bargainValue M s true - bargainValue M s false =
    s * (M.effort.dp * (bestL M - bestH M)) - M.effort.psi := by
  simp only [bargainValue, expectedBest, Binary.prob, Binary.disutility, Binary.dp, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- **(9.41)** (Laffont-Martimort, p. 345): with the share `s` the agent strictly prefers to invest
iff `s Δν (W* - W̄*) > ψ`. The book has `s = 1/2`. -/
theorem equation_9_41 (s : ℝ) : (bargainValue M s false < bargainValue M s true ↔
      M.effort.psi < s * (M.effort.dp * (bestL M - bestH M))) ∧
    (bargainValue M s true < bargainValue M s false ↔
      s * (M.effort.dp * (bestL M - bestH M)) < M.effort.psi) := by
  have h := bargainValue_diff (M := M) s
  constructor <;> constructor <;> intro h1 <;> linarith

/-- **Proposition 9.5** (Laffont-Martimort, p. 345). The agent under-invests iff
`s Δν (W* - W̄*) < ψ < Δν (W* - W̄*)`. For every share `s < 1` there are disutilities `ψ` with this
property whenever `W* > W̄*`; for the Nash solution, `s = 1/2`, for example. -/
theorem proposition_9_5 {s : ℝ} (hs : s < 1) :
    (UnderInvestment M s ↔ s * (M.effort.dp * (bestL M - bestH M)) < M.effort.psi ∧
      M.effort.psi < M.effort.dp * (bestL M - bestH M)) ∧
    (bestH M < bestL M → ∃ ψ, ∃ h : 0 < ψ, UnderInvestment (withPsi M ψ h) s) := by
  have key : ∀ N : Incentives.MixedModels.MixedModel, UnderInvestment N s ↔
      s * (N.effort.dp * (bestL N - bestH N)) < N.effort.psi ∧
        N.effort.psi < N.effort.dp * (bestL N - bestH N) := fun N => by
    rw [UnderInvestment, (equation_9_41 (M := N) s).2, and_comm]; rfl
  refine ⟨key M, fun hW => ?_⟩
  have h1 := mul_pos M.effort.dp_pos (sub_pos.2 hW)
  set G := M.effort.dp * (bestL M - bestH M) with hG
  have h2 : max 0 (s * G) < G := max_lt h1 (by nlinarith)
  have h3 : 0 < (max 0 (s * G) + G) / 2 := by linarith [le_max_left 0 (s * G)]
  refine ⟨_, h3, (key _).2 ⟨?_, ?_⟩⟩
  · change s * G < (max 0 (s * G) + G) / 2
    linarith [le_max_right 0 (s * G)]
  · change (max 0 (s * G) + G) / 2 < G
    linarith

/-- **Remark, first solution** (Laffont-Martimort, p. 345): if the agent has all the bargaining
power, his incentives are the social ones, and he invests iff this is efficient. -/
theorem claim_9_residual_agent : ¬ UnderInvestment M 1 ∧
    (bargainValue M 1 false < bargainValue M 1 true ↔ M.EffortEfficient) := by
  have h : bargainValue M 1 false < bargainValue M 1 true ↔ M.EffortEfficient := by
    rw [(equation_9_41 (M := M) 1).1, one_mul]; rfl
  exact ⟨fun ⟨h1, h2⟩ => absurd (h.2 h1) h2.not_gt, h⟩

/-- **(9.42)** (Laffont-Martimort, pp. 345-346). In the state `θ`, given the status quo `(t₀, q₀)`,
the principal's problem has exactly one solution: the first-best output with a payment that makes
(9.42) bind. The agent's payoff is that of the status quo. -/
theorem equation_9_42 {θ t0 q0 : ℝ} (hθ : M.θL ≤ θ) (o : ℝ × ℝ) :
    IsBest (fun o : ℝ × ℝ => 0 ≤ o.1 ∧ o.2 - θ * o.1 ≥ t0 - θ * q0) (fun o => M.S o.1 - o.2) o ↔
      o = (output M.S θ, θ * output M.S θ + (t0 - θ * q0)) := by
  have hs : OutputMax (fun x => M.S x - θ * x) (output M.S θ) := firstBest_spec (M := M.base) hθ
  have hf : (fun o : ℝ × ℝ => 0 ≤ o.1 ∧ o.2 - θ * o.1 ≥ t0 - θ * q0)
      (output M.S θ, θ * output M.S θ + (t0 - θ * q0)) := ⟨hs.1, by simp only; linarith⟩
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := h3 _ hf
    have h5 := hs.2 _ h1
    simp only at h4 h5
    have h6 : o.1 = output M.S θ := by
      by_contra hne
      have := (M.surplus.net θ).max_strict hs h1 hne
      linarith
    rw [h6] at h2 h4
    exact Prod.ext h6 (by simp only; linarith)
  · rintro rfl
    refine ⟨hf, fun o ho => ?_⟩
    have := hs.2 _ ho.1
    simp only at this ⊢
    linarith [ho.2]

variable (M)

/-- The status quo output of p. 346: `Δν Δθ q₀ = ψ`. -/
noncomputable def statusOutput : ℝ := M.reward / M.Δθ

/-- The status quo transfer of p. 346: `t₀ = (ν₁ θL + (1 - ν₁) θH) q₀ + ψ`. -/
noncomputable def statusTransfer : ℝ :=
  (M.effort.p1 * M.θL + (1 - M.effort.p1) * M.θH) * statusOutput M + M.effort.psi

/-- The agent's expected utility when the status quo `(t₀, q₀)` is renegotiated ex post by a
principal with all the bargaining power. -/
def statusAgent (t0 q0 : ℝ) (e : Bool) : ℝ :=
  M.effort.prob e * (t0 - M.θL * q0) + (1 - M.effort.prob e) * (t0 - M.θH * q0) -
    M.effort.disutility e

/-- The principal's expected payoff in the same situation when the probability of the low cost is
`b`. -/
noncomputable def statusPrincipal (t0 q0 b : ℝ) : ℝ :=
  b * (bestL M - (t0 - M.θL * q0)) + (1 - b) * (bestH M - (t0 - M.θH * q0))

variable {M}

/-- **Remark, second solution** (Laffont-Martimort, pp. 345-346). The agent's gain from effort is
`Δν Δθ q₀ - ψ`, whatever `t₀`. At the status quo of the book he is indifferent, so that exerting
effort is optimal for him, his expected utility is zero, and the principal gets the first-best
payoff `ν₁ W* + (1 - ν₁) W̄* - ψ`. With a slightly larger `q₀` effort is strictly optimal. -/
theorem claim_9_status_quo :
    (∀ t0 q0, statusAgent M t0 q0 true - statusAgent M t0 q0 false =
      M.effort.dp * (M.Δθ * q0) - M.effort.psi) ∧
    M.effort.dp * (M.Δθ * statusOutput M) = M.effort.psi ∧
    statusAgent M (statusTransfer M) (statusOutput M) true = 0 ∧
    statusAgent M (statusTransfer M) (statusOutput M) false = 0 ∧
    statusPrincipal M (statusTransfer M) (statusOutput M) M.effort.p1 = M.firstBestValue ∧
    ∀ t0 q0, statusOutput M < q0 → statusAgent M t0 q0 false < statusAgent M t0 q0 true := by
  have h1 : ∀ t0 q0, statusAgent M t0 q0 true - statusAgent M t0 q0 false =
      M.effort.dp * (M.Δθ * q0) - M.effort.psi := by
    intro t0 q0
    simp only [statusAgent, Binary.prob, Binary.disutility, Binary.dp, ↓reduceIte,
      Bool.false_eq_true, Incentives.MixedModels.MixedModel.Δθ]
    ring
  have h2 : M.effort.dp * (M.Δθ * statusOutput M) = M.effort.psi := by
    rw [statusOutput, mul_div_cancel₀ _ M.Δθ_pos.ne', M.dp_mul_reward]
  have h3 : statusAgent M (statusTransfer M) (statusOutput M) true = 0 := by
    simp only [statusAgent, statusTransfer, Binary.prob, Binary.disutility, ↓reduceIte]
    ring
  refine ⟨h1, h2, h3, ?_, ?_, fun t0 q0 h => ?_⟩
  · have := h1 (statusTransfer M) (statusOutput M)
    linarith
  · simp only [statusPrincipal, statusTransfer, Incentives.MixedModels.MixedModel.firstBestValue,
      bestL, bestH]
    ring
  · have h4 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h M.Δθ_pos) M.effort.dp_pos
    linarith [h1 t0 q0]

/-- **"This procedure would also induce him to invest efficiently" is false** (Laffont-Martimort,
p. 346) once `(t₀, q₀)` is fixed before the principal invests. If his investment raises the
probability of the low cost by `x`, the social gain is `x (W* - W̄*)`, but he gains only
`x (W* - W̄* - Δθ q₀)`, since the agent's status quo payoff rises as well. So whenever `W* > W̄*`
and `q₀ > 0`, there are costs of investment at which investing is efficient but unprofitable for
the principal. -/
theorem claim_9_principal_investment_printed_false {t0 q0 : ℝ} (hq : 0 < q0)
    (hW : bestH M < bestL M) :
    (∀ b x, statusPrincipal M t0 q0 (b + x) - statusPrincipal M t0 q0 b =
      x * (bestL M - bestH M - M.Δθ * q0)) ∧
    ∀ b x, 0 < x → ∃ k, 0 < k ∧ k < x * (bestL M - bestH M) ∧
      statusPrincipal M t0 q0 (b + x) - k < statusPrincipal M t0 q0 b := by
  have h : ∀ b x, statusPrincipal M t0 q0 (b + x) - statusPrincipal M t0 q0 b =
      x * (bestL M - bestH M - M.Δθ * q0) := by
    intro b x
    simp only [statusPrincipal, Incentives.MixedModels.MixedModel.Δθ]
    ring
  refine ⟨h, fun b x hx => ?_⟩
  have h1 := mul_pos hx (sub_pos.2 hW)
  have h2 := mul_pos hx (mul_pos M.Δθ_pos hq)
  set G := x * (bestL M - bestH M) with hG
  set L := x * (M.Δθ * q0) with hL
  have h3 : max 0 (G - L) < G := max_lt h1 (by linarith)
  refine ⟨(max 0 (G - L) + G) / 2, by linarith [le_max_left 0 (G - L)], by linarith, ?_⟩
  have h4 := h b x
  have h5 : x * (bestL M - bestH M - M.Δθ * q0) = G - L := by rw [hG, hL]; ring
  linarith [le_max_right 0 (G - L)]

/-- In the example of Section 7.3.3 `W* = 1 > W̄* = 1/2`, so the hypothesis of `proposition_9_5` and
`claim_9_principal_investment_printed_false` holds. With `ψ = 1/10` the agent under-invests at the
Nash solution. -/
theorem underInvestment_instance (ψ : ℝ) (h : 0 < ψ) :
    bestL (sqrtMixed ψ h) = 1 ∧ bestH (sqrtMixed ψ h) = 1 / 2 ∧
      UnderInvestment (sqrtMixed (1 / 10) (by norm_num)) (1 / 2) := by
  have key : ∀ (ψ : ℝ) (h : 0 < ψ), bestL (sqrtMixed ψ h) = 1 ∧ bestH (sqrtMixed ψ h) = 1 / 2 := by
    intro ψ h
    obtain ⟨v1, v2, -, -, -, v6, v7, -⟩ := Incentives.MixedModels.MixedModel.sqrtMixed_values h
    exact ⟨by rw [bestL, v1, v6], by rw [bestH, v2, v7]⟩
  refine ⟨(key ψ h).1, (key ψ h).2, (proposition_9_5 (by norm_num)).1.2 ?_⟩
  rw [(key _ _).1, (key _ _).2]
  simp only [sqrtMixed, Binary.dp]
  norm_num

end MixedModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Menus of linear contracts under adverse selection: the second best (Section 9.6.1)

Laffont and Martimort, pp. 346-347. Types are continuously distributed on `[θ̲, θ̄]`, and the cost
of output is `θ c(q)` with `c` convex.

* `LinearMenuModel`: the model. The effort `x = c(q)` turns it into the model of Appendix 2.1 with
  the surplus function `S ∘ c⁻¹` (`effortSurplus`).
* `LinearMenuModel.claim_9_second_best`: the optimal mechanism among all mechanisms.
* `LinearMenuModel.equation_9_43`, `LinearMenuModel.equation_9_44`: its output and rent.
* `LinearMenuModel.claim_9_tariff`: the nonlinear schedule, (9.45) and (9.46).
* `LinearMenuModel.schedule_facts`: with a continuous density the schedule of outputs is continuous,
  positive and strictly decreasing.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction MeasureTheory

/-- **The model of Section 9.6.1** (Laffont-Martimort, p. 346). The surplus `S` is concave, possibly
linear, and `c` is strictly convex. `attain` ensures that the most efficient type's first best
exists. -/
structure LinearMenuModel where
  /-- The surplus. -/
  S : ℝ → ℝ
  /-- The marginal surplus. -/
  S' : ℝ → ℝ
  /-- The cost function; the cost of the type `θ` is `θ c(q)`. -/
  c : ℝ → ℝ
  /-- The marginal cost function. -/
  c' : ℝ → ℝ
  /-- The distribution of types. -/
  D : MWG.MechanismDesign.TypeDensity
  S_zero : S 0 = 0
  S_cont : ContinuousOn S (Set.Ici 0)
  S_deriv : ∀ q, 0 < q → HasDerivAt S (S' q) q
  S_pos : ∀ q, 0 < q → 0 < S' q
  S_anti : AntitoneOn S' (Set.Ioi 0)
  c_zero : c 0 = 0
  c_cont : ContinuousOn c (Set.Ici 0)
  c_deriv : ∀ q, 0 < q → HasDerivAt c (c' q) q
  c_pos : ∀ q, 0 < q → 0 < c' q
  c_mono : StrictMonoOn c' (Set.Ioi 0)
  lo_pos : 0 < D.lo
  attain : ∃ b, 0 < b ∧ S' b < D.lo * c' b

namespace LinearMenuModel

variable (M : LinearMenuModel)

theorem c_strictMonoOn : StrictMonoOn M.c (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) M.c_cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(M.c_deriv x hx).deriv]
  exact M.c_pos x hx

theorem c_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ M.c q := by
  have := M.c_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  rwa [M.c_zero] at this

/-- Minus the cost belongs to the class of concave functions of Chapter 2, also after adding a
linear term and scaling. -/
theorem linear_sub_cost (m : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ConcaveFn (fun q => m * q - θ * M.c q) (fun q => m - θ * M.c' q) where
  cont := (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul M.c_cont)
  deriv q hq := by
    have h := ((hasDerivAt_id' q).const_mul m).sub ((M.c_deriv q hq).const_mul θ)
    rw [mul_one] at h
    exact h
  anti x hx y hy hxy := by
    have := mul_lt_mul_of_pos_left (M.c_mono hx hy hxy) hθ
    simp only
    linarith

/-- Every nonnegative effort is the cost of some output. -/
theorem c_surj {x : ℝ} (hx : 0 ≤ x) : ∃ q, 0 ≤ q ∧ M.c q = x := by
  have h1 := M.c_pos 1 one_pos
  set b := 1 + x / M.c' 1 with hb
  have hb0 : 0 ≤ b := by positivity
  have h2 := (M.linear_sub_cost 0 one_pos).le_tangent one_pos hb0
  have h3 : M.c' 1 * (b - 1) = x := by rw [hb]; field_simp; ring
  have h4 := M.c_nonneg zero_le_one
  obtain ⟨q, hq, hqx⟩ := intermediate_value_Icc hb0 (M.c_cont.mono fun y hy => Set.mem_Ici.2 hy.1)
    (show x ∈ Set.Icc (M.c 0) (M.c b) from ⟨by rw [M.c_zero]; exact hx, by linarith⟩)
  exact ⟨q, hq.1, hqx⟩

/-- The output that costs the effort `x`. -/
noncomputable def costInv (x : ℝ) : ℝ :=
  open Classical in if h : ∃ q, 0 ≤ q ∧ M.c q = x then h.choose else 0

theorem costInv_spec {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.costInv x ∧ M.c (M.costInv x) = x := by
  have h := M.c_surj hx
  unfold costInv
  split_ifs
  exact h.choose_spec

theorem costInv_c {q : ℝ} (hq : 0 ≤ q) : M.costInv (M.c q) = q := by
  have h := M.costInv_spec (M.c_nonneg hq)
  exact M.c_strictMonoOn.injOn (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 hq) h.2

theorem costInv_strictMonoOn : StrictMonoOn M.costInv (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 := M.costInv_spec (Set.mem_Ici.1 hx)
  have h2 := M.costInv_spec (Set.mem_Ici.1 hy)
  refine (M.c_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 h1.1) (Set.mem_Ici.2 h2.1)).1 ?_
  rwa [h1.2, h2.2]

theorem costInv_zero : M.costInv 0 = 0 := by
  have := M.costInv_c le_rfl
  rwa [M.c_zero] at this

theorem costInv_pos {x : ℝ} (hx : 0 < x) : 0 < M.costInv x := by
  have := M.costInv_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  rwa [M.costInv_zero] at this

theorem costInv_image : M.costInv '' Set.Ici 0 = Set.Ici 0 := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (M.costInv_spec hx).1
  · intro hq
    exact ⟨M.c q, M.c_nonneg hq, M.costInv_c hq⟩

theorem costInv_continuousOn : ContinuousOn M.costInv (Set.Ici 0) := by
  intro x hx
  rcases (Set.mem_Ici.1 hx).eq_or_lt with h | h
  · rw [← h]
    refine continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin
      M.costInv_strictMonoOn.monotoneOn self_mem_nhdsWithin ?_
    rw [M.costInv_image, M.costInv_zero]
    exact self_mem_nhdsWithin
  · refine (continuousAt_of_monotoneOn_of_image_mem_nhds M.costInv_strictMonoOn.monotoneOn
      (Ici_mem_nhds h) ?_).continuousWithinAt
    rw [M.costInv_image]
    exact Ici_mem_nhds (M.costInv_pos h)

theorem costInv_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt M.costInv (M.c' (M.costInv x))⁻¹ x := by
  have hp := M.costInv_pos hx
  refine HasDerivAt.of_local_left_inverse
    (M.costInv_continuousOn.continuousAt (Ici_mem_nhds hx)) (M.c_deriv _ hp)
    (M.c_pos _ hp).ne' ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (M.costInv_spec hy.le).2

/-- The surplus as a function of the effort `x = c(q)`. -/
noncomputable def effortSurplus (x : ℝ) : ℝ := M.S (M.costInv x)

/-- The marginal surplus of effort, `S'(q)/c'(q)`. -/
noncomputable def effortMarginal (x : ℝ) : ℝ := M.S' (M.costInv x) / M.c' (M.costInv x)

/-- In terms of effort the model satisfies the standing assumptions of Chapter 2. -/
theorem effortSurplus_fn : SurplusFn M.effortSurplus M.effortMarginal where
  zero := by rw [effortSurplus, M.costInv_zero, M.S_zero]
  cont := M.S_cont.comp M.costInv_continuousOn fun _ hx => Set.mem_Ici.2 (M.costInv_spec hx).1
  deriv x hx := by
    have h := (M.S_deriv _ (M.costInv_pos hx)).comp x (M.costInv_deriv hx)
    exact h.congr_deriv (by rw [effortMarginal, div_eq_mul_inv])
  pos x hx := div_pos (M.S_pos _ (M.costInv_pos hx)) (M.c_pos _ (M.costInv_pos hx))
  anti x hx y hy hxy := by
    have hx' := M.costInv_pos (Set.mem_Ioi.1 hx)
    have hy' := M.costInv_pos (Set.mem_Ioi.1 hy)
    have hlt := M.costInv_strictMonoOn (Set.mem_Ici.2 (Set.mem_Ioi.1 hx).le)
      (Set.mem_Ici.2 (Set.mem_Ioi.1 hy).le) hxy
    have h1 := M.S_anti (Set.mem_Ioi.2 hx') (Set.mem_Ioi.2 hy') hlt.le
    have h2 := M.c_mono (Set.mem_Ioi.2 hx') (Set.mem_Ioi.2 hy') hlt
    simp only [effortMarginal]
    exact div_lt_div₀' h1 h2 (M.S_pos _ hx') (M.c_pos _ hx')

theorem effort_attain : ∃ b, 0 < b ∧ M.effortMarginal b < M.D.lo := by
  obtain ⟨b, hb, h⟩ := M.attain
  have hc : 0 < M.c b := by
    have := M.c_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hb.le) hb
    rwa [M.c_zero] at this
  refine ⟨M.c b, hc, ?_⟩
  rw [effortMarginal, M.costInv_c hb.le, div_lt_iff₀ (M.c_pos b hb)]
  exact h

/-- The second-best effort. -/
noncomputable def effort (θ : ℝ) : ℝ := sbOutput M.effortSurplus M.D θ

/-- The second-best output `q^SB(θ)`. -/
noncomputable def qSB (θ : ℝ) : ℝ := M.costInv (M.effort θ)

/-- The transfer `t^SB(θ)`. -/
noncomputable def tSB (θ : ℝ) : ℝ := (sbMechanism M.effortSurplus M.D).2 θ

/-- Feasible mechanisms `(q, t)`: nonnegative outputs, all incentive constraints and all
participation constraints. -/
def Feasible (m : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ m.1 θ) ∧
    (∀ θ ∈ Set.Icc M.D.lo M.D.hi, ∀ θ' ∈ Set.Icc M.D.lo M.D.hi,
      m.2 θ' - θ * M.c (m.1 θ') ≤ m.2 θ - θ * M.c (m.1 θ)) ∧
    ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ m.2 θ - θ * M.c (m.1 θ)

variable {M}

theorem effort_spec {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) :
    OutputMax (fun x => M.effortSurplus x - virtualCost M.D θ * x) (M.effort θ) :=
  sbOutput_spec M.effortSurplus_fn M.effort_attain hθ

theorem qSB_facts {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) :
    0 ≤ M.qSB θ ∧ M.c (M.qSB θ) = M.effort θ := M.costInv_spec (effort_spec hθ).1

/-- **The second best** (Laffont-Martimort, p. 346). Under the monotone hazard rate property
`(q^SB, t^SB)` is optimal among all mechanisms that satisfy the incentive and participation
constraints of all types. -/
theorem claim_9_second_best (hM : MonotoneHazard M.D) :
    IsBest M.Feasible (screenPayoff M.S M.D) (M.qSB, M.tSB) := by
  have hle := M.D.lo_lt_hi.le
  have hS := M.effortSurplus_fn
  have h := (claim_2_continuum_optimal_iff hS M.effort_attain hM).1
  have hpay : ∀ m : (ℝ → ℝ) × (ℝ → ℝ), (∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ m.1 θ) →
      screenPayoff M.S M.D m = screenPayoff M.effortSurplus M.D (fun θ => M.c (m.1 θ), m.2) := by
    intro m hm
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    simp only [effortSurplus, M.costInv_c (hm θ hθ)]
  have hfeas : ∀ m : (ℝ → ℝ) × (ℝ → ℝ), M.Feasible m →
      ScreenFeasible M.D (fun θ => M.c (m.1 θ), m.2) := fun m hm =>
    ⟨fun θ hθ => M.c_nonneg (hm.1 θ hθ), hm.2.1, hm.2.2⟩
  have hf := h.1
  have e : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, (sbMechanism M.effortSurplus M.D).1 θ = M.c (M.qSB θ) :=
    fun θ hθ => (qSB_facts hθ).2.symm
  refine ⟨⟨fun θ hθ => (qSB_facts hθ).1, fun θ hθ θ' hθ' => ?_, fun θ hθ => ?_⟩,
    fun m hm => ?_⟩
  · have := hf.2.1 θ hθ θ' hθ'
    rw [e θ hθ, e θ' hθ'] at this
    exact this
  · have := hf.2.2 θ hθ
    rw [e θ hθ] at this
    exact this
  · rw [hpay m hm.1, hpay _ fun θ hθ => (qSB_facts hθ).1]
    refine (h.2 _ (hfeas m hm)).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    simp only [tSB]
    rw [← e θ hθ]

/-- **(9.43)** (Laffont-Martimort, p. 346). A positive second-best output satisfies
`S'(q) = (θ + F(θ)/f(θ)) c'(q)`. -/
theorem equation_9_43 {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) (hq : 0 < M.qSB θ) :
    M.S' (M.qSB θ) = (θ + M.D.cdf θ / M.D.dens θ) * M.c' (M.qSB θ) := by
  have hx : 0 < M.effort θ := by
    rcases (effort_spec hθ).1.eq_or_lt with e | e
    · rw [qSB, ← e, M.costInv_zero] at hq
      exact absurd hq (lt_irrefl _)
    · exact e
  have h := (M.effortSurplus_fn.output_iff_foc hx).1 (effort_spec hθ)
  rwa [effortMarginal, div_eq_iff (M.c_pos _ (M.costInv_pos hx)).ne'] at h

/-- **(9.44)** (Laffont-Martimort, p. 347). The rent of the type `θ` is `∫_θ^θ̄ c(q^SB(x)) dx`. -/
theorem equation_9_44 (hM : MonotoneHazard M.D) {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) :
    M.tSB θ - θ * M.c (M.qSB θ) = ∫ x in θ..M.D.hi, M.c (M.qSB x) := by
  have h := (equation_2_144 M.effortSurplus_fn M.effort_attain hM hθ).1
  have e1 : (sbMechanism M.effortSurplus M.D).1 θ = M.c (M.qSB θ) := (qSB_facts hθ).2.symm
  rw [e1] at h
  rw [tSB, h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ.2] at hx
  exact (qSB_facts ⟨hθ.1.trans hx.1, hx.2⟩).2.symm

/-- The least efficient type's output is positive: `S'` exceeds the virtual marginal cost somewhere.
It is implied by the Inada condition. -/
def Interior (M : LinearMenuModel) : Prop :=
  ∃ a, 0 < a ∧ virtualCost M.D M.D.hi * M.c' a < M.S' a

/-- Under the monotone hazard rate property and `Interior`, all outputs are positive and output is
strictly decreasing in the type (Laffont-Martimort, p. 347, "invertible"). If the density is
continuous, output is continuous. -/
theorem schedule_facts (hM : MonotoneHazard M.D) (hI : M.Interior) :
    (∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 < M.effort θ ∧ 0 < M.qSB θ) ∧
      StrictAntiOn M.effort (Set.Icc M.D.lo M.D.hi) ∧
      StrictAntiOn M.qSB (Set.Icc M.D.lo M.D.hi) ∧
      (ContinuousOn M.D.dens (Set.Icc M.D.lo M.D.hi) →
        ContinuousOn M.qSB (Set.Icc M.D.lo M.D.hi)) := by
  have hS := M.effortSurplus_fn
  have hhi : M.D.hi ∈ Set.Icc M.D.lo M.D.hi := Set.right_mem_Icc.2 M.D.lo_lt_hi.le
  obtain ⟨n1, n2⟩ := claim_2_no_bunching hS M.effort_attain hM
  have h1 : 0 < M.effort M.D.hi := by
    refine (hS.output_pos_iff (effort_spec hhi)).2 ?_
    obtain ⟨a, ha, h⟩ := hI
    have hc : 0 < M.c a := by
      have := M.c_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha.le) ha
      rwa [M.c_zero] at this
    refine ⟨M.c a, hc, ?_⟩
    rw [effortMarginal, M.costInv_c ha.le, lt_div_iff₀ (M.c_pos a ha)]
    exact h
  have h2 : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 < M.effort θ := fun θ hθ =>
    h1.trans_le (n1 hθ hhi hθ.2)
  have h3 : StrictAntiOn M.effort (Set.Icc M.D.lo M.D.hi) := fun x hx y hy hxy =>
    n2 x hx y hy hxy (h2 x hx)
  refine ⟨fun θ hθ => ⟨h2 θ hθ, M.costInv_pos (h2 θ hθ)⟩, h3, fun x hx y hy hxy =>
    M.costInv_strictMonoOn (Set.mem_Ici.2 (h2 y hy).le) (Set.mem_Ici.2 (h2 x hx).le)
      (h3 hx hy hxy), fun hc => ?_⟩
  exact M.costInv_continuousOn.comp (sbOutput_continuousOn hS M.effort_attain hc)
    fun θ hθ => Set.mem_Ici.2 (h2 θ hθ).le

/-- **The nonlinear schedule, (9.45)-(9.46)** (Laffont-Martimort, p. 347). There is a schedule `T`
of payments with `T(q^SB(θ)) = t^SB(θ)`. From it each type `θ` has `q^SB(θ)` as his only best output
among those offered, and the marginal payment is `T'(q^SB(θ)) = θ c'(q^SB(θ))`, the first-order
condition of his choice. -/
theorem claim_9_tariff (hM : MonotoneHazard M.D) (hI : M.Interior) : ∃ T : ℝ → ℝ,
    ∀ θ ∈ Set.Icc M.D.lo M.D.hi, T (M.qSB θ) = M.tSB θ ∧
      (∀ θ' ∈ Set.Icc M.D.lo M.D.hi, θ' ≠ θ →
        T (M.qSB θ') - θ * M.c (M.qSB θ') < T (M.qSB θ) - θ * M.c (M.qSB θ)) ∧
      HasDerivWithinAt T (θ * M.c' (M.qSB θ)) (M.qSB '' Set.Icc M.D.lo M.D.hi) (M.qSB θ) := by
  classical
  obtain ⟨hpos, hanti, -, -⟩ := schedule_facts hM hI
  have hIC := (sbMechanism_feasible M.effortSurplus_fn M.effort_attain hM).1.2.1
  have hinj := hanti.injOn
  set ψ : ℝ → ℝ := fun x => if h : ∃ θ ∈ Set.Icc M.D.lo M.D.hi, M.effort θ = x then h.choose
    else M.D.lo with hψ
  have hψs : ∀ x ∈ M.effort '' Set.Icc M.D.lo M.D.hi,
      ψ x ∈ Set.Icc M.D.lo M.D.hi ∧ M.effort (ψ x) = x := by
    intro x hx
    have h : ∃ θ ∈ Set.Icc M.D.lo M.D.hi, M.effort θ = x := hx
    simp only [hψ]
    split_ifs
    exact h.choose_spec
  have hψe : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, ψ (M.effort θ) = θ := fun θ hθ =>
    hinj (hψs _ ⟨θ, hθ, rfl⟩).1 hθ (hψs _ ⟨θ, hθ, rfl⟩).2
  have hT : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, (fun x => M.tSB (ψ x)) (M.effort θ) = M.tSB θ :=
    fun θ hθ => by simp only [hψe θ hθ]
  refine ⟨fun q => M.tSB (ψ (M.c q)), fun θ hθ => ⟨?_, fun θ' hθ' hne => ?_, ?_⟩⟩
  · simp only [(qSB_facts hθ).2]; exact hT θ hθ
  · simp only [(qSB_facts hθ).2, (qSB_facts hθ').2]
    exact claim_2_tariff_choice (T := fun x => M.tSB (ψ x)) hIC hanti hT hθ ⟨θ', hθ', rfl⟩
      fun h => hne (hinj hθ' hθ h)
  · have h1 := claim_2_tariff_deriv (T := fun x => M.tSB (ψ x)) hIC hanti hT hψs
      (x := M.effort θ) ⟨θ, hθ, rfl⟩
    have hθe := hψe θ hθ
    have h2 := (M.c_deriv _ (hpos θ hθ).2).hasDerivWithinAt
      (s := M.qSB '' Set.Icc M.D.lo M.D.hi)
    rw [hθe, ← (qSB_facts hθ).2] at h1
    refine h1.comp (M.qSB θ) h2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (qSB_facts hx).2.symm⟩

end LinearMenuModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The menu of tangents (Proposition 9.6)

Laffont and Martimort, pp. 347-350.

* `LinearMenuModel.tangent_below`: when `θ c'(q^SB(θ))` is nonincreasing in `θ`, the schedule of
  payments lies above all its tangents; `LinearMenuModel.claim_9_schedule_convex`: it is convex.
* `LinearMenuModel.claim_9_tangent_menu`: then every type prefers his own tangent and the output
  `q^SB(θ)` to every other tangent with **every** output `q ≥ 0`. The book checks the Hessian at one
  point, which gives a local maximum only.
* `LinearMenuModel.proposition_9_6`: the assumptions of the proposition imply all this.
* `equation_9_47`, `equation_9_48`, `equation_9_49`: the derivatives, pointwise.
* `equation_9_51_52`, `equation_9_53`, `equation_9_53_printed_false`: the first-order conditions and
  the corrected Hessian.
* `claim_9_noise`: noise in the observation of output does not matter.
* `linearMenuExample`: a concrete instance.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction MeasureTheory

namespace LinearMenuModel

variable {M : LinearMenuModel}

/-- The slope `θ c'(q^SB(θ))` of the schedule at the output of the type `θ`, (9.46). -/
noncomputable def slope (M : LinearMenuModel) (θ : ℝ) : ℝ := θ * M.c' (M.qSB θ)

/-- The tangent (9.50) at the output of the type `θ₀`. -/
noncomputable def tangent (M : LinearMenuModel) (θ0 q : ℝ) : ℝ :=
  M.tSB θ0 + M.slope θ0 * (q - M.qSB θ0)

/-- The hypotheses of this file: monotone hazard rate, continuous density, positive outputs, and a
nonincreasing slope `θ c'(q^SB(θ))`, which is the convexity of the schedule. -/
structure ConvexCase (M : LinearMenuModel) : Prop where
  hazard : MonotoneHazard M.D
  dens_cont : ContinuousOn M.D.dens (Set.Icc M.D.lo M.D.hi)
  interior : M.Interior
  slope_anti : AntitoneOn M.slope (Set.Icc M.D.lo M.D.hi)

/-- The incentive constraint of the optimal mechanism. -/
theorem sb_incentive (hM : MonotoneHazard M.D) {θ θ' : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi)
    (hθ' : θ' ∈ Set.Icc M.D.lo M.D.hi) :
    M.tSB θ' - θ * M.c (M.qSB θ') ≤ M.tSB θ - θ * M.c (M.qSB θ) :=
  (claim_9_second_best hM).1.2.1 θ hθ θ' hθ'

/-- Between the outputs of two types the average slope of the schedule is the slope at the output of
some type in between. -/
theorem schedule_mean_value (h : M.ConvexCase) {a b : ℝ} (ha : a ∈ Set.Icc M.D.lo M.D.hi)
    (hb : b ∈ Set.Icc M.D.lo M.D.hi) (hab : a < b) : ∃ s, a < s ∧ s < b ∧
      M.tSB a - M.tSB b = M.slope s * (M.qSB a - M.qSB b) := by
  obtain ⟨-, -, hanti, hcont⟩ := schedule_facts h.hazard h.interior
  have hQ := hcont h.dens_cont
  obtain ⟨T, hT⟩ := claim_9_tariff h.hazard h.interior
  have hsub : Set.Icc a b ⊆ Set.Icc M.D.lo M.D.hi := fun x hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hq := hanti ha hb hab
  have himg : ∀ y ∈ Set.Icc (M.qSB b) (M.qSB a), ∃ s ∈ Set.Icc a b, M.qSB s = y := fun y hy =>
    intermediate_value_Icc' hab.le (hQ.mono hsub) hy
  have hsub2 : Set.Icc (M.qSB b) (M.qSB a) ⊆ M.qSB '' Set.Icc M.D.lo M.D.hi := fun y hy => by
    obtain ⟨s, hs, e⟩ := himg y hy
    exact ⟨s, hsub hs, e⟩
  have hc : ContinuousOn T (Set.Icc (M.qSB b) (M.qSB a)) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := himg y hy
    exact ((hT s (hsub hs)).2.2.continuousWithinAt).mono hsub2
  -- the derivative as a function of the output
  classical
  set d : ℝ → ℝ := fun y => if h : ∃ s ∈ Set.Icc a b, M.qSB s = y then M.slope h.choose else 0
    with hd
  have hder : ∀ y ∈ Set.Ioo (M.qSB b) (M.qSB a), HasDerivAt T (d y) y := by
    intro y hy
    have hex := himg y ⟨hy.1.le, hy.2.le⟩
    have h1 := hex.choose_spec
    have h2 := (hT _ (hsub h1.1)).2.2
    rw [h1.2] at h2
    have h3 : d y = hex.choose * M.c' y := by
      simp only [hd]
      split_ifs
      rw [slope, h1.2]
    rw [h3]
    exact h2.hasDerivAt (Filter.mem_of_superset (Icc_mem_nhds hy.1 hy.2) hsub2)
  obtain ⟨y, hy, hyd⟩ := exists_hasDerivAt_eq_slope T d hq hc hder
  have hex := himg y ⟨hy.1.le, hy.2.le⟩
  have h1 := hex.choose_spec
  have h3 : d y = M.slope hex.choose := by
    simp only [hd]
    split_ifs
    rfl
  refine ⟨hex.choose, lt_of_le_of_ne h1.1.1 fun e => ?_, lt_of_le_of_ne h1.1.2 fun e => ?_, ?_⟩
  · rw [← e] at h1; linarith [h1.2, hy.2]
  · rw [e] at h1; linarith [h1.2, hy.1]
  · rw [h3, (hT b hb).1, (hT a ha).1, eq_div_iff (by linarith)] at hyd
    exact hyd.symm

/-- **The schedule lies above its tangents** at the outputs of all types. -/
theorem tangent_below (h : M.ConvexCase) {θ θ0 : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi)
    (hθ0 : θ0 ∈ Set.Icc M.D.lo M.D.hi) : M.tangent θ0 (M.qSB θ) ≤ M.tSB θ := by
  obtain ⟨-, -, hanti, -⟩ := schedule_facts h.hazard h.interior
  unfold tangent
  rcases lt_trichotomy θ θ0 with hlt | rfl | hlt
  · obtain ⟨s, h1, h2, h3⟩ := schedule_mean_value h hθ hθ0 hlt
    have h4 := h.slope_anti ⟨hθ.1.trans h1.le, h2.le.trans hθ0.2⟩ hθ0 h2.le
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.2 (hanti hθ hθ0 hlt)).le
    linarith
  · simp
  · obtain ⟨s, h1, h2, h3⟩ := schedule_mean_value h hθ0 hθ hlt
    have h4 := h.slope_anti hθ0 ⟨hθ0.1.trans h1.le, h2.le.trans hθ.2⟩ h1.le
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.2 (hanti hθ0 hθ hlt)).le
    linarith

/-- **The schedule is convex** (Laffont-Martimort, Proposition 9.6 and Figure 9.5, pp. 348-349): any
function that pays `t^SB(θ)` for the output `q^SB(θ)` of every type is convex on the interval of the
second-best outputs. -/
theorem claim_9_schedule_convex (h : M.ConvexCase) {T : ℝ → ℝ}
    (hT : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, T (M.qSB θ) = M.tSB θ) :
    M.qSB '' Set.Icc M.D.lo M.D.hi = Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo) ∧
      ConvexOn ℝ (Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo)) T := by
  obtain ⟨-, -, hanti, hcont⟩ := schedule_facts h.hazard h.interior
  have hle := M.D.lo_lt_hi.le
  have himg : M.qSB '' Set.Icc M.D.lo M.D.hi = Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo) := by
    refine Set.Subset.antisymm ?_ (intermediate_value_Icc' hle (hcont h.dens_cont))
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hanti.antitoneOn hθ (Set.right_mem_Icc.2 hle) hθ.2,
      hanti.antitoneOn (Set.left_mem_Icc.2 hle) hθ hθ.1⟩
  refine ⟨himg, convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := convex_Icc (M.qSB M.D.hi) (M.qSB M.D.lo) hx hy ha hb hab
  rw [← himg] at hx hy hz
  obtain ⟨θx, hθx, rfl⟩ := hx
  obtain ⟨θy, hθy, rfl⟩ := hy
  obtain ⟨θz, hθz, hzq⟩ := hz
  rw [← hzq, hT _ hθz, hT _ hθx, hT _ hθy]
  have h1 := mul_le_mul_of_nonneg_left (tangent_below h hθx hθz) ha
  have h2 := mul_le_mul_of_nonneg_left (tangent_below h hθy hθz) hb
  simp only [smul_eq_mul] at hzq ⊢
  unfold tangent at h1 h2
  rw [hzq] at h1 h2
  have e : a * (M.tSB θz + M.slope θz * (M.qSB θx - (a * M.qSB θx + b * M.qSB θy))) +
      b * (M.tSB θz + M.slope θz * (M.qSB θy - (a * M.qSB θx + b * M.qSB θy))) = M.tSB θz := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  linarith

/-- **The menu of tangents implements the second best** (Laffont-Martimort, pp. 347-349), global
statement. Facing all tangents `T(·, q₀)` and choosing any output `q ≥ 0`, the type `θ` gets at most
his second-best rent; he gets it with his own tangent and the output `q^SB(θ)`; and whenever he gets
it, his output is `q^SB(θ)` and the slope of the chosen tangent is `θ c'(q^SB(θ))`. -/
theorem claim_9_tangent_menu (h : M.ConvexCase) {θ θ0 q : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi)
    (hθ0 : θ0 ∈ Set.Icc M.D.lo M.D.hi) (hq : 0 ≤ q) :
    M.tangent θ0 q - θ * M.c q ≤ M.tSB θ - θ * M.c (M.qSB θ) ∧
      M.tangent θ (M.qSB θ) - θ * M.c (M.qSB θ) = M.tSB θ - θ * M.c (M.qSB θ) ∧
      (M.tangent θ0 q - θ * M.c q = M.tSB θ - θ * M.c (M.qSB θ) →
        q = M.qSB θ ∧ M.slope θ0 = M.slope θ) := by
  obtain ⟨hpos, -, hanti, hcont⟩ := schedule_facts h.hazard h.interior
  have hQ := hcont h.dens_cont
  have hθpos : 0 < θ := M.lo_pos.trans_le hθ.1
  have hθ0pos : 0 < θ0 := M.lo_pos.trans_le hθ0.1
  have hC := M.linear_sub_cost (M.slope θ0) hθpos
  have hq1 := (hpos θ hθ).2
  have hq2 := (hpos θ0 hθ0).2
  -- the agent's best output on the tangent lies between the two second-best outputs
  obtain ⟨a, b, hab, haI, hbI, hθa, h0b, e1, e2⟩ : ∃ a b, a ≤ b ∧ a ∈ Set.Icc M.D.lo M.D.hi ∧
      b ∈ Set.Icc M.D.lo M.D.hi ∧ (θ = a ∨ θ = b) ∧ (θ0 = a ∨ θ0 = b) ∧
      0 ≤ M.slope θ0 - θ * M.c' (M.qSB b) ∧ M.slope θ0 - θ * M.c' (M.qSB a) ≤ 0 := by
    rcases le_total θ θ0 with hle | hle
    · refine ⟨θ, θ0, hle, hθ, hθ0, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hle (M.c_pos _ hq2).le
        unfold slope
        linarith
      · have := h.slope_anti hθ hθ0 hle
        change M.slope θ0 - M.slope θ ≤ 0
        linarith
    · refine ⟨θ0, θ, hle, hθ0, hθ, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
      · have := h.slope_anti hθ0 hθ hle
        change 0 ≤ M.slope θ0 - M.slope θ
        linarith
      · have := mul_le_mul_of_nonneg_right hle (M.c_pos _ hq2).le
        unfold slope
        linarith
  have hsub : Set.Icc a b ⊆ Set.Icc M.D.lo M.D.hi := fun x hx =>
    ⟨haI.1.trans hx.1, hx.2.trans hbI.2⟩
  have hqab : M.qSB b ≤ M.qSB a := hanti.antitoneOn haI hbI hab
  have hqb := (hpos b hbI).2
  have hqa := (hpos a haI).2
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hqab)
    (hC.cont.mono fun x hx => Set.mem_Ici.2 (hqb.le.trans hx.1))
  have hyM : OutputMax (fun q => M.slope θ0 * q - θ * M.c q) y := by
    refine ⟨hqb.le.trans hy.1, fun x hx => ?_⟩
    rcases le_total x (M.qSB b) with h1 | h1
    · have h2 := hC.le_tangent hqb hx
      have h3 := mul_nonneg e1 (sub_nonneg.2 h1)
      have h4 := hymax (Set.left_mem_Icc.2 hqab)
      simp only [Set.mem_ofPred_eq] at h2 h4 ⊢
      linarith
    · rcases le_total x (M.qSB a) with h5 | h5
      · exact hymax ⟨h1, h5⟩
      · have h2 := hC.le_tangent hqa hx
        have h3 := mul_nonneg (neg_nonneg.2 e2) (sub_nonneg.2 h5)
        have h4 := hymax (Set.right_mem_Icc.2 hqab)
        simp only [Set.mem_ofPred_eq] at h2 h4 ⊢
        linarith
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc' hab (hQ.mono hsub) hy
  have hsI := hsub hs
  have k1 := tangent_below h hsI hθ0
  have k2 := sb_incentive h.hazard hθ hsI
  have k3 := hyM.2 q hq
  rw [← hsy] at k3 hyM
  simp only at k3
  have hself : M.tangent θ (M.qSB θ) = M.tSB θ := by simp [tangent]
  unfold tangent at k1 ⊢
  refine ⟨by linarith, by simp, fun heq => ?_⟩
  -- equality forces the second-best output
  have hsθ : s = θ := by
    by_contra hne
    obtain ⟨T, hT⟩ := claim_9_tariff h.hazard h.interior
    have h1 := (hT θ hθ).2.1 s hsI hne
    rw [(hT s hsI).1, (hT θ hθ).1] at h1
    linarith
  rw [hsθ] at hyM k3 k1
  have h2 : q = M.qSB θ := by
    by_contra hne
    have := hC.max_strict hyM hq hne
    linarith
  have h3 := hC.foc_of_max hq1 hyM
  refine ⟨h2, ?_⟩
  change M.slope θ0 = θ * M.c' (M.qSB θ)
  linarith

/-- **Proposition 9.6** (Laffont-Martimort, p. 349). Let the surplus be linear, `S'' = 0`, let
`F(θ)/(θ f(θ))` be nondecreasing and the density continuous, and let all types produce. Then the
hypotheses `ConvexCase` hold: the monotone hazard rate property follows, the schedule is convex, and
the menu of its tangents implements the second-best allocation as the best choice of each type among
all tangents and all outputs. -/
theorem proposition_9_6 {k : ℝ} (hS : ∀ q, 0 < q → M.S' q = k)
    (hF : MonotoneOn (fun θ => M.D.cdf θ / (θ * M.D.dens θ)) (Set.Icc M.D.lo M.D.hi))
    (hc : ContinuousOn M.D.dens (Set.Icc M.D.lo M.D.hi)) (hI : M.Interior) :
    M.ConvexCase ∧
      (∀ T : ℝ → ℝ, (∀ θ ∈ Set.Icc M.D.lo M.D.hi, T (M.qSB θ) = M.tSB θ) →
        ConvexOn ℝ (Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo)) T) ∧
      ∀ θ ∈ Set.Icc M.D.lo M.D.hi, ∀ θ0 ∈ Set.Icc M.D.lo M.D.hi, ∀ q, 0 ≤ q →
        M.tangent θ0 q - θ * M.c q ≤ M.tangent θ (M.qSB θ) - θ * M.c (M.qSB θ) ∧
          (M.tangent θ0 q - θ * M.c q = M.tangent θ (M.qSB θ) - θ * M.c (M.qSB θ) →
            q = M.qSB θ) := by
  have hk : 0 < k := by
    have := M.S_pos 1 one_pos
    rwa [hS 1 one_pos] at this
  have hpos : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 < θ := fun θ hθ => M.lo_pos.trans_le hθ.1
  have hnn : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ M.D.cdf θ / (θ * M.D.dens θ) := by
    intro θ hθ
    have h1 := hF (Set.left_mem_Icc.2 M.D.lo_lt_hi.le) hθ hθ.1
    simp only at h1
    rwa [(cdf_ends M.D).1, zero_div] at h1
  have e : ∀ θ ∈ Set.Icc M.D.lo M.D.hi,
      M.D.cdf θ / M.D.dens θ = θ * (M.D.cdf θ / (θ * M.D.dens θ)) := by
    intro θ hθ
    have := (hpos θ hθ).ne'
    rw [mul_div_assoc', mul_div_mul_left _ _ this]
  have hM : MonotoneHazard M.D := by
    intro x hx y hy hxy
    simp only
    rw [e x hx, e y hy]
    exact mul_le_mul hxy (hF hx hy hxy) (hnn x hx) (hpos y hy).le
  obtain ⟨hq, -, -, -⟩ := schedule_facts hM hI
  have hslope : ∀ θ ∈ Set.Icc M.D.lo M.D.hi,
      M.slope θ = k / (1 + M.D.cdf θ / (θ * M.D.dens θ)) := by
    intro θ hθ
    have h1 := equation_9_43 hθ (hq θ hθ).2
    rw [hS _ (hq θ hθ).2, e θ hθ] at h1
    have h2 : 0 < 1 + M.D.cdf θ / (θ * M.D.dens θ) := by linarith [hnn θ hθ]
    rw [slope, eq_div_iff h2.ne', h1]
    ring
  have hcase : M.ConvexCase := by
    refine ⟨hM, hc, hI, fun x hx y hy hxy => ?_⟩
    rw [hslope x hx, hslope y hy]
    exact div_le_div_of_nonneg_left hk.le (by linarith [hnn x hx])
      (by linarith [hF hx hy hxy])
  refine ⟨hcase, fun T hT => (claim_9_schedule_convex hcase hT).2, fun θ hθ θ0 hθ0 q hq0 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := claim_9_tangent_menu hcase hθ hθ0 hq0
  rw [h2]
  exact ⟨h1, fun h4 => (h3 h4).1⟩

end LinearMenuModel

/-! ### Second derivatives of the schedule -/

/-- **(9.47)** (Laffont-Martimort, p. 348). Let the output schedule `Q` have the derivative `dq ≠ 0`
at `θ`, with a local inverse `ψ` that is continuous at `Q(θ)`, let `c'` have the derivative `c2`
there, and let `T'` satisfy (9.46), `T'(q) = ψ(q) c'(q)`, near `Q(θ)`. Then `T''(Q(θ)) = c'/q̇ + θ
c''`. -/
theorem equation_9_47 {Q ψ c' T' : ℝ → ℝ} {θ dq c2 : ℝ} (hQ : HasDerivAt Q dq θ) (hdq : dq ≠ 0)
    (hψ : ContinuousAt ψ (Q θ)) (hψθ : ψ (Q θ) = θ) (hinv : ∀ᶠ q in nhds (Q θ), Q (ψ q) = q)
    (hc : HasDerivAt c' c2 (Q θ)) (hT : ∀ᶠ q in nhds (Q θ), T' q = ψ q * c' q) :
    HasDerivAt T' (c' (Q θ) / dq + θ * c2) (Q θ) := by
  have h1 : HasDerivAt ψ dq⁻¹ (Q θ) :=
    HasDerivAt.of_local_left_inverse hψ (by rwa [hψθ]) hdq hinv
  refine ((h1.mul hc).congr_of_eventuallyEq hT).congr_deriv ?_
  rw [hψθ, div_eq_mul_inv]
  ring

/-- **(9.48)** (Laffont-Martimort, p. 348), from (9.43): if `S'(Q(x)) = (x + H(x)) c'(Q(x))` near
`θ`, where `H = F/f`, then `q̇/c' = (1 + H') / (S'' - c'' S'/c')`. -/
theorem equation_9_48 {Q S' c' H : ℝ → ℝ} {θ dq s2 c2 h1 : ℝ} (hQ : HasDerivAt Q dq θ)
    (hS : HasDerivAt S' s2 (Q θ)) (hc : HasDerivAt c' c2 (Q θ)) (hH : HasDerivAt H h1 θ)
    (hfoc : ∀ᶠ x in nhds θ, S' (Q x) = (x + H x) * c' (Q x)) (hc0 : c' (Q θ) ≠ 0)
    (hne : s2 - c2 * S' (Q θ) / c' (Q θ) ≠ 0) :
    dq / c' (Q θ) = (1 + h1) / (s2 - c2 * S' (Q θ) / c' (Q θ)) := by
  have d1 := hS.comp θ hQ
  have d2 := ((hasDerivAt_id' θ).add hH).mul (hc.comp θ hQ)
  have d3 := (d1.congr_of_eventuallyEq (hfoc.mono fun x hx => hx.symm)).unique d2
  have hfoc0 := hfoc.self_of_nhds
  rw [div_eq_div_iff hc0 hne]
  have e : c2 * S' (Q θ) / c' (Q θ) = (θ + H θ) * c2 := by
    rw [hfoc0]; field_simp
  simp only [Function.comp_apply, Pi.add_apply] at d3
  rw [e]
  linarith

/-- **(9.49)** (Laffont-Martimort, p. 349), from (9.47) and (9.48): with `H = F/f`,
`T'' = c''/(1 + H') (θ H' - H + S''/c'')`. In particular, when `S'' = 0` and `c'' > 0`, `T'' > 0`
iff `θ H' > H`, the condition that `F/(θ f)` has a positive derivative. -/
theorem equation_9_49 {θ dq s1 s2 c1 c2 H h1 : ℝ} (hc1 : c1 ≠ 0) (hc2 : 0 < c2)
    (hh : 0 < 1 + h1) (hfoc : s1 = (θ + H) * c1)
    (h48 : dq / c1 = (1 + h1) / (s2 - c2 * s1 / c1)) :
    c1 / dq + θ * c2 = c2 / (1 + h1) * (θ * h1 - H + s2 / c2) ∧
      (s2 = 0 → (0 < c1 / dq + θ * c2 ↔ H < θ * h1)) := by
  have e : c2 * s1 / c1 = (θ + H) * c2 := by rw [hfoc]; field_simp
  rw [e] at h48
  have h2 : c1 / dq = (s2 - (θ + H) * c2) / (1 + h1) := by
    have := congrArg Inv.inv h48
    rwa [inv_div, inv_div] at this
  have h3 : c1 / dq + θ * c2 = c2 / (1 + h1) * (θ * h1 - H + s2 / c2) := by
    rw [h2]; field_simp; ring
  refine ⟨h3, fun hs => ?_⟩
  rw [h3, hs, zero_div, add_zero, mul_pos_iff_of_pos_left (div_pos hc2 hh)]
  constructor <;> intro h <;> linarith

/-- **(9.51)-(9.52)** (Laffont-Martimort, p. 349). The derivatives of the agent's objective
`T(q₀) + T'(q₀)(q - q₀) - θ c(q)` with respect to `q` and to `q₀`. -/
theorem equation_9_51_52 {T T' c : ℝ → ℝ} {θ q q0 T2 c1 : ℝ} (hT : HasDerivAt T (T' q0) q0)
    (hT' : HasDerivAt T' T2 q0) (hc : HasDerivAt c c1 q) :
    HasDerivAt (fun q => T q0 + T' q0 * (q - q0) - θ * c q) (T' q0 - θ * c1) q ∧
      HasDerivAt (fun q0 => T q0 + T' q0 * (q - q0) - θ * c q) (T2 * (q - q0)) q0 := by
  constructor
  · have h := (((hasDerivAt_id' q).sub_const q0).const_mul (T' q0)).const_add (T q0)
    exact (h.sub (hc.const_mul θ)).congr_deriv (by ring)
  · have h := hT.add (hT'.mul ((hasDerivAt_id' q0).const_sub q))
    exact (h.sub_const (θ * c q)).congr_deriv (by ring)

/-- **(9.53), corrected** (Laffont-Martimort, p. 349). At `q = q₀` the second derivatives of the
agent's objective are `-θ c''`, `T''` and `-T''`: the lower right entry of the Hessian is `-T''`,
not `T''`. The corrected matrix is negative definite iff `T'' > 0` and `θ c'' > T''`. -/
theorem equation_9_53 {T' T2 c' : ℝ → ℝ} {θ q c2 : ℝ} (hT' : HasDerivAt T' (T2 q) q)
    (hT2 : ContinuousAt T2 q) (hc : HasDerivAt c' c2 q) :
    HasDerivAt (fun x => T' q - θ * c' x) (-(θ * c2)) q ∧
      HasDerivAt (fun q0 => T' q0 - θ * c' q) (T2 q) q ∧
      HasDerivAt (fun x => T2 q * (x - q)) (T2 q) q ∧
      HasDerivAt (fun q0 => T2 q0 * (q - q0)) (-T2 q) q ∧
      ((∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
        -(θ * c2) * u ^ 2 + 2 * T2 q * (u * v) + -T2 q * v ^ 2 < 0) ↔
          0 < T2 q ∧ T2 q < θ * c2) := by
  refine ⟨?_, hT'.sub_const _, ?_, ?_, ?_⟩
  · simpa using (hc.const_mul θ).const_sub (T' q)
  · simpa using ((hasDerivAt_id' q).sub_const q).const_mul (T2 q)
  · rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Filter.Tendsto (fun x => -T2 x) (nhdsWithin q {q}ᶜ) (nhds (-T2 q)) :=
      hT2.neg.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x - q ≠ 0 := sub_ne_zero.2 hx
    rw [slope_def_field]
    field_simp
    ring
  · constructor
    · intro h
      have h1 := h 0 1 (Or.inr one_ne_zero)
      have h2 := h 1 1 (Or.inl one_ne_zero)
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ u v huv
      have e : -(θ * c2) * u ^ 2 + 2 * T2 q * (u * v) + -T2 q * v ^ 2 =
          -((θ * c2 - T2 q) * u ^ 2 + T2 q * (u - v) ^ 2) := by ring
      rw [e, neg_lt_zero]
      by_cases hu : u = 0
      · have hv : v ≠ 0 := huv.resolve_left fun h => h hu
        rw [hu]
        have := mul_pos h1 (sq_pos_of_ne_zero hv)
        nlinarith
      · have := mul_pos (sub_pos.2 h2) (sq_pos_of_ne_zero hu)
        have := mul_nonneg h1.le (sq_nonneg (u - v))
        linarith

/-- **The Hessian as printed in (9.53) is never negative definite** when `T'' > 0`
(Laffont-Martimort, p. 349), whatever `θ c''`. -/
theorem equation_9_53_printed_false {A B : ℝ} (hB : 0 < B) :
    ¬ ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → -A * u ^ 2 + 2 * B * (u * v) + B * v ^ 2 < 0 := by
  intro h
  have := h 0 1 (Or.inr one_ne_zero)
  linarith

/-- The remaining condition `θ c'' > T''` for (9.53) follows from (9.47), since `q̇ < 0`
(Laffont-Martimort, p. 349). -/
theorem claim_9_hessian_condition {θ dq c1 c2 : ℝ} (hc1 : 0 < c1) (hdq : dq < 0) :
    c1 / dq + θ * c2 < θ * c2 := by
  linarith [div_neg_of_pos_of_neg hc1 hdq]

/-- **Remark, noise** (Laffont-Martimort, p. 350): if payments depend on `q + ε`, where `ε` has mean
zero, the expected payment from a linear contract is the payment without noise. So the agent's
choice problem, and hence the implemented allocation, does not change. -/
theorem claim_9_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε : Ω → ℝ} (hε : Integrable ε μ) (h0 : ∫ ω, ε ω ∂μ = 0) (M : LinearMenuModel) (θ0 q : ℝ) :
    ∫ ω, M.tangent θ0 (q + ε ω) ∂μ = M.tangent θ0 q := by
  have e : ∀ ω, M.tangent θ0 (q + ε ω) = M.tangent θ0 q + M.slope θ0 * ε ω := by
    intro ω
    simp only [LinearMenuModel.tangent]
    ring
  simp only [e]
  rw [integral_add (integrable_const _) (hε.const_mul _), integral_const_mul, h0]
  simp

/-- An instance of the model: `S(q) = q`, `c(q) = q²/2`, types uniform on `[1, 2]`. -/
noncomputable def linearMenuExample : LinearMenuModel where
  S := fun q => q
  S' := fun _ => 1
  c := fun q => q ^ 2 / 2
  c' := fun q => q
  D := MWG.MechanismDesign.uniformDensity 1 2 one_lt_two
  S_zero := rfl
  S_cont := continuousOn_id
  S_deriv := fun q _ => hasDerivAt_id' q
  S_pos := fun _ _ => one_pos
  S_anti := fun _ _ _ _ _ => le_rfl
  c_zero := by norm_num
  c_cont := by fun_prop
  c_deriv := fun q _ => ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by norm_num)
  c_pos := fun _ h => h
  c_mono := fun _ _ _ _ h => h
  lo_pos := one_pos
  attain := ⟨2, two_pos, by change (1 : ℝ) < 1 * 2; norm_num⟩

/-- The example satisfies all hypotheses of Proposition 9.6; its second-best output is
`q^SB(θ) = 1/(2θ - 1)`. -/
theorem linearMenuExample_facts : (∀ q, 0 < q → linearMenuExample.S' q = 1) ∧
    MonotoneOn (fun θ => linearMenuExample.D.cdf θ / (θ * linearMenuExample.D.dens θ))
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) ∧
    ContinuousOn linearMenuExample.D.dens
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) ∧
    linearMenuExample.Interior ∧ linearMenuExample.ConvexCase ∧
    ∀ θ ∈ Set.Icc (1 : ℝ) 2, linearMenuExample.qSB θ = 1 / (2 * θ - 1) := by
  have hdens : ∀ θ ∈ Set.Icc (1 : ℝ) 2, linearMenuExample.D.dens θ = 1 := fun θ hθ => by
    change (Set.Icc (1 : ℝ) 2).indicator (fun _ => ((2 : ℝ) - 1)⁻¹) θ = 1
    rw [Set.indicator_of_mem hθ]; norm_num
  have hv : ∀ θ ∈ Set.Icc (1 : ℝ) 2, virtualCost linearMenuExample.D θ = 2 * θ - 1 :=
    fun θ hθ => (uniform_continuum.2.2 θ hθ).1
  have hcdf : ∀ θ ∈ Set.Icc (1 : ℝ) 2, linearMenuExample.D.cdf θ = θ - 1 := fun θ hθ => by
    have := hv θ hθ
    rw [virtualCost, hdens θ hθ, div_one] at this
    linarith
  have h1 : ∀ q, 0 < q → linearMenuExample.S' q = 1 := fun _ _ => rfl
  have h2 : MonotoneOn (fun θ => linearMenuExample.D.cdf θ / (θ * linearMenuExample.D.dens θ))
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Icc (1 : ℝ) 2 := hx
    have hy' : y ∈ Set.Icc (1 : ℝ) 2 := hy
    have hx0 : 0 < x := one_pos.trans_le hx'.1
    have hy0 : 0 < y := one_pos.trans_le hy'.1
    simp only
    rw [hcdf x hx', hcdf y hy', hdens x hx', hdens y hy', mul_one, mul_one,
      div_le_div_iff₀ hx0 hy0]
    linarith
  have h3 : ContinuousOn linearMenuExample.D.dens
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) :=
    continuousOn_const.congr (f := fun _ => (1 : ℝ)) fun θ hθ => hdens θ hθ
  have h4 : linearMenuExample.Interior := by
    refine ⟨1 / 4, by norm_num, ?_⟩
    have : virtualCost linearMenuExample.D linearMenuExample.D.hi = 2 * 2 - 1 :=
      hv 2 ⟨by norm_num, le_rfl⟩
    rw [this]
    change (2 * 2 - 1 : ℝ) * (1 / 4) < 1
    norm_num
  have h5 := (LinearMenuModel.proposition_9_6 h1 h2 h3 h4).1
  refine ⟨h1, h2, h3, h4, h5, fun θ hθ => ?_⟩
  have h6 := ((LinearMenuModel.schedule_facts h5.hazard h4).1 θ hθ).2
  have h7 := LinearMenuModel.equation_9_43 (M := linearMenuExample) hθ h6
  rw [hcdf θ hθ, hdens θ hθ, div_one] at h7
  have h8 : (1 : ℝ) = (θ + (θ - 1)) * linearMenuExample.qSB θ := h7
  rw [eq_div_iff (by linarith [hθ.1])]
  linarith

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Repeated effort with constant absolute risk aversion (Section 9.6.2)

Laffont and Martimort, pp. 350-353. The agent chooses an effort in each of `T` periods and is paid
once, at the end, as a function of the whole history of outputs. The model below has any finite
number of outcomes and any set of efforts, as announced on p. 352; `RepeatedLinearity` specialises
it.

* `StaticEffort`: the one-period model with `u(x) = -exp(-r x)`.
* `StaticEffort.value`: the agent's expected utility from a strategy, which may depend on the
  history; `equation_9_54` and `equation_9_55` relate the recursion to the expectation over
  histories, and `expect_eq_sum` writes this expectation as a sum over all histories.
* `StaticEffort.Feasible`: contracts for which the desired effort in every period is best among all
  strategies, and which the agent accepts.
* `StaticEffort.node`: at every node the certainty equivalents form a static feasible contract.
* `StaticEffort.repeated_optimal`: the only optimal contract pays the sum of static optimal
  transfers.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazardConstraints

/-- **The one-period model**: finitely many outcomes `Ω`, efforts `A` with the monetary cost `ψ`,
the probabilities `p a ω`, constant absolute risk aversion `r > 0`, and the effort `star` that the
principal wants to induce, under which every outcome has positive probability. -/
structure StaticEffort (Ω A : Type*) [Fintype Ω] where
  /-- The coefficient of absolute risk aversion. -/
  r : ℝ
  /-- The probabilities of the outcomes. -/
  p : A → Ω → ℝ
  /-- The cost of effort. -/
  ψ : A → ℝ
  /-- The effort to be induced. -/
  star : A
  r_pos : 0 < r
  p_nonneg : ∀ a ω, 0 ≤ p a ω
  p_sum : ∀ a, ∑ ω, p a ω = 1
  star_pos : ∀ ω, 0 < p star ω

namespace StaticEffort

variable {Ω A : Type*} [Fintype Ω] (M : StaticEffort Ω A)

/-- The agent's expected utility in the one-period model. -/
noncomputable def utility (t : Ω → ℝ) (a : A) : ℝ :=
  ∑ ω, M.p a ω * caraU M.r (t ω - M.ψ a)

/-- Static incentive feasibility with an outside option of certainty equivalent `w`. -/
def StaticFeasible (w : ℝ) (t : Ω → ℝ) : Prop :=
  (∀ a, M.utility t a ≤ M.utility t M.star) ∧ caraU M.r w ≤ M.utility t M.star

/-- The expected transfer of a static contract. -/
def mean (t : Ω → ℝ) : ℝ := ∑ ω, M.p M.star ω * t ω

/-- The expectation of `F` over the histories of length `n` when the strategy `σ` (an effort after
each history) is followed. -/
def expect : ℕ → (List Ω → ℝ) → (List Ω → A) → ℝ
  | 0, F, _ => F []
  | n + 1, F, σ => ∑ ω, M.p (σ []) ω * expect n (fun h => F (ω :: h)) fun h => σ (ω :: h)

/-- The total cost of effort along a history. -/
def pathCost : (List Ω → A) → List Ω → ℝ
  | _, [] => 0
  | σ, ω :: h => M.ψ (σ []) + pathCost (fun h => σ (ω :: h)) h

/-- The probability of a history. -/
def pathProb : (List Ω → A) → List Ω → ℝ
  | _, [] => 1
  | σ, ω :: h => M.p (σ []) ω * pathProb (fun h => σ (ω :: h)) h

/-- The agent's value of the strategy `σ` over `n` periods, defined period by period. -/
noncomputable def value : ℕ → (List Ω → ℝ) → (List Ω → A) → ℝ
  | 0, t, _ => caraU M.r (t [])
  | n + 1, t, σ => Real.exp (M.r * M.ψ (σ [])) *
      ∑ ω, M.p (σ []) ω * value n (fun h => t (ω :: h)) fun h => σ (ω :: h)

/-- The strategy that exerts the desired effort after every history. -/
def always : List Ω → A := fun _ => M.star

/-- **Feasible contracts of the repeated model** (Laffont-Martimort, pp. 351-352): the desired
effort in every period is best among all strategies, which may condition the effort on past outputs,
and the agent gets at least the utility of the certain wealth `w`. -/
def Feasible (n : ℕ) (w : ℝ) (t : List Ω → ℝ) : Prop :=
  (∀ σ, M.value n t σ ≤ M.value n t M.always) ∧ caraU M.r w ≤ M.value n t M.always

/-- The principal's expected payoff over `n` periods, when the outcome `ω` is worth `R ω`. -/
def payoff (R : Ω → ℝ) (n : ℕ) (t : List Ω → ℝ) : ℝ :=
  M.expect n (fun h => (h.map R).sum - t h) M.always

/-- The contract that pays `w` plus the sum of the static transfers `s`. -/
def sumContract (w : ℝ) (s : Ω → ℝ) (h : List Ω) : ℝ := w + (h.map s).sum

theorem caraU_add (r x y : ℝ) : caraU r (x - y) = Real.exp (r * y) * caraU r x := by
  unfold caraU
  rw [mul_neg, ← Real.exp_add]
  congr 2
  ring

theorem utility_eq (t : Ω → ℝ) (a : A) :
    M.utility t a = Real.exp (M.r * M.ψ a) * ∑ ω, M.p a ω * caraU M.r (t ω) := by
  unfold utility
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [caraU_add]; ring

/-- **The histories as a finite sum**: `expect` is the sum of `F(h)` over all histories `h` of
length `n`, weighted by their probabilities. -/
theorem expect_eq_sum (n : ℕ) (F : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n F σ = ∑ h : Fin n → Ω, M.pathProb σ (List.ofFn h) * F (List.ofFn h) := by
  induction n generalizing F σ with
  | zero => simp [expect, pathProb]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e : List.ofFn ((Fin.consEquiv fun _ => Ω) (ω, h)) = ω :: List.ofFn h := by
      rw [List.ofFn_succ]; rfl
    rw [e, pathProb]
    ring

theorem expect_congr (n : ℕ) {F G : List Ω → ℝ} (σ : List Ω → A)
    (h : ∀ x : List Ω, x.length = n → F x = G x) : M.expect n F σ = M.expect n G σ := by
  induction n generalizing F G σ with
  | zero => exact h [] rfl
  | succ n ih =>
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih _ fun x hx => h (ω :: x) (by simp [hx])]

theorem expect_const_mul (n : ℕ) (k : ℝ) (F : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n (fun h => k * F h) σ = k * M.expect n F σ := by
  induction n generalizing F σ with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring

theorem expect_sub (n : ℕ) (F G : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n (fun h => F h - G h) σ = M.expect n F σ - M.expect n G σ := by
  induction n generalizing F G σ with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_add (n : ℕ) (k : ℝ) (F : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n (fun h => k + F h) σ = k + M.expect n F σ := by
  induction n generalizing F σ with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.p_sum, one_mul]

/-- **(9.54) and the law of iterated expectations** (Laffont-Martimort, p. 351): the value of a
strategy is the expected utility of the final transfer minus all effort costs along the history. -/
theorem equation_9_54 (n : ℕ) (t : List Ω → ℝ) (σ : List Ω → A) :
    M.value n t σ = M.expect n (fun h => caraU M.r (t h - M.pathCost σ h)) σ := by
  induction n generalizing t σ with
  | zero => simp [value, expect, pathCost]
  | succ n ih =>
    simp only [value, expect, pathCost]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← expect_const_mul]
    congr 2
    funext h
    rw [← caraU_add]
    congr 1
    ring

/-- **(9.55), corrected** (Laffont-Martimort, p. 351): `U₁ = exp(r ψ) E(U₂(q₁))`. The draft prints
`exp(-r ψ)`. -/
theorem equation_9_55 (n : ℕ) (t : List Ω → ℝ) :
    M.value (n + 1) t M.always = Real.exp (M.r * M.ψ M.star) *
      ∑ ω, M.p M.star ω * M.value n (fun h => t (ω :: h)) M.always := rfl

theorem value_neg (n : ℕ) (t : List Ω → ℝ) : M.value n t M.always < 0 := by
  induction n generalizing t with
  | zero => exact neg_neg_of_pos (Real.exp_pos _)
  | succ n ih =>
    rw [equation_9_55]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    have hne : (Finset.univ : Finset Ω).Nonempty := by
      by_contra h
      have := M.p_sum M.star
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact Finset.sum_neg (fun ω _ => mul_neg_of_pos_of_neg (M.star_pos ω) (ih _)) hne

/-- **(9.55) as printed is false** (Laffont-Martimort, p. 351) whenever effort is costly: the value
function is not `exp(-r ψ) E(U₂)`, for any contract. -/
theorem equation_9_55_printed_false (hψ : 0 < M.ψ M.star) (n : ℕ) (t : List Ω → ℝ) :
    M.value (n + 1) t M.always ≠ Real.exp (-(M.r * M.ψ M.star)) *
      ∑ ω, M.p M.star ω * M.value n (fun h => t (ω :: h)) M.always := by
  have h1 := M.value_neg (n + 1) t
  rw [equation_9_55] at h1 ⊢
  have h2 := (pos_iff_neg_of_mul_neg h1).1 (Real.exp_pos _)
  intro h3
  have h4 := mul_right_cancel₀ h2.ne h3
  have h5 := Real.exp_injective h4
  linarith [mul_pos M.r_pos hψ]

/-- The certainty equivalent of a negative utility level. -/
noncomputable def certain (v : ℝ) : ℝ := -(1 / M.r * Real.log (-v))

theorem caraU_certain {v : ℝ} (hv : v < 0) : caraU M.r (M.certain v) = v := by
  have hr := M.r_pos.ne'
  have e : -(M.r * M.certain v) = Real.log (-v) := by unfold certain; field_simp
  rw [caraU, e, Real.exp_log (by linarith), neg_neg]

/-- **Every node is a static problem** (Laffont-Martimort, pp. 351-352). Let `t` be feasible over `n
+ 1` periods with the outside option `w`, and let `w₂(ω)` be the certainty equivalent of the
continuation after the first outcome `ω`. Then the pair of these numbers is a feasible static
contract with the outside option `w`, (9.56) and (9.57), and after each `ω` the continuation
contract is feasible over `n` periods with the outside option `w₂(ω)`, (9.58). -/
theorem node {n : ℕ} {w : ℝ} {t : List Ω → ℝ} (h : M.Feasible (n + 1) w t) :
    let w2 : Ω → ℝ := fun ω => M.certain (M.value n (fun h => t (ω :: h)) M.always)
    M.StaticFeasible w w2 ∧ ∀ ω, M.Feasible n (w2 ω) fun h => t (ω :: h) := by
  classical
  intro w2
  have hw2 : ∀ ω, caraU M.r (w2 ω) = M.value n (fun h => t (ω :: h)) M.always := fun ω =>
    M.caraU_certain (M.value_neg n _)
  have hU : ∀ a, M.utility w2 a = Real.exp (M.r * M.ψ a) *
      ∑ ω, M.p a ω * M.value n (fun h => t (ω :: h)) M.always := by
    intro a
    rw [utility_eq]
    simp only [hw2]
  have hstar : M.utility w2 M.star = M.value (n + 1) t M.always := by
    rw [hU, equation_9_55]
  refine ⟨⟨fun a => ?_, by rw [hstar]; exact h.2⟩, fun ω => ⟨fun σ => ?_, (hw2 ω).le⟩⟩
  · -- deviate in the first period only
    have h1 := h.1 fun x => if x = [] then a else M.star
    rw [hstar, hU]
    exact h1
  · -- deviate after the first outcome `ω` only
    have h1 := h.1 fun x => match x with
      | [] => M.star
      | ω' :: y => if ω' = ω then σ y else M.star
    rw [equation_9_55] at h1
    simp only [value] at h1
    have h2 := le_of_mul_le_mul_left h1 (Real.exp_pos _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω),
      ← Finset.add_sum_erase (Finset.univ) (fun ω => M.p M.star ω *
        M.value n (fun h => t (ω :: h)) M.always) (Finset.mem_univ ω)] at h2
    have h3 : ∀ ω' ∈ Finset.univ.erase ω, M.p M.star ω' * M.value n (fun h => t (ω' :: h))
        (fun y => if ω' = ω then σ y else M.star) =
          M.p M.star ω' * M.value n (fun h => t (ω' :: h)) M.always := by
      intro ω' hω'
      simp only [Finset.ne_of_mem_erase hω', ↓reduceIte]
      rfl
    rw [Finset.sum_congr rfl h3] at h2
    simp only [↓reduceIte] at h2
    exact le_of_mul_le_mul_left (by linarith) (M.star_pos ω)

/-- **Remark 2 of Section 5.4.2 at each node** (Laffont-Martimort, p. 352): the static feasible set
for the outside option `w` is the one for `0`, translated by `w`. -/
theorem static_translation (w : ℝ) (t : Ω → ℝ) :
    M.StaticFeasible w t ↔ M.StaticFeasible 0 fun ω => t ω - w := by
  have e : ∀ a, M.utility (fun ω => t ω - w) a = Real.exp (M.r * w) * M.utility t a := by
    intro a
    unfold utility
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [show t ω - w - M.ψ a = (t ω - M.ψ a) - w by ring, caraU_add]
    ring
  have h0 : caraU M.r 0 = Real.exp (M.r * w) * caraU M.r w := by
    rw [← caraU_add, sub_self]
  unfold StaticFeasible
  simp only [e]
  rw [h0]
  simp only [mul_le_mul_iff_of_pos_left (Real.exp_pos (M.r * w))]

theorem mean_sub (w : ℝ) (t : Ω → ℝ) : M.mean (fun ω => t ω - w) = M.mean t - w := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.p_sum, one_mul]

/-- The sum of static feasible transfers is feasible in the repeated model. -/
theorem sumContract_feasible {s : Ω → ℝ} (hs : M.StaticFeasible 0 s) (n : ℕ) (w : ℝ) :
    M.Feasible n w (sumContract w s) := by
  set K := -M.utility s M.star with hK
  have hK1 : K ≤ 1 := by
    have h := hs.2
    simp only [caraU, mul_zero, neg_zero, Real.exp_zero] at h
    linarith
  have key : ∀ (n : ℕ) (w : ℝ), 0 ≤ K ^ n ∧ (∀ σ, M.value n (sumContract w s) σ ≤
      K ^ n * caraU M.r w) ∧ M.value n (sumContract w s) M.always = K ^ n * caraU M.r w := by
    have hK0 : 0 ≤ K := by
      rw [hK, neg_nonneg]
      refine Finset.sum_nonpos fun ω _ => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (M.p_nonneg _ _)
        (neg_nonpos.2 (Real.exp_pos _).le)
    intro n
    induction n with
    | zero =>
      intro w
      refine ⟨by simp, fun σ => ?_, ?_⟩ <;> simp [value, sumContract]
    | succ n ih =>
      intro w
      have e : ∀ ω, (fun h => sumContract w s (ω :: h)) = sumContract (w + s ω) s := by
        intro ω
        funext h
        simp only [sumContract, List.map_cons, List.sum_cons]
        ring
      have e2 : ∀ a, Real.exp (M.r * M.ψ a) * ∑ ω, M.p a ω * (K ^ n * caraU M.r (w + s ω)) =
          K ^ n * Real.exp (-(M.r * w)) * M.utility s a := by
        intro a
        rw [utility_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have : caraU M.r (w + s ω) = Real.exp (-(M.r * w)) * caraU M.r (s ω) := by
          rw [show w + s ω = s ω - -w by ring, caraU_add]
          congr 2
          ring
        rw [this]
        ring
      have e3 : K ^ n * Real.exp (-(M.r * w)) * M.utility s M.star =
          K ^ (n + 1) * caraU M.r w := by
        have : M.utility s M.star = -K := by rw [hK, neg_neg]
        rw [this, caraU, pow_succ]
        ring
      refine ⟨pow_nonneg hK0 _, fun σ => ?_, ?_⟩
      · rw [← e3, value]
        have h1 : ∑ ω, M.p (σ []) ω * M.value n (fun h => sumContract w s (ω :: h))
            (fun h => σ (ω :: h)) ≤ ∑ ω, M.p (σ []) ω * (K ^ n * caraU M.r (w + s ω)) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (M.p_nonneg _ _)
          rw [e]
          exact (ih _).2.1 _
        refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
        rw [e2]
        exact mul_le_mul_of_nonneg_left (hs.1 _) (mul_nonneg (ih 0).1 (Real.exp_pos _).le)
      · rw [← e3, ← e2, equation_9_55]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [e, (ih _).2.2]
  obtain ⟨h0, h1, h2⟩ := key n w
  refine ⟨fun σ => by rw [h2]; exact h1 σ, ?_⟩
  rw [h2]
  have h3 : K ^ n ≤ 1 := pow_le_one₀ (by
    have := (key 1 0).1
    rwa [pow_one] at this) hK1
  have h4 : caraU M.r w < 0 := neg_neg_of_pos (Real.exp_pos _)
  nlinarith

/-- **The least expected transfer over `n` periods.** Let `s` be the only cheapest static contract.
Every feasible contract of the repeated model costs at least `w` plus `n` times the static cost, and
one that costs no more pays `w` plus the sum of the static transfers after every history. -/
theorem repeated_cost {s : Ω → ℝ} (hmin : ∀ t, M.StaticFeasible 0 t →
      M.mean s ≤ M.mean t ∧ (M.mean t ≤ M.mean s → t = s)) (n : ℕ) :
    ∀ (w : ℝ) (t : List Ω → ℝ), M.Feasible n w t →
      w + n * M.mean s ≤ M.expect n t M.always ∧
        (M.expect n t M.always ≤ w + n * M.mean s →
          ∀ h : List Ω, h.length = n → t h = sumContract w s h) := by
  induction n with
  | zero =>
    intro w t h
    have h1 : caraU M.r w ≤ caraU M.r (t []) := h.2
    have h2 := (caraU_strictMono M.r_pos).le_iff_le.1 h1
    refine ⟨by simpa [expect] using h2, fun h3 x hx => ?_⟩
    rw [List.length_eq_zero_iff.1 hx]
    have h4 : t [] ≤ w := by simpa [expect] using h3
    simp only [sumContract, List.map_nil, List.sum_nil, add_zero]
    exact le_antisymm h4 h2
  | succ n ih =>
    intro w t h
    obtain ⟨hs, hc⟩ := M.node h
    set w2 : Ω → ℝ := fun ω => M.certain (M.value n (fun h => t (ω :: h)) M.always) with hw2
    obtain ⟨h1, h2⟩ := hmin _ ((M.static_translation w w2).1 hs)
    rw [mean_sub] at h1 h2
    have h3 : ∀ ω, w2 ω + n * M.mean s ≤ M.expect n (fun h => t (ω :: h)) M.always := fun ω =>
      (ih _ _ (hc ω)).1
    have e1 : M.expect (n + 1) t M.always =
        ∑ ω, M.p M.star ω * M.expect n (fun h => t (ω :: h)) M.always := rfl
    have e2 : ∑ ω, M.p M.star ω * (w2 ω + n * M.mean s) = M.mean w2 + n * M.mean s := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.p_sum, one_mul, mean]
    have h4 : M.mean w2 + n * M.mean s ≤ M.expect (n + 1) t M.always := by
      rw [e1, ← e2]
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (M.p_nonneg _ _)
    push_cast
    refine ⟨by linarith, fun h5 x hx => ?_⟩
    have h6 := h2 (by linarith)
    cases x with
    | nil => simp at hx
    | cons ω y =>
      have h7 : M.expect n (fun h => t (ω :: h)) M.always ≤ w2 ω + n * M.mean s := by
        by_contra hcon
        push Not at hcon
        have : ∑ ω, M.p M.star ω * (w2 ω + n * M.mean s) < M.expect (n + 1) t M.always := by
          rw [e1]
          exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (M.p_nonneg _ _))
            ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left hcon (M.star_pos ω)⟩
        linarith
      have h8 := (ih _ _ (hc ω)).2 h7 y (by simpa using hx)
      have h9 : w2 ω - w = s ω := congrFun h6 ω
      rw [h8]
      simp only [sumContract, List.map_cons, List.sum_cons]
      linarith

theorem expect_sum (R : Ω → ℝ) (n : ℕ) :
    M.expect n (fun h => (h.map R).sum) M.always = n * M.mean R := by
  induction n with
  | zero => simp [expect]
  | succ n ih =>
    have e : M.expect (n + 1) (fun h => (h.map R).sum) M.always =
        ∑ ω, M.p M.star ω * M.expect n (fun h => R ω + (h.map R).sum) M.always := by
      simp only [expect, List.map_cons, List.sum_cons]
      rfl
    rw [e]
    simp only [expect_const_add, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.p_sum,
      one_mul, mean]
    push_cast
    ring

/-- **The optimal contract of the repeated model** (Laffont-Martimort, pp. 352-353), for any number
of periods and any finite number of outcomes. If `s` is feasible and the only cheapest contract of
the static model, a contract is optimal among all feasible contracts of the repeated model, with the
outside option `w`, iff after every history it pays `w` plus the sum of the static transfers. -/
theorem repeated_optimal {s : Ω → ℝ} (hs : M.StaticFeasible 0 s)
    (hmin : ∀ t, M.StaticFeasible 0 t →
      M.mean s ≤ M.mean t ∧ (M.mean t ≤ M.mean s → t = s)) (R : Ω → ℝ) (n : ℕ) (w : ℝ)
    (t : List Ω → ℝ) : IsBest (M.Feasible n w) (M.payoff R n) t ↔
      ∀ h : List Ω, h.length = n → t h = w + (h.map s).sum := by
  have hpay : ∀ t, M.payoff R n t = n * M.mean R - M.expect n t M.always := by
    intro t
    rw [payoff, expect_sub, expect_sum]
  have hsum : M.expect n (sumContract w s) M.always = w + n * M.mean s := by
    have : M.expect n (sumContract w s) M.always =
        M.expect n (fun h => w + (h.map s).sum) M.always := rfl
    rw [this, expect_const_add, expect_sum]
  have hfs := M.sumContract_feasible hs n w
  constructor
  · intro h
    refine (M.repeated_cost hmin n w t h.1).2 ?_
    have := h.2 _ hfs
    rw [hpay, hpay, hsum] at this
    linarith
  · intro h
    have hv : ∀ σ, M.value n t σ = M.value n (sumContract w s) σ := by
      intro σ
      rw [equation_9_54, equation_9_54]
      exact M.expect_congr n σ fun x hx => by rw [h x hx]; rfl
    have he : M.expect n t M.always = w + n * M.mean s := by
      rw [← hsum]
      exact M.expect_congr n _ h
    refine ⟨⟨fun σ => by rw [hv, hv]; exact hfs.1 σ, by rw [hv]; exact hfs.2⟩, fun t' ht' => ?_⟩
    rw [hpay, hpay, he]
    linarith [(M.repeated_cost hmin n w t' ht').1]

end StaticEffort

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Linear sharing rules (Proposition 9.7)

Laffont and Martimort, pp. 350-353: the repeated model with two outcomes and a binary effort, for
which the static problem was solved in Section 5.4.2.

* `binaryEffort`, `binaryEffort_static`: the static model of Section 5.4.2 as a `StaticEffort`.
* `proposition_9_7`: the two-period statement; `proposition_9_7_general`: any number of periods;
  both characterise the optimal contracts among all contracts and all effort strategies.
* `equation_9_59`: the sharing rule as a linear function of aggregate output.
* `claim_9_fixed_fee`: its fixed fee is unbounded in the number of periods unless it is zero.
* `claim_9_program`: the program (P) of p. 352.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- The model of Section 5.4.2: outcome `true` is the high output, effort `true` is high effort,
which the principal wants to induce. -/
noncomputable def binaryEffort (r : ℝ) (hr : 0 < r) (B : Binary) : StaticEffort Bool Bool where
  r := r
  p := fun e ω => if ω then B.prob e else 1 - B.prob e
  ψ := B.disutility
  star := true
  r_pos := hr
  p_nonneg := fun e ω => by
    have := B.prob_mem e
    cases ω
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; exact this.1
  p_sum := fun e => by simp
  star_pos := fun ω => by
    cases ω
    · simp only [Bool.false_eq_true, ↓reduceIte, Binary.prob]; linarith [B.p1_lt_one]
    · simp only [↓reduceIte, Binary.prob]; exact B.p1_pos

variable {r : ℝ} (hr : 0 < r) (B : Binary)

/-- Static feasibility is (5.82)-(5.83). -/
theorem binaryEffort_static (w : ℝ) (t : Bool → ℝ) :
    (binaryEffort r hr B).StaticFeasible w t ↔ CaraFeasible r B w ⟨t true, t false⟩ := by
  have e1 : (binaryEffort r hr B).utility t true =
      B.p1 * caraU r (t true - B.psi) + (1 - B.p1) * caraU r (t false - B.psi) := by
    simp [StaticEffort.utility, binaryEffort, Binary.prob, Binary.disutility]
  have e0 : (binaryEffort r hr B).utility t false =
      B.p0 * caraU r (t true) + (1 - B.p0) * caraU r (t false) := by
    simp [StaticEffort.utility, binaryEffort, Binary.prob, Binary.disutility]
  have es : (binaryEffort r hr B).star = true := rfl
  have er : (binaryEffort r hr B).r = r := rfl
  unfold StaticEffort.StaticFeasible CaraFeasible
  rw [es, er, Bool.forall_bool, e0, e1]
  simp

/-- The static optimal transfers `t̄^SB`, `t̲^SB` of (5.89)-(5.90), as a function of the outcome. -/
noncomputable def staticTransfer (r : ℝ) (B : Binary) (ω : Bool) : ℝ :=
  if ω then (caraContract r B 0).hi else (caraContract r B 0).lo

theorem staticTransfer_optimal (hi : CaraInducible r B) :
    (binaryEffort r hr B).StaticFeasible 0 (staticTransfer r B) ∧
      ∀ t, (binaryEffort r hr B).StaticFeasible 0 t →
        (binaryEffort r hr B).mean (staticTransfer r B) ≤ (binaryEffort r hr B).mean t ∧
          ((binaryEffort r hr B).mean t ≤ (binaryEffort r hr B).mean (staticTransfer r B) →
            t = staticTransfer r B) := by
  obtain ⟨h1, -, h2, -, -⟩ := equation_5_89_5_90 hr hi 0
  have em : ∀ t, (binaryEffort r hr B).mean t = (⟨t true, t false⟩ : Pair).mean B.p1 := by
    intro t
    simp [StaticEffort.mean, binaryEffort, Binary.prob, Pair.mean]
  have es : (⟨staticTransfer r B true, staticTransfer r B false⟩ : Pair) = caraContract r B 0 := by
    simp [staticTransfer]
  refine ⟨(binaryEffort_static hr B 0 _).2 (by rw [es]; exact h1), fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := h2 _ ((binaryEffort_static hr B 0 t).1 ht)
  rw [em, em, es]
  refine ⟨h3, fun h5 => ?_⟩
  have h6 := h4 h5
  funext ω
  cases ω
  · exact congrArg Pair.lo h6
  · exact congrArg Pair.hi h6

theorem sum_staticTransfer (h : List Bool) : (h.map (staticTransfer r B)).sum =
    h.count true * (caraContract r B 0).hi +
      (h.length - h.count true) * (caraContract r B 0).lo := by
  induction h with
  | nil => simp
  | cons ω h ih =>
    cases ω
    · simp only [List.map_cons, List.sum_cons, ih, staticTransfer, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, ne_eq, not_false_eq_true, List.count_cons_of_ne]
      push_cast
      ring
    · simp only [List.map_cons, List.sum_cons, ih, staticTransfer, ↓reduceIte,
        List.length_cons, List.count_cons_self]
      push_cast
      ring

/-- **Proposition 9.7 for `T` periods** (Laffont-Martimort, pp. 352-353). Suppose that effort can be
induced in the static model. Among all contracts that depend on the whole history of outputs, and
for which effort in every period is the agent's best strategy, a contract is optimal iff after
every history with `n` successes it pays `n t̄^SB + (T - n) t̲^SB`. So the dates of the successes do
not matter. -/
theorem proposition_9_7_general (hi : CaraInducible r B) (R : Bool → ℝ) (T : ℕ)
    (t : List Bool → ℝ) :
    IsBest ((binaryEffort r hr B).Feasible T 0) ((binaryEffort r hr B).payoff R T) t ↔
      ∀ h : List Bool, h.length = T → t h = h.count true * (caraContract r B 0).hi +
        (T - h.count true) * (caraContract r B 0).lo := by
  obtain ⟨h1, h2⟩ := staticTransfer_optimal hr B hi
  rw [(binaryEffort r hr B).repeated_optimal h1 h2 R T 0 t]
  refine forall_congr' fun h => imp_congr_right fun hT => ?_
  rw [sum_staticTransfer, zero_add, hT]

/-- **Proposition 9.7** (Laffont-Martimort, p. 352): two periods. The optimal transfers are `2
t̄^SB` after two successes, `t̄^SB + t̲^SB` after one success, whichever period it occurs in, and `2
t̲^SB` after two failures; and an optimal contract exists. -/
theorem proposition_9_7 (hi : CaraInducible r B) (R : Bool → ℝ) :
    (∃ t, IsBest ((binaryEffort r hr B).Feasible 2 0) ((binaryEffort r hr B).payoff R 2) t) ∧
      ∀ t, IsBest ((binaryEffort r hr B).Feasible 2 0) ((binaryEffort r hr B).payoff R 2) t ↔
        t [true, true] = 2 * (caraContract r B 0).hi ∧
        t [true, false] = (caraContract r B 0).hi + (caraContract r B 0).lo ∧
        t [false, true] = (caraContract r B 0).hi + (caraContract r B 0).lo ∧
        t [false, false] = 2 * (caraContract r B 0).lo := by
  refine ⟨⟨_, (proposition_9_7_general hr B hi R 2 _).2 fun h _ => rfl⟩, fun t => ?_⟩
  rw [proposition_9_7_general hr B hi R 2 t]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h _ rfl]; norm_num
    · rw [h _ rfl]; norm_num
    · rw [h _ rfl]; norm_num [List.count_cons]
    · rw [h _ rfl]; norm_num [List.count_cons]
  · rintro ⟨h1, h2, h3, h4⟩ h hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    cases a <;> cases b
    · rw [h4]; norm_num [List.count_cons]
    · rw [h3]; norm_num [List.count_cons]
    · rw [h2]; norm_num
    · rw [h1]; norm_num

/-- **(9.59)** (Laffont-Martimort, p. 353). If the output is `q̄` after a success and `q̲ ≠ q̄`
after a failure, the optimal transfer over `T` periods is a linear function of the aggregate output
`X`, with the slope `(t̄^SB - t̲^SB)/(q̄ - q̲)` and the fixed fee `T (t̲^SB - q̲ (t̄^SB - t̲^SB)/(q̄
- q̲))`. -/
theorem equation_9_59 (hi : CaraInducible r B) (R : Bool → ℝ) (T : ℕ) {qH qL : ℝ} (hq : qH ≠ qL)
    {t : List Bool → ℝ}
    (ht : IsBest ((binaryEffort r hr B).Feasible T 0) ((binaryEffort r hr B).payoff R T) t)
    {h : List Bool} (hT : h.length = T) :
    let slope := ((caraContract r B 0).hi - (caraContract r B 0).lo) / (qH - qL)
    t h = T * ((caraContract r B 0).lo - qL * slope) +
      slope * (h.map fun ω => if ω then qH else qL).sum := by
  intro slope
  have hs : slope * (qH - qL) = (caraContract r B 0).hi - (caraContract r B 0).lo :=
    div_mul_cancel₀ _ (sub_ne_zero.2 hq)
  have hX : (h.map fun ω => if ω then qH else qL).sum =
      h.count true * qH + (h.length - h.count true) * qL := by
    clear ht hT
    induction h with
    | nil => simp
    | cons ω h ih =>
      cases ω
      · simp only [List.map_cons, List.sum_cons, ih, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, ne_eq, not_false_eq_true, List.count_cons_of_ne]
        push_cast
        ring
      · simp only [List.map_cons, List.sum_cons, ih, ↓reduceIte, List.length_cons,
          List.count_cons_self]
        push_cast
        ring
  rw [(proposition_9_7_general hr B hi R T t).1 ht h hT, hX, hT]
  linear_combination (-(h.count true : ℝ)) * hs

/-- **The fixed fee** (Laffont-Martimort, p. 353): `T k` is unbounded as the number of periods goes
to infinity, unless `k = 0`. Its sign is the sign of `k`, so it can go to minus infinity. -/
theorem claim_9_fixed_fee (k : ℝ) :
    (0 < k → Filter.Tendsto (fun T : ℕ => (T : ℝ) * k) Filter.atTop Filter.atTop) ∧
      (k < 0 → Filter.Tendsto (fun T : ℕ => (T : ℝ) * k) Filter.atTop Filter.atBot) ∧
      (k = 0 → ∀ T : ℕ, (T : ℝ) * k = 0) :=
  ⟨fun h => tendsto_natCast_atTop_atTop.atTop_mul_const h,
    fun h => tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h, fun h T => by rw [h, mul_zero]⟩

/-- **The program (P)** (Laffont-Martimort, p. 352): the payoff of a contract that is the sum of a
pair of transfers for each period. -/
theorem claim_9_program (S t1 t2 : Pair) :
    (binaryEffort r hr B).payoff (fun ω => if ω then S.hi else S.lo) 2
        (fun h => (if h.head? = some true then t1.hi else t1.lo) +
          if h.getLast? = some true then t2.hi else t2.lo) =
      B.p1 ^ 2 * (2 * S.hi - t1.hi - t2.hi) +
        B.p1 * (1 - B.p1) * (2 * S.hi + 2 * S.lo - t1.hi - t1.lo - t2.hi - t2.lo) +
        (1 - B.p1) ^ 2 * (2 * S.lo - t1.lo - t2.lo) := by
  simp [StaticEffort.payoff, StaticEffort.expect, StaticEffort.always, binaryEffort, Binary.prob]
  ring

/-- The hypothesis of Proposition 9.7 holds in the example `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`, for the
coefficient of risk aversion `r = 1/4`. -/
theorem proposition_9_7_instance : CaraInducible (1 / 4) Binary.instanceA := by
  rw [caraInducible_instance, Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.add_one_le_exp (-(1 / 4) : ℝ)
  rw [Real.exp_neg] at h
  have h1 := Real.exp_pos (1 / 4 : ℝ)
  have h2 : (Real.exp (1 / 4 : ℝ))⁻¹ * Real.exp (1 / 4) = 1 := inv_mul_cancel₀ h1.ne'
  nlinarith

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Normal output and linear contracts (Section 9.6.2, the model of Holmström and Milgrom)

Laffont and Martimort, pp. 353-354. Aggregate output is normal with mean `e` and variance `σ²`, the
contract is linear, `t(q) = a + b q`, the agent has constant absolute risk aversion `r` and the cost
of effort is `e²/2`.

* `equation_9_60`, `equation_9_60_printed_false`: the coefficient of the Brownian motion is `σ`.
* `equation_9_61`: the certainty equivalent, for any cost of effort.
* `claim_9_effort_choice`, `claim_9_zero_wealth`: `e = b` and `a = (r σ² - 1) e²/2`.
* `equation_9_62`: the principal's payoff.
* `equation_9_63`: the optimal linear contract, among all slopes, fees and incentive compatible
  efforts; `claim_9_normal_statics`: comparative statics.

That a linear contract is optimal among all contracts of the continuous-time model is cited by the
book from Holmström and Milgrom (1987) and is not proved here.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazardConstraints MeasureTheory ProbabilityTheory

/-- The variance `σ²` as a nonnegative real number. -/
def normalVar (σ : ℝ) : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩

/-- **(9.60), corrected** (Laffont-Martimort, p. 353): with `dq = e dt + σ dB` the output at the end
of the unit interval is `e + σ B(1)`, where `B(1)` is standard normal; it is normal with mean `e`
and variance `σ²`, as the text says. -/
theorem equation_9_60 (e σ : ℝ) :
    (gaussianReal 0 1).map (fun z => e + σ * z) = gaussianReal e (normalVar σ) := by
  have h : (fun z => e + σ * z) = (fun x => e + x) ∘ fun z => σ * z := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · rw [mul_one]; rfl

/-- **(9.60) as printed**, `dq = e dt + σ² dB`, gives the variance `σ⁴`, which is not `σ²` unless
`σ² ∈ {0, 1}` (Laffont-Martimort, p. 353). -/
theorem equation_9_60_printed_false {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ ^ 2 ≠ 1) (e : ℝ) :
    (gaussianReal 0 1).map (fun z => e + σ ^ 2 * z) ≠ gaussianReal e (normalVar σ) := by
  rw [equation_9_60]
  intro h
  have h2 := (gaussianReal_ext_iff.1 h).2
  have h3 : (σ ^ 2) ^ 2 = σ ^ 2 := congrArg NNReal.toReal h2
  have h4 : σ ^ 2 * (σ ^ 2 - 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  · exact h1 (by linarith)

/-- The certainty equivalent of the final wealth. -/
noncomputable def normalWealth (r σ a b c e : ℝ) : ℝ := a + b * e - c - r * b ^ 2 * σ ^ 2 / 2

/-- **(9.61)** (Laffont-Martimort, pp. 353-354). For `σ ≠ 0` and effort `e` with the cost `c =
ψ(e)`, the expected utility of the linear contract `a + b q` is `-exp(-r wₑ)`, with
`wₑ = a + b e - ψ(e) - r b² σ²/2`. The integral is written with the normal density, as in the book.
The book calls the utility function one of constant relative risk aversion; it is absolute. -/
theorem equation_9_61 {σ : ℝ} (hσ : σ ≠ 0) (r a b c e : ℝ) :
    ∫ q, caraU r (a + b * q - c) *
        ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      caraU r (normalWealth r σ a b c e) := by
  have hv : normalVar σ ≠ 0 := by
    intro h
    exact hσ (pow_eq_zero_iff two_ne_zero |>.1 (congrArg NNReal.toReal h))
  have h1 : ∫ q, caraU r (a + b * q - c) *
      ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      ∫ q, caraU r (a + b * q - c) ∂gaussianReal e (normalVar σ) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [gaussianPDFReal, smul_eq_mul]
    rw [mul_comm]
    rfl
  have h2 : ∀ q, caraU r (a + b * q - c) =
      -Real.exp (-(r * (a - c))) * Real.exp (-(r * b) * q) := by
    intro q
    rw [caraU, neg_mul, ← Real.exp_add]
    congr 2
    ring
  have h3 : ∫ q, Real.exp (-(r * b) * q) ∂gaussianReal e (normalVar σ) =
      Real.exp (e * -(r * b) + σ ^ 2 * (-(r * b)) ^ 2 / 2) :=
    congrFun (mgf_id_gaussianReal (μ := e) (v := normalVar σ)) (-(r * b))
  rw [h1]
  simp only [h2]
  rw [integral_const_mul, h3, caraU, neg_mul, ← Real.exp_add]
  congr 2
  unfold normalWealth
  ring

/-- **The choice of effort** (Laffont-Martimort, p. 354). With the cost `e²/2`, the effort `e ≥ 0`
is best for the agent iff `e = max 0 b`; so `e = b` is necessary and sufficient when `b ≥ 0`. -/
theorem claim_9_effort_choice (r σ a b : ℝ) {e : ℝ} (he : 0 ≤ e) :
    ((∀ x, 0 ≤ x → normalWealth r σ a b (x ^ 2 / 2) x ≤ normalWealth r σ a b (e ^ 2 / 2) e) ↔
      e = max 0 b) ∧ (0 ≤ b → (max 0 b = b)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => max_eq_right h⟩
  · have h1 := h (max 0 b) (le_max_left _ _)
    unfold normalWealth at h1
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb] at h1 ⊢
      nlinarith [sq_nonneg (e - b)]
    · rw [max_eq_left hb] at h1 ⊢
      nlinarith [mul_nonneg he (neg_nonneg.2 hb), sq_nonneg e]
  · intro x hx
    unfold normalWealth
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb] at h
      rw [h]
      nlinarith [sq_nonneg (x - b)]
    · rw [max_eq_left hb] at h
      rw [h]
      nlinarith [mul_nonneg hx (neg_nonneg.2 hb), sq_nonneg x]

/-- **The fixed fee** (Laffont-Martimort, p. 354): with `b = e` the certainty equivalent of the
agent's wealth is zero iff `a = (r σ² - 1) e²/2`. -/
theorem claim_9_zero_wealth (r σ a e : ℝ) :
    normalWealth r σ a e (e ^ 2 / 2) e = 0 ↔ a = (r * σ ^ 2 - 1) * (e ^ 2 / 2) := by
  unfold normalWealth
  constructor <;> intro h <;> linarith

/-- **(9.62)** (Laffont-Martimort, p. 354): the principal's expected payoff is `(1 - b) e - a`. -/
theorem equation_9_62 {σ : ℝ} (hσ : σ ≠ 0) (a b e : ℝ) :
    ∫ q, (q - (a + b * q)) *
        ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      (1 - b) * e - a := by
  have hv : normalVar σ ≠ 0 := by
    intro h
    exact hσ (pow_eq_zero_iff two_ne_zero |>.1 (congrArg NNReal.toReal h))
  have h1 : ∫ q, (q - (a + b * q)) *
      ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(q - e) ^ 2 / (2 * σ ^ 2))) =
      ∫ q, ((1 - b) * q - a) ∂gaussianReal e (normalVar σ) := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have e1 : q - (a + b * q) = (1 - b) * q - a := by ring
    simp only [gaussianPDFReal, smul_eq_mul, e1]
    rw [mul_comm]
    rfl
  have hint : Integrable (fun q : ℝ => (1 - b) * q) (gaussianReal e (normalVar σ)) :=
    ((memLp_id_gaussianReal (μ := e) (v := normalVar σ) 1).integrable (by norm_num)).const_mul _
  rw [h1, integral_sub hint (integrable_const a), integral_const_mul, integral_id_gaussianReal]
  simp

/-- A linear contract `(a, b)` with a recommended effort `e`. -/
structure NormalContract where
  /-- The fixed fee. -/
  a : ℝ
  /-- The slope. -/
  b : ℝ
  /-- The effort. -/
  e : ℝ

/-- **The principal's problem (P)** (Laffont-Martimort, p. 354): the effort is best for the agent,
whose certainty equivalent is at least zero. -/
def NormalFeasible (r σ : ℝ) (K : NormalContract) : Prop :=
  0 ≤ K.e ∧ (∀ x, 0 ≤ x →
    normalWealth r σ K.a K.b (x ^ 2 / 2) x ≤ normalWealth r σ K.a K.b (K.e ^ 2 / 2) K.e) ∧
    0 ≤ normalWealth r σ K.a K.b (K.e ^ 2 / 2) K.e

/-- **(9.63)** (Laffont-Martimort, p. 354). Among all linear contracts exactly one is optimal: its
slope and effort are `e^SB = 1/(1 + r σ²)` and its fixed fee is `(r σ² - 1) (e^SB)²/2`. The effort
is below the first-best effort `1`, the maximiser of `e - e²/2`; the principal's payoff is `e^SB/2`.
-/
theorem equation_9_63 {r σ : ℝ} (hr : 0 < r) (hσ : σ ≠ 0) :
    let eSB := 1 / (1 + r * σ ^ 2)
    (∀ K, IsBest (NormalFeasible r σ) (fun K => (1 - K.b) * K.e - K.a) K ↔
      K = ⟨(r * σ ^ 2 - 1) * (eSB ^ 2 / 2), eSB, eSB⟩) ∧
    (1 - eSB) * eSB - (r * σ ^ 2 - 1) * (eSB ^ 2 / 2) = eSB / 2 ∧
    0 < eSB ∧ eSB < 1 ∧ ∀ e : ℝ, e ≠ 1 → e - e ^ 2 / 2 < 1 - 1 ^ 2 / 2 := by
  intro s
  have hk : 0 < r * σ ^ 2 := mul_pos hr (sq_pos_of_ne_zero hσ)
  have hs : s * (1 + r * σ ^ 2) = 1 := one_div_mul_cancel (by linarith)
  have hs0 : 0 < s := one_div_pos.2 (by linarith)
  have hval : (1 - s) * s - (r * σ ^ 2 - 1) * (s ^ 2 / 2) = s / 2 := by
    linear_combination (-(s / 2)) * hs
  have hf : NormalFeasible r σ ⟨(r * σ ^ 2 - 1) * (s ^ 2 / 2), s, s⟩ :=
    ⟨hs0.le, (claim_9_effort_choice r σ _ s hs0.le).1.2 (max_eq_right hs0.le).symm,
      ((claim_9_zero_wealth r σ _ s).2 rfl).ge⟩
  have hbound : ∀ K, NormalFeasible r σ K → (1 - K.b) * K.e - K.a ≤ s / 2 ∧
      (s / 2 ≤ (1 - K.b) * K.e - K.a → K = ⟨(r * σ ^ 2 - 1) * (s ^ 2 / 2), s, s⟩) := by
    rintro ⟨a, b, e⟩ ⟨h0, h1, h2⟩
    simp only at h0 h1 h2 ⊢
    have he := (claim_9_effort_choice r σ a b h0).1.1 h1
    unfold normalWealth at h2
    rcases le_total 0 b with hb | hb
    · rw [max_eq_right hb] at he
      subst he
      have h3 : s / 2 - (e - (1 + r * σ ^ 2) * (e ^ 2 / 2)) =
          (1 + r * σ ^ 2) / 2 * (e - s) ^ 2 := by
        linear_combination (e - s / 2) * hs
      have h4 : 0 ≤ (1 + r * σ ^ 2) / 2 * (e - s) ^ 2 := by positivity
      refine ⟨by linarith, fun h5 => ?_⟩
      have h6 : (1 + r * σ ^ 2) / 2 * (e - s) ^ 2 = 0 := by linarith
      have h7 : e = s := by
        have := (mul_eq_zero.1 h6).resolve_left (by positivity)
        linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
      subst h7
      have h8 : a = (r * σ ^ 2 - 1) * (s ^ 2 / 2) := by linarith
      rw [h8]
    · rw [max_eq_left hb] at he
      subst he
      have : 0 ≤ r * b ^ 2 * σ ^ 2 := by positivity
      have h3 : (1 - b) * 0 - a ≤ 0 := by linarith
      exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨fun K => ⟨fun h => (hbound K h.1).2 ?_, ?_⟩, hval, hs0, ?_, fun e he => ?_⟩
  · have := h.2 _ hf
    simp only at this
    linarith
  · rintro rfl
    refine ⟨hf, fun K hK => ?_⟩
    simp only
    rw [hval]
    exact (hbound K hK).1
  · nlinarith
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 he)
    nlinarith

/-- **Comparative statics** (Laffont-Martimort, p. 354): the second-best effort decreases strictly
with the risk aversion `r` and with the variance `σ²`. -/
theorem claim_9_normal_statics {r r' v v' : ℝ} (hr : 0 < r) (hv : 0 < v) :
    (r < r' → 1 / (1 + r' * v) < 1 / (1 + r * v)) ∧
      (v < v' → 1 / (1 + r * v') < 1 / (1 + r * v)) := by
  have h := mul_pos hr hv
  constructor <;> intro hlt <;> refine one_div_lt_one_div_of_lt (by linarith) ?_
  · linarith [mul_lt_mul_of_pos_right hlt hv]
  · linarith [mul_lt_mul_of_pos_left hlt hr]

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Extending the action space (Section 9.7.1)

Laffont and Martimort, pp. 355-357. A principal buys one unit of a good. The seller can send a
costly signal `s`, at the cost `c(s, θ)`, here `cL(s)` for the type `θL` and `cH(s)` for the type
`θH`.

* `equation_9_64`: without signals, the choice of the price.
* `SignalModel`, `SignalModel.Feasible`: the model and all constraints (9.65)-(9.68).
* `SignalModel.equation_9_69`: monotonicity of signals.
* `SignalModel.claim_9_signal_optimal`: the optimal contract among all feasible contracts when the
  incentive constraint of the type `θL` binds; `SignalModel.claim_9_countervailing`: the other case.
* `SignalModel.equation_9_71`: the corrected first-order condition;
  `SignalModel.equation_9_71_printed_false`, `SignalModel.claim_9_inada_printed_false`: the printed
  one, and the printed Inada conditions, under which there is no signal.
* `SignalModel.equation_9_72_73`: when both types trade.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- The principal's payoff from the posted price `x` for one unit of value `V`: the type `θ` sells
iff `x ≥ θ`. -/
noncomputable def priceValue (V θL θH ν x : ℝ) : ℝ :=
  ν * (if θL ≤ x then V - x else 0) + (1 - ν) * (if θH ≤ x then V - x else 0)

/-- **(9.64)** (Laffont-Martimort, p. 355). The price `θL` gives `ν (V - θL)` and the price `θH`
gives `ν (V - θL) + (1 - ν)(V - θH) - ν Δθ`. The latter is larger iff `V - θH > ν/(1-ν) Δθ`. No
other price does better than the best of these two and no trade. -/
theorem equation_9_64 {V θL θH ν : ℝ} (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    priceValue V θL θH ν θL = ν * (V - θL) ∧
      priceValue V θL θH ν θH =
        ν * (V - θL) + (1 - ν) * (V - θH) - ν * (θH - θL) ∧
      (priceValue V θL θH ν θL < priceValue V θL θH ν θH ↔
        V - θH > ν / (1 - ν) * (θH - θL)) ∧
      ∀ x, priceValue V θL θH ν x ≤
        max 0 (max (priceValue V θL θH ν θL) (priceValue V θL θH ν θH)) := by
  have hν' : 0 < 1 - ν := by linarith
  have e1 : priceValue V θL θH ν θL = ν * (V - θL) := by
    simp [priceValue, hθ.not_ge]
  have e2 : priceValue V θL θH ν θH = ν * (V - θL) + (1 - ν) * (V - θH) - ν * (θH - θL) := by
    simp only [priceValue, hθ.le, le_refl, ↓reduceIte]; ring
  refine ⟨e1, e2, ?_, fun x => ?_⟩
  · rw [e1, e2, gt_iff_lt, div_mul_eq_mul_div, div_lt_iff₀ hν']
    constructor <;> intro h <;> linarith
  · rcases lt_or_ge x θL with h | h
    · simp only [priceValue, h.not_ge, (h.trans hθ).not_ge, ↓reduceIte, mul_zero, add_zero]
      exact le_max_left _ _
    · refine le_max_of_le_right ?_
      rcases lt_or_ge x θH with h2 | h2
      · refine le_max_of_le_left ?_
        rw [e1]
        simp only [priceValue, h, h2.not_ge, ↓reduceIte, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith) h0.le
      · refine le_max_of_le_right ?_
        rw [e2]
        simp only [priceValue, h, h2, ↓reduceIte]
        linarith

/-- **The model with signals** (Laffont-Martimort, p. 355). `cL_gt` is the Spence-Mirrlees property
`c_θs < 0`: the marginal cost of the signal is higher for the type `θL`. `concave` is the strict
concavity of the principal's problem that the book states before (9.70); `bounded` makes the
optimal signal finite. The Inada conditions of the book are not imposed, see
`claim_9_inada_printed_false`. -/
structure SignalModel where
  /-- The value of the unit. -/
  V : ℝ
  /-- The low production cost. -/
  θL : ℝ
  /-- The high production cost. -/
  θH : ℝ
  /-- The probability of the low cost. -/
  ν : ℝ
  /-- The signalling cost of the type `θL`. -/
  cL : ℝ → ℝ
  /-- The marginal signalling cost of the type `θL`. -/
  cL' : ℝ → ℝ
  /-- The signalling cost of the type `θH`. -/
  cH : ℝ → ℝ
  /-- The marginal signalling cost of the type `θH`. -/
  cH' : ℝ → ℝ
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  cL_zero : cL 0 = 0
  cH_zero : cH 0 = 0
  cL_cont : ContinuousOn cL (Set.Ici 0)
  cH_cont : ContinuousOn cH (Set.Ici 0)
  cL_deriv : ∀ s, 0 < s → HasDerivAt cL (cL' s) s
  cH_deriv : ∀ s, 0 < s → HasDerivAt cH (cH' s) s
  cH_pos : ∀ s, 0 < s → 0 < cH' s
  cL_gt : ∀ s, 0 < s → cH' s < cL' s
  concave : StrictAntiOn (fun s => ν * cL' s - cH' s) (Set.Ioi 0)
  bounded : ∃ s, 0 < s ∧ ν * cL' s - cH' s < 0

/-- A contract in rents and signals; both types trade. -/
structure SignalContract where
  /-- The rent of the type `θL`. -/
  UL : ℝ
  /-- The signal of the type `θL`. -/
  sL : ℝ
  /-- The rent of the type `θH`. -/
  UH : ℝ
  /-- The signal of the type `θH`. -/
  sH : ℝ

namespace SignalModel

variable (M : SignalModel)

/-- The spread of production costs. -/
def Δθ : ℝ := M.θH - M.θL

/-- The difference of signalling costs `c(s, θL) - c(s, θH)`. -/
def gap (s : ℝ) : ℝ := M.cL s - M.cH s

/-- The gain from the signal of the type `θH`, up to the constant `-ν Δθ`: rent saved minus cost. -/
def gain (s : ℝ) : ℝ := M.ν * M.cL s - M.cH s

/-- All constraints, with (9.66) corrected: **(9.65)-(9.68)** (Laffont-Martimort, p. 356). -/
structure Feasible (K : SignalContract) : Prop where
  sL_nonneg : 0 ≤ K.sL
  sH_nonneg : 0 ≤ K.sH
  equation_9_65 : K.UL ≥ K.UH + M.Δθ + M.cH K.sH - M.cL K.sH
  equation_9_66 : K.UH ≥ K.UL - M.Δθ + M.cL K.sL - M.cH K.sL
  equation_9_67 : 0 ≤ K.UL
  equation_9_68 : 0 ≤ K.UH

/-- The principal's payoff when both types trade. -/
def payoff (K : SignalContract) : ℝ :=
  M.ν * (M.V - M.θL - M.cL K.sL - K.UL) + (1 - M.ν) * (M.V - M.θH - M.cH K.sH - K.UH)

variable {M}

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem gain_concave : ConcaveFn M.gain fun s => M.ν * M.cL' s - M.cH' s where
  cont := (continuousOn_const.mul M.cL_cont).sub M.cH_cont
  deriv s hs := ((M.cL_deriv s hs).const_mul M.ν).sub (M.cH_deriv s hs)
  anti := M.concave

theorem cH_strictMonoOn : StrictMonoOn M.cH (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) M.cH_cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(M.cH_deriv x hx).deriv]
  exact M.cH_pos x hx

theorem gap_continuousOn : ContinuousOn M.gap (Set.Ici 0) := M.cL_cont.sub M.cH_cont

theorem gap_strictMonoOn : StrictMonoOn M.gap (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) gap_continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have h : HasDerivAt M.gap (M.cL' x - M.cH' x) x := (M.cL_deriv x hx).sub (M.cH_deriv x hx)
  rw [h.deriv]
  exact sub_pos.2 (M.cL_gt x hx)

theorem gap_zero : M.gap 0 = 0 := by simp [gap, M.cL_zero, M.cH_zero]

theorem gain_zero : M.gain 0 = 0 := by simp [gain, M.cL_zero, M.cH_zero]

theorem cH_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ M.cH s := by
  have := (cH_strictMonoOn (M := M)).monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  rwa [M.cH_zero] at this

/-- **The type that signals cheaply** (Laffont-Martimort, p. 355). Under `c_θs < 0` every signal is
cheaper for the **inefficient** type `θH`, not for the efficient one as the text says; and it
relaxes the constraint (9.65), as stated on p. 356. -/
theorem claim_9_signal_cost {s : ℝ} (hs : 0 < s) :
    M.cH s < M.cL s ∧ M.cH s - M.cL s < 0 := by
  have := gap_strictMonoOn (M := M) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs
  rw [gap_zero, gap] at this
  constructor <;> linarith

/-- The incentive constraints as printed cannot be right: in (9.66) the last two terms cancel. The
constraint of the type `θH` says that he does not gain by taking the contract of the type `θL`. -/
theorem equation_9_66 (K : SignalContract) (tL : ℝ) (ht : K.UL = tL - M.θL - M.cL K.sL) :
    tL - M.θH - M.cH K.sL = K.UL - M.Δθ + M.cL K.sL - M.cH K.sL := by
  rw [ht, Δθ]; ring

/-- **(9.69)** (Laffont-Martimort, p. 356): incentive compatibility requires
`c(s̄, θL) - c(s̄, θH) ≥ c(s̲, θL) - c(s̲, θH)`, hence `s̄ ≥ s̲`. -/
theorem equation_9_69 {K : SignalContract} (h : M.Feasible K) :
    M.cL K.sH - M.cH K.sH ≥ M.cL K.sL - M.cH K.sL ∧ K.sL ≤ K.sH := by
  have h1 : M.cL K.sH - M.cH K.sH ≥ M.cL K.sL - M.cH K.sL := by
    linarith [h.equation_9_65, h.equation_9_66]
  exact ⟨h1, (gap_strictMonoOn.le_iff_le (Set.mem_Ici.2 h.sL_nonneg)
    (Set.mem_Ici.2 h.sH_nonneg)).1 h1⟩

/-- The signal `s̄^SB`, the maximiser of `ν c(s, θL) - c(s, θH)`, exists and is unique. -/
theorem signal_existsUnique : ∃! s, OutputMax M.gain s := gain_concave.existsUnique_max M.bounded

/-- The payoff of every feasible contract is at most that of a contract with the same signal of the
type `θH`, no signal of the type `θL` and minimal rents. -/
theorem payoff_le {K : SignalContract} (h : M.Feasible K) :
    M.payoff K ≤ M.ν * (M.V - M.θL) + (1 - M.ν) * (M.V - M.θH) - (1 - M.ν) * M.cH K.sH -
        M.ν * max 0 (M.Δθ - M.gap K.sH) ∧
      (M.ν * (M.V - M.θL) + (1 - M.ν) * (M.V - M.θH) - (1 - M.ν) * M.cH K.sH -
        M.ν * max 0 (M.Δθ - M.gap K.sH) ≤ M.payoff K →
          K.sL = 0 ∧ K.UH = 0 ∧ K.UL = max 0 (M.Δθ - M.gap K.sH)) := by
  have hν := M.ν_pos
  have hν' := one_sub_ν_pos (M := M)
  have h1 : max 0 (M.Δθ - M.gap K.sH) ≤ K.UL := by
    refine max_le h.equation_9_67 ?_
    unfold gap
    linarith [h.equation_9_65, h.equation_9_68]
  have hcL : 0 ≤ M.cL K.sL ∧ (K.sL ≠ 0 → 0 < M.cL K.sL) := by
    rcases h.sL_nonneg.eq_or_lt with e | e
    · rw [← e, M.cL_zero]; exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have := (claim_9_signal_cost (M := M) e).1
      have h2 := cH_nonneg (M := M) h.sL_nonneg
      exact ⟨by linarith, fun _ => by linarith⟩
  have h2 := mul_le_mul_of_nonneg_left h1 hν.le
  have h3 := mul_nonneg hν.le hcL.1
  have h4 := mul_nonneg hν'.le h.equation_9_68
  unfold payoff
  refine ⟨by linarith, fun h5 => ⟨?_, ?_, ?_⟩⟩
  · by_contra hne
    linarith [mul_pos hν (hcL.2 hne)]
  · by_contra hne
    linarith [mul_pos hν' (lt_of_le_of_ne h.equation_9_68 (Ne.symm hne))]
  · by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 (Ne.symm hne)) hν]

theorem minimal_feasible {s : ℝ} (hs : 0 ≤ s) :
    M.Feasible ⟨max 0 (M.Δθ - M.gap s), 0, 0, s⟩ := by
  have h1 := le_max_right 0 (M.Δθ - M.gap s)
  refine ⟨le_rfl, hs, ?_, ?_, le_max_left _ _, le_rfl⟩
  · unfold gap at h1 ⊢
    simp only
    linarith
  · simp only [M.cL_zero, M.cH_zero]
    have h2 : max 0 (M.Δθ - M.gap s) ≤ M.Δθ := by
      refine max_le Δθ_pos.le ?_
      have := (gap_strictMonoOn (M := M)).monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
      rw [gap_zero] at this
      linarith
    linarith

theorem minimal_payoff (s : ℝ) : M.payoff ⟨max 0 (M.Δθ - M.gap s), 0, 0, s⟩ =
    M.ν * (M.V - M.θL) + (1 - M.ν) * (M.V - M.θH) - (1 - M.ν) * M.cH s -
      M.ν * max 0 (M.Δθ - M.gap s) := by
  simp only [payoff, M.cL_zero]; ring

/-- **The optimal contract with signals, (9.70)** (Laffont-Martimort, p. 356). Let `s` maximise the
gain `ν c(s, θL) - c(s, θH)`, and suppose that `c(s, θL) - c(s, θH) ≤ Δθ`, the case on which the
book focuses. Among all contracts that satisfy (9.65)-(9.68) exactly one is optimal: the type `θL`
sends no signal and has the rent `Δθ - (c(s, θL) - c(s, θH))`, the type `θH` sends `s` and has no
rent. So (9.65) and (9.68) bind; the book prints (9.67) in place of (9.68). -/
theorem claim_9_signal_optimal {s : ℝ} (hs : OutputMax M.gain s) (hgap : M.gap s ≤ M.Δθ)
    (K : SignalContract) :
    IsBest M.Feasible M.payoff K ↔ K = ⟨M.Δθ - M.gap s, 0, 0, s⟩ := by
  have hν := M.ν_pos
  have e : max 0 (M.Δθ - M.gap s) = M.Δθ - M.gap s := max_eq_right (by linarith)
  have hf := minimal_feasible (M := M) hs.1
  have hv := minimal_payoff (M := M) s
  rw [e] at hf hv
  -- the reduced objective
  have hred : ∀ x, 0 ≤ x → (1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≥
      (1 - M.ν) * M.cH s + M.ν * (M.Δθ - M.gap s) ∧
      ((1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≤
        (1 - M.ν) * M.cH s + M.ν * (M.Δθ - M.gap s) → x = s) := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (M.Δθ - M.gap x)) hν.le
    have h2 := hs.2 x hx
    have e2 : ∀ y, (1 - M.ν) * M.cH y + M.ν * (M.Δθ - M.gap y) = M.ν * M.Δθ - M.gain y := by
      intro y; unfold gap gain; ring
    have e3 := e2 x
    have e4 := e2 s
    refine ⟨by linarith, fun h3 => ?_⟩
    by_contra hne
    linarith [gain_concave.max_strict hs hx hne]
  constructor
  · intro h
    have h1 := h.2 _ hf
    rw [hv] at h1
    obtain ⟨h2, h3⟩ := payoff_le h.1
    obtain ⟨h4, h5⟩ := hred K.sH h.1.sH_nonneg
    obtain ⟨a1, a2, a3⟩ := h3 (by linarith)
    have a4 := h5 (by linarith)
    rw [a4, e] at a3
    obtain ⟨UL, sL, UH, sH⟩ := K
    simp only at a1 a2 a3 a4
    rw [a1, a2, a3, a4]
  · rintro rfl
    refine ⟨hf, fun K hK => ?_⟩
    rw [hv]
    linarith [(payoff_le hK).1, (hred K.sH hK.sH_nonneg).1]

/-- **Countervailing incentives** (Laffont-Martimort, p. 356), the case that the book sets aside. If
`c(s, θL) - c(s, θH) > Δθ` at the maximiser `s` of the gain, there is a signal `s₀ < s` with
`c(s₀, θL) - c(s₀, θH) = Δθ`, and the only optimal contract has this signal for the type `θH`, no
signal for the type `θL`, and no rent for either type. -/
theorem claim_9_countervailing {s : ℝ} (hs : OutputMax M.gain s) (hgap : M.Δθ < M.gap s) :
    ∃ s0, 0 < s0 ∧ s0 < s ∧ M.gap s0 = M.Δθ ∧
      ∀ K, IsBest M.Feasible M.payoff K ↔ K = ⟨0, 0, 0, s0⟩ := by
  have hν := M.ν_pos
  have hν' := one_sub_ν_pos (M := M)
  obtain ⟨s0, hs0, hg0⟩ := intermediate_value_Icc hs.1
    (gap_continuousOn (M := M) |>.mono fun x hx => Set.mem_Ici.2 hx.1)
    (show M.Δθ ∈ Set.Icc (M.gap 0) (M.gap s) from ⟨by rw [gap_zero]; exact Δθ_pos.le, hgap.le⟩)
  have h0 : 0 < s0 := by
    rcases hs0.1.eq_or_lt with e | e
    · rw [← e, gap_zero] at hg0; linarith [Δθ_pos (M := M)]
    · exact e
  have h1 : s0 < s := by
    rcases hs0.2.eq_or_lt with e | e
    · rw [e] at hg0; linarith
    · exact e
  have e : max 0 (M.Δθ - M.gap s0) = 0 := by rw [hg0, sub_self, max_self]
  have hf := minimal_feasible (M := M) h0.le
  have hv := minimal_payoff (M := M) s0
  rw [e] at hf hv
  have hred : ∀ x, 0 ≤ x → (1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≥
      (1 - M.ν) * M.cH s0 ∧ ((1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≤
        (1 - M.ν) * M.cH s0 → x = s0) := by
    intro x hx
    rcases lt_trichotomy x s0 with h2 | h2 | h2
    · have h3 := gain_concave.lt_of_lt_max hs hx h2 h1.le
      have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (M.Δθ - M.gap x)) hν.le
      have e2 : ∀ y, (1 - M.ν) * M.cH y + M.ν * (M.Δθ - M.gap y) = M.ν * M.Δθ - M.gain y := by
        intro y; unfold gap gain; ring
      have e3 := e2 x
      have e4 := e2 s0
      rw [hg0, sub_self, mul_zero, add_zero] at e4
      exact ⟨by linarith, fun h => by linarith⟩
    · subst h2
      rw [e, mul_zero, add_zero]
      exact ⟨le_rfl, fun _ => rfl⟩
    · have h3 := mul_lt_mul_of_pos_left (cH_strictMonoOn (M := M) (Set.mem_Ici.2 h0.le)
        (Set.mem_Ici.2 hx) h2) hν'
      have h4 := mul_nonneg hν.le (le_max_left 0 (M.Δθ - M.gap x))
      exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨s0, h0, h1, hg0, fun K => ⟨fun h => ?_, ?_⟩⟩
  · have h1 := h.2 _ hf
    rw [hv] at h1
    obtain ⟨h2, h3⟩ := payoff_le h.1
    obtain ⟨h4, h5⟩ := hred K.sH h.1.sH_nonneg
    obtain ⟨a1, a2, a3⟩ := h3 (by linarith)
    have a4 := h5 (by linarith)
    rw [a4, e] at a3
    obtain ⟨UL, sL, UH, sH⟩ := K
    simp only at a1 a2 a3 a4
    rw [a1, a2, a3, a4]
  · rintro rfl
    refine ⟨hf, fun K hK => ?_⟩
    rw [hv]
    linarith [(payoff_le hK).1, (hred K.sH hK.sH_nonneg).1]

/-- **(9.71), corrected** (Laffont-Martimort, p. 356). A positive signal `s` is `s̄^SB` iff
`c_s(s, θH) = ν/(1-ν) (c_s(s, θL) - c_s(s, θH))`. The signal is positive iff
`ν c_s(s, θL) > c_s(s, θH)` for some `s > 0`. -/
theorem equation_9_71 : (∀ s, 0 < s → (OutputMax M.gain s ↔
      M.cH' s = M.ν / (1 - M.ν) * (M.cL' s - M.cH' s))) ∧
    ∀ s, OutputMax M.gain s → (0 < s ↔ ∃ x, 0 < x ∧ M.cH' x < M.ν * M.cL' x) := by
  have hν' := one_sub_ν_pos (M := M)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [gain_concave.max_iff_foc hs, div_mul_eq_mul_div, eq_div_iff hν'.ne']
    constructor <;> intro h <;> linarith
  · rw [gain_concave.max_pos_iff hs]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith

/-- **(9.71) as printed is false** (Laffont-Martimort, p. 356): with the factor `-ν/(1-ν)` the
right-hand side is negative at every positive signal, while the left-hand side is positive. So no `s
> 0` satisfies the printed equation. -/
theorem equation_9_71_printed_false {s : ℝ} (hs : 0 < s) :
    -M.ν / (1 - M.ν) * (M.cL' s - M.cH' s) < 0 ∧
      M.cH' s ≠ -M.ν / (1 - M.ν) * (M.cL' s - M.cH' s) := by
  have h1 : -M.ν / (1 - M.ν) * (M.cL' s - M.cH' s) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos M.ν_pos) one_sub_ν_pos)
      (sub_pos.2 (M.cL_gt s hs))
  exact ⟨h1, fun h => by linarith [M.cH_pos s hs]⟩

/-- A strictly decreasing function on `(0, ∞)` that tends to `0` at `0` is negative. -/
theorem neg_of_tendsto_zero {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ioi 0))
    (h0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) {s : ℝ} (hs : 0 < s) : f s < 0 := by
  have h1 : f (s / 2) ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with x hx
    exact (hf hx.1 (Set.mem_Ioi.2 (half_pos hs)) hx.2).le
  exact (hf (Set.mem_Ioi.2 (half_pos hs)) (Set.mem_Ioi.2 hs) (half_lt_self hs)).trans_le h1

/-- **The Inada conditions of p. 355 exclude signals** (Laffont-Martimort, pp. 355-356). If
`c_s(0, θL) = c_s(0, θH) = 0`, then in the strictly concave problem the optimal signal is `s̄^SB =
0`, contrary to "the inefficient type is induced to send a positive signal". -/
theorem claim_9_inada_printed_false
    (hL : Filter.Tendsto M.cL' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hH : Filter.Tendsto M.cH' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : OutputMax M.gain 0 := by
  obtain ⟨s, hs, -⟩ := signal_existsUnique (M := M)
  have h1 : Filter.Tendsto (fun s => M.ν * M.cL' s - M.cH' s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by simpa using (hL.const_mul M.ν).sub hH
  have h2 := (gain_concave.max_zero_iff hs).2 fun a ha =>
    (neg_of_tendsto_zero M.concave h1 ha).le
  rwa [h2] at hs

/-- **The assumptions of p. 355 contradict each other** (Laffont-Martimort). Let `d(s)` be the
difference `c_s(s, θL) - c_s(s, θH)`. `c_θss > 0` makes `d` strictly decreasing, the two Inada
conditions give `d(0) = 0`, and then `d < 0`, whereas `c_θs < 0` requires `d > 0`. -/
theorem claim_9_assumptions_inconsistent : ¬ ∃ d : ℝ → ℝ, StrictAntiOn d (Set.Ioi 0) ∧
    Filter.Tendsto d (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ ∀ s, 0 < s → 0 < d s := by
  rintro ⟨d, h1, h2, h3⟩
  exact lt_asymm (neg_of_tendsto_zero h1 h2 one_pos) (h3 1 one_pos)

/-- **(9.72)-(9.73)** (Laffont-Martimort, p. 357). In the case of `claim_9_signal_optimal`, trading
with both types and using the signal is strictly better than trading with the type `θL` alone at the
price `θL` iff (9.73) holds. The right-hand side of (9.73) is at most that of (9.64), and strictly
smaller iff the optimal signal is positive. -/
theorem equation_9_72_73 {s : ℝ} (hs : OutputMax M.gain s) :
    (M.ν * (M.V - M.θL) < M.payoff ⟨M.Δθ - M.gap s, 0, 0, s⟩ ↔
      M.V - M.θH > M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) + M.ν / (1 - M.ν) * M.Δθ) ∧
    M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) + M.ν / (1 - M.ν) * M.Δθ ≤
      M.ν / (1 - M.ν) * M.Δθ ∧
    (M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) + M.ν / (1 - M.ν) * M.Δθ <
      M.ν / (1 - M.ν) * M.Δθ ↔ 0 < s) := by
  have hν' := one_sub_ν_pos (M := M)
  have e : M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) = -(M.gain s / (1 - M.ν)) := by
    unfold gain; field_simp; ring
  have h0 := hs.2 0 le_rfl
  rw [gain_zero] at h0
  refine ⟨?_, ?_, ?_⟩
  · have e2 : M.payoff ⟨M.Δθ - M.gap s, 0, 0, s⟩ = M.ν * (M.V - M.θL) +
        (1 - M.ν) * (M.V - M.θH - (-(M.gain s / (1 - M.ν)) + M.ν / (1 - M.ν) * M.Δθ)) := by
      simp only [payoff, M.cL_zero, gap, gain]; field_simp; ring
    rw [e, e2]
    constructor
    · intro h
      have := pos_of_mul_pos_right (by linarith : 0 < (1 - M.ν) * (M.V - M.θH -
        (-(M.gain s / (1 - M.ν)) + M.ν / (1 - M.ν) * M.Δθ))) hν'.le
      linarith
    · intro h
      have := mul_pos hν' (by linarith : 0 < M.V - M.θH -
        (-(M.gain s / (1 - M.ν)) + M.ν / (1 - M.ν) * M.Δθ))
      linarith
  · rw [e]
    linarith [div_nonneg h0 hν'.le]
  · rw [e]
    constructor
    · intro h
      rcases hs.1.eq_or_lt with e3 | e3
      · rw [← e3, gain_zero, zero_div] at h; linarith
      · exact e3
    · intro h
      have h1 := gain_concave.max_strict hs le_rfl h.ne
      rw [gain_zero] at h1
      linarith [div_pos h1 hν']

/-- An instance: `c(s, θH) = s²/2` and `c(s, θL) = s + s²/2`. Here only `c_s(0, θH) = 0`. -/
noncomputable def signalExample (V θL θH ν : ℝ) (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    SignalModel where
  V := V
  θL := θL
  θH := θH
  ν := ν
  cL := fun s => s + s ^ 2 / 2
  cL' := fun s => 1 + s
  cH := fun s => s ^ 2 / 2
  cH' := fun s => s
  θ_lt := hθ
  ν_pos := h0
  ν_lt := h1
  cL_zero := by norm_num
  cH_zero := by norm_num
  cL_cont := by fun_prop
  cH_cont := by fun_prop
  cL_deriv := fun s _ => ((hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
    (by norm_num)
  cH_deriv := fun s _ => ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)
  cH_pos := fun _ h => h
  cL_gt := fun s _ => by linarith
  concave := fun x _ y _ hxy => by
    have := mul_lt_mul_of_pos_left hxy (sub_pos.2 h1)
    simp only
    linarith
  bounded := ⟨1 / (1 - ν), one_div_pos.2 (by linarith), by
    have : (1 - ν) * (1 / (1 - ν)) = 1 := mul_one_div_cancel (by linarith)
    linarith⟩

/-- In the instance `s̄^SB = ν/(1-ν) > 0` and `c(s, θL) - c(s, θH) = s`; the case of
`claim_9_signal_optimal` is `ν/(1-ν) ≤ Δθ`, and that of `claim_9_countervailing` is `ν/(1-ν) > Δθ`.
-/
theorem signalExample_facts {V θL θH ν : ℝ} (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    OutputMax (signalExample V θL θH ν hθ h0 h1).gain (ν / (1 - ν)) ∧ 0 < ν / (1 - ν) ∧
      (signalExample V θL θH ν hθ h0 h1).gap (ν / (1 - ν)) = ν / (1 - ν) ∧
      (signalExample V θL θH ν hθ h0 h1).Δθ = θH - θL := by
  have hp : 0 < ν / (1 - ν) := div_pos h0 (by linarith)
  refine ⟨(equation_9_71.1 _ hp).2 ?_, hp, ?_, rfl⟩
  · change ν / (1 - ν) = ν / (1 - ν) * (1 + ν / (1 - ν) - ν / (1 - ν))
    ring
  · simp only [gap, signalExample]; ring

end SignalModel

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Contracting on costs instead of outputs (Section 9.7.2)

Laffont and Martimort, pp. 357-358. The principal observes the ex post cost `C` and not the output
`q`. The cost functions `C(·, θL)` and `C(·, θH)` are arbitrary increasing convex functions.

* `CostFn`, `CostFn.outputFor`: cost functions and the output `Q(θ, C)` obtained at a given cost.
* `CostModel.Feasible`: the constraints (9.74)-(9.77); `CostModel.claim_9_equal_rents`: they force
  equal rents.
* `CostModel.claim_9_cost_observation`: the first best is the only optimum, without any rent.
* `CostModel.equation_9_78_81`: the first-order conditions.
* `CostModel.claim_9_both_observed`: the case where outputs and costs are both observed.
* `claim_9_cost_beats_output`: comparison with contracts on outputs in the basic model of Chapter 2.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- A cost function with `C(0) = 0`, a positive nondecreasing marginal cost, and unbounded costs. -/
structure CostFn (C C' : ℝ → ℝ) : Prop where
  zero : C 0 = 0
  cont : ContinuousOn C (Set.Ici 0)
  deriv : ∀ q, 0 < q → HasDerivAt C (C' q) q
  pos : ∀ q, 0 < q → 0 < C' q
  mono : MonotoneOn C' (Set.Ioi 0)
  unbounded : ∀ x, ∃ b, 0 ≤ b ∧ x ≤ C b

/-- The output `Q(θ, C)` that costs `x` to a type with the cost function `C`. -/
noncomputable def outputFor (C : ℝ → ℝ) (x : ℝ) : ℝ := Function.invFunOn C (Set.Ici 0) x

namespace CostFn

variable {C C' : ℝ → ℝ}

theorem strictMonoOn (h : CostFn C C') : StrictMonoOn C (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(h.deriv x hx).deriv]
  exact h.pos x hx

theorem outputFor_spec (h : CostFn C C') {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ outputFor C x ∧ C (outputFor C x) = x := by
  obtain ⟨b, hb, hxb⟩ := h.unbounded x
  obtain ⟨q, hq, hqx⟩ := intermediate_value_Icc hb (h.cont.mono fun y hy => Set.mem_Ici.2 hy.1)
    (show x ∈ Set.Icc (C 0) (C b) from ⟨by rwa [h.zero], hxb⟩)
  have he : ∃ q ∈ Set.Ici (0 : ℝ), C q = x := ⟨q, Set.mem_Ici.2 hq.1, hqx⟩
  exact ⟨Function.invFunOn_mem he, Function.invFunOn_eq he⟩

theorem outputFor_cost (h : CostFn C C') {q : ℝ} (hq : 0 ≤ q) : outputFor C (C q) = q :=
  h.strictMonoOn.injOn.leftInvOn_invFunOn (Set.mem_Ici.2 hq)

theorem cost_nonneg (h : CostFn C C') {q : ℝ} (hq : 0 ≤ q) : 0 ≤ C q := by
  have := h.strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  rwa [h.zero] at this

/-- **`Q_C(θ, C) = 1/C_q(q, θ)`** (Laffont-Martimort, p. 358). -/
theorem outputFor_deriv (h : CostFn C C') {q : ℝ} (hq : 0 < q) :
    HasDerivAt (outputFor C) (1 / C' q) (C q) := by
  have h0 : 0 < C q := by
    have := h.strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq
    rwa [h.zero] at this
  have hmono : StrictMonoOn (outputFor C) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h1 := h.outputFor_spec (le_of_lt hx)
    have h2 := h.outputFor_spec (le_of_lt hy)
    refine (h.strictMonoOn.lt_iff_lt (Set.mem_Ici.2 h1.1) (Set.mem_Ici.2 h2.1)).1 ?_
    rw [h1.2, h2.2]
    exact hxy
  have hcont : ContinuousAt (outputFor C) (C q) := by
    refine hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds h0) ?_
    rw [h.outputFor_cost hq.le]
    refine Filter.mem_of_superset (Ioi_mem_nhds hq) fun y hy => ?_
    have h1 := h.strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hy)) hy
    rw [h.zero] at h1
    exact ⟨C y, h1, h.outputFor_cost (le_of_lt hy)⟩
  have h1 : HasDerivAt C (C' q) (outputFor C (C q)) := by
    rw [h.outputFor_cost hq.le]; exact h.deriv q hq
  rw [one_div]
  refine h1.of_local_left_inverse hcont (h.pos q hq).ne' ?_
  filter_upwards [Ioi_mem_nhds h0] with y hy
  exact (h.outputFor_spec (le_of_lt hy)).2

end CostFn

/-- **The model of Section 9.7.2** (Laffont-Martimort, pp. 357-358). -/
structure CostModel where
  /-- The surplus. -/
  S : ℝ → ℝ
  /-- The marginal surplus. -/
  S' : ℝ → ℝ
  /-- The cost function of the type `θL`. -/
  CL : ℝ → ℝ
  /-- The marginal cost of the type `θL`. -/
  CL' : ℝ → ℝ
  /-- The cost function of the type `θH`. -/
  CH : ℝ → ℝ
  /-- The marginal cost of the type `θH`. -/
  CH' : ℝ → ℝ
  /-- The probability of the type `θL`. -/
  ν : ℝ
  surplus : SurplusFn S S'
  costL : CostFn CL CL'
  costH : CostFn CH CH'
  cost_lt : ∀ q, 0 < q → CL q < CH q
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attainL : ∃ b, 0 < b ∧ S' b < CL' b
  attainH : ∃ b, 0 < b ∧ S' b < CH' b

/-- A contract: a transfer and a cost target for each type. -/
structure CostContract where
  /-- The transfer of the type `θL`. -/
  tL : ℝ
  /-- The cost of the type `θL`. -/
  xL : ℝ
  /-- The transfer of the type `θH`. -/
  tH : ℝ
  /-- The cost of the type `θH`. -/
  xH : ℝ

namespace CostModel

variable (M : CostModel)

/-- The incentive and participation constraints **(9.74)-(9.77)** (Laffont-Martimort, p. 358). -/
structure Feasible (K : CostContract) : Prop where
  xL_nonneg : 0 ≤ K.xL
  xH_nonneg : 0 ≤ K.xH
  equation_9_74 : K.tL - K.xL ≥ K.tH - K.xH
  equation_9_75 : K.tH - K.xH ≥ K.tL - K.xL
  equation_9_76 : K.tL - K.xL ≥ 0
  equation_9_77 : K.tH - K.xH ≥ 0

/-- The principal's payoff in the problem (P) of p. 358. -/
noncomputable def payoff (K : CostContract) : ℝ :=
  M.ν * (M.S (outputFor M.CL K.xL) - K.tL) + (1 - M.ν) * (M.S (outputFor M.CH K.xH) - K.tH)

variable {M}

/-- **Equal rents** (Laffont-Martimort, p. 358): (9.74) and (9.75) hold iff both types have the same
rent. -/
theorem claim_9_equal_rents (K : CostContract) :
    (K.tL - K.xL ≥ K.tH - K.xH ∧ K.tH - K.xH ≥ K.tL - K.xL) ↔ K.tL - K.xL = K.tH - K.xH :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem netL : ConcaveFn (fun q => M.S q - M.CL q) fun q => M.S' q - M.CL' q :=
  M.surplus.concaveFn.sub_mono M.costL.cont M.costL.deriv M.costL.mono

theorem netH : ConcaveFn (fun q => M.S q - M.CH q) fun q => M.S' q - M.CH' q :=
  M.surplus.concaveFn.sub_mono M.costH.cont M.costH.deriv M.costH.mono

/-- The first-best outputs exist and are unique. -/
theorem firstBest_exists : (∃! q, OutputMax (fun q => M.S q - M.CL q) q) ∧
    ∃! q, OutputMax (fun q => M.S q - M.CH q) q := by
  obtain ⟨a, ha, ha'⟩ := M.attainL
  obtain ⟨b, hb, hb'⟩ := M.attainH
  exact ⟨netL.existsUnique_max ⟨a, ha, by linarith⟩, netH.existsUnique_max ⟨b, hb, by linarith⟩⟩

/-- **Observing the cost gives the first best** (Laffont-Martimort, p. 358). Let `qL` and `qH` be
the first-best outputs. Among all contracts that satisfy (9.74)-(9.77) exactly one is optimal: each
type has the cost of his first-best output and is paid this cost, so that there is no rent; the
principal's payoff is the expected first-best surplus. -/
theorem claim_9_cost_observation {qL qH : ℝ} (hL : OutputMax (fun q => M.S q - M.CL q) qL)
    (hH : OutputMax (fun q => M.S q - M.CH q) qH) :
    (∀ K, IsBest Feasible M.payoff K ↔ K = ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩) ∧
      M.payoff ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩ =
        M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) ∧
      outputFor M.CL (M.CL qL) = qL ∧ outputFor M.CH (M.CH qH) = qH := by
  have hν := M.ν_pos
  have hν' : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have eL := M.costL.outputFor_cost hL.1
  have eH := M.costH.outputFor_cost hH.1
  have hv : M.payoff ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩ =
      M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) := by
    simp only [payoff, eL, eH]
  have hf : Feasible ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩ := by
    refine ⟨M.costL.cost_nonneg hL.1, M.costH.cost_nonneg hH.1, ?_, ?_, ?_, ?_⟩ <;> simp
  have key : ∀ K, Feasible K →
      M.payoff K ≤ M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) ∧
      (M.ν * (M.S qL - M.CL qL) + (1 - M.ν) * (M.S qH - M.CH qH) ≤ M.payoff K →
        K = ⟨M.CL qL, M.CL qL, M.CH qH, M.CH qH⟩) := by
    intro K h
    obtain ⟨a1, a2⟩ := M.costL.outputFor_spec h.xL_nonneg
    obtain ⟨b1, b2⟩ := M.costH.outputFor_spec h.xH_nonneg
    have a3 := hL.2 _ a1
    have b3 := hH.2 _ b1
    simp only at a3 b3
    rw [a2] at a3
    rw [b2] at b3
    have a4 : M.S (outputFor M.CL K.xL) - K.tL ≤ M.S qL - M.CL qL := by
      linarith [h.equation_9_76]
    have b4 : M.S (outputFor M.CH K.xH) - K.tH ≤ M.S qH - M.CH qH := by
      linarith [h.equation_9_77]
    have a5 := mul_le_mul_of_nonneg_left a4 hν.le
    have b5 := mul_le_mul_of_nonneg_left b4 hν'.le
    unfold payoff
    refine ⟨by linarith, fun h1 => ?_⟩
    have a6 : M.S (outputFor M.CL K.xL) - K.tL = M.S qL - M.CL qL := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne a4 hne) hν]
    have b6 : M.S (outputFor M.CH K.xH) - K.tH = M.S qH - M.CH qH := by
      by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne b4 hne) hν']
    have a7 : outputFor M.CL K.xL = qL := by
      by_contra hne
      have := netL.max_strict hL a1 hne
      rw [a2] at this
      linarith [h.equation_9_76]
    have b7 : outputFor M.CH K.xH = qH := by
      by_contra hne
      have := netH.max_strict hH b1 hne
      rw [b2] at this
      linarith [h.equation_9_77]
    rw [a7] at a2 a6
    rw [b7] at b2 b6
    obtain ⟨tL, xL, tH, xH⟩ := K
    simp only at a2 b2 a6 b6
    rw [CostContract.mk.injEq]
    exact ⟨by linarith, a2.symm, by linarith, b2.symm⟩
  refine ⟨fun K => ⟨fun h => (key K h.1).2 ?_, ?_⟩, hv, eL, eH⟩
  · have := h.2 _ hf
    rwa [hv] at this
  · rintro rfl
    exact ⟨hf, fun K hK => by rw [hv]; exact (key K hK).1⟩

/-- **(9.78)-(9.81)** (Laffont-Martimort, p. 358), for one type with the cost function `C`: at a
positive output `q` with the cost `x = C(q)`, the first-order condition `S'(q) Q_C(θ, x) = 1` holds
iff `S'(q) = C_q(q, θ)`, iff `q` is the first-best output. -/
theorem equation_9_78_81 {S S' C C' : ℝ → ℝ} (hS : SurplusFn S S') (hC : CostFn C C') {q : ℝ}
    (hq : 0 < q) : (S' q * deriv (outputFor C) (C q) = 1 ↔ S' q = C' q) ∧
      (S' q = C' q ↔ OutputMax (fun q => S q - C q) q) := by
  have h1 := hC.pos q hq
  refine ⟨?_, ?_⟩
  · rw [(hC.outputFor_deriv hq).deriv, mul_one_div, div_eq_one_iff_eq h1.ne']
  · rw [(hS.concaveFn.sub_mono hC.cont hC.deriv hC.mono).max_iff_foc hq, sub_eq_zero]

/-- **Both observables** (Laffont-Martimort, pp. 357-358). If the principal observes `q` and `C`, he
infers the type from any positive output, as `C(q, θL) ≠ C(q, θH)`. With positive first-best outputs
there is a transfer rule `T(q, C)` under which each type strictly prefers his first-best output to
every other output and has no rent. -/
theorem claim_9_both_observed {qL qH : ℝ} (hL : 0 < qL) (hH : 0 < qH) :
    (∀ q, 0 < q → M.CL q ≠ M.CH q) ∧ ∃ T : ℝ → ℝ → ℝ,
      T qL (M.CL qL) - M.CL qL = 0 ∧ (∀ q, q ≠ qL → T q (M.CL q) - M.CL q < 0) ∧
      T qH (M.CH qH) - M.CH qH = 0 ∧ ∀ q, q ≠ qH → T q (M.CH q) - M.CH q < 0 := by
  refine ⟨fun q hq => (M.cost_lt q hq).ne, ?_⟩
  refine ⟨fun q x => if (q = qL ∧ x = M.CL qL) ∨ (q = qH ∧ x = M.CH qH) then x else x - 1,
    ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
  · simp
  · have : ¬((q = qL ∧ M.CL q = M.CL qL) ∨ (q = qH ∧ M.CL q = M.CH qH)) := by
      rintro (h | h)
      · exact hq h.1
      · rw [h.1] at h
        exact (M.cost_lt qH hH).ne h.2
    simp only [this, ↓reduceIte]
    linarith
  · simp
  · have : ¬((q = qL ∧ M.CH q = M.CL qL) ∨ (q = qH ∧ M.CH q = M.CH qH)) := by
      rintro (h | h)
      · rw [h.1] at h
        exact (M.cost_lt qL hL).ne' h.2
      · exact hq h.1
    simp only [this, ↓reduceIte]
    linarith

end CostModel

theorem linear_costFn {θ : ℝ} (hθ : 0 < θ) : CostFn (fun q => θ * q) fun _ => θ where
  zero := mul_zero θ
  cont := by fun_prop
  deriv := fun q _ => ((hasDerivAt_id' q).const_mul θ).congr_deriv (mul_one θ)
  pos := fun _ _ => hθ
  mono := fun _ _ _ _ _ => le_rfl
  unbounded := fun x => ⟨max 0 (x / θ), le_max_left _ _, by
    have h := mul_le_mul_of_nonneg_left (le_max_right 0 (x / θ)) hθ.le
    rwa [mul_div_cancel₀ x hθ.ne'] at h⟩

/-- The basic model of Chapter 2, `C(q, θ) = θ q`, when the cost is observed instead of the output.
-/
def ofBasic (M : BasicModel) : CostModel where
  S := M.S
  S' := M.S'
  CL := fun q => M.θL * q
  CL' := fun _ => M.θL
  CH := fun q => M.θH * q
  CH' := fun _ => M.θH
  ν := M.ν
  surplus := M.surplus
  costL := linear_costFn M.θL_pos
  costH := linear_costFn M.θH_pos
  cost_lt := fun _ hq => mul_lt_mul_of_pos_right M.θ_lt hq
  ν_pos := M.ν_pos
  ν_lt := M.ν_lt
  attainL := M.attain
  attainH := M.attain_of_le M.θ_lt.le

/-- **The choice of the observable** (Laffont-Martimort, p. 358). In the basic model of Chapter 2
the principal gets at least as much when he observes the cost as with any incentive feasible menu
based on the output, and strictly more if the inefficient type's first-best output is positive. -/
theorem claim_9_cost_beats_output (M : BasicModel) {m : Menu ℝ} (hm : M.IncentiveFeasible m) :
    M.payoff m ≤ (ofBasic M).payoff
        ⟨M.θL * M.qL, M.θL * M.qL, M.θH * M.qH, M.θH * M.qH⟩ ∧
      (0 < M.qH → M.payoff m < (ofBasic M).payoff
        ⟨M.θL * M.qL, M.θL * M.qL, M.θH * M.qH, M.θH * M.qH⟩) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hv := (CostModel.claim_9_cost_observation (M := ofBasic M) M.qL_spec M.qH_spec).2.1
  have hv' : (ofBasic M).payoff ⟨M.θL * M.qL, M.θL * M.qL, M.θH * M.qH, M.θH * M.qH⟩ =
      M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH) := hv
  obtain ⟨⟨h1, h2⟩, -, h3, h4⟩ := BasicModel.definition_2_2.1 hm
  have h5 := (BasicModel.equation_2_18 (M := M) (m := m)).2 hm
  have a1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h1) hν.le
  have a2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h2) hν'.le
  have a3 := mul_nonneg hν.le h3
  have a4 := mul_nonneg hν'.le h4
  simp only at a1 a2
  rw [hv', BasicModel.equation_2_19]
  refine ⟨by linarith, fun h0 => ?_⟩
  rcases h2.eq_or_lt with h | h
  · have h6 := (M.surplus.net M.θH).max_strict M.qH_spec h2 (by rw [← h]; exact h0.ne)
    have := mul_lt_mul_of_pos_left h6 hν'
    linarith
  · linarith [mul_pos hν (h5.2 h)]

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Trembling-hand behaviour (Section 9.8.1, Proposition 9.8)

Laffont and Martimort, pp. 358-360. In the basic model of Chapter 2 the efficient type takes his own
contract iff `U̲ ≥ Ū + Δθ q̄ + ε` (9.82), where the error `ε` has the distribution function `G` on
`[-ε̄, ε̄]`.

* `ErrorLaw`, `TrembleFeasible`, `trembleValue`: the errors and the program (P) of p. 360.
* `trembleValue_eq`: the program (P') in the slack `ε̂`.
* `proposition_9_8_exists`: an optimal contract exists.
* `proposition_9_8`: every optimal contract has `q̲ = q̲*`, `Ū = 0`, and the output (9.84).
* `equation_9_85`: the corrected condition for the slack; `claim_9_trembling_corner`,
  `claim_9_trembling_interior`: when the slack is `ε̄` or smaller.
* `claim_9_trembling_distortion`: `q̄^SB ≤ q̄^BR`, strictly iff `G(ε̂) < 1`.
* `claim_9_slack_sign`: the sign of the slack.
* `claim_9_inefficient_no_error`, `footnote_9_25`: the constraints that the program omits.

The counterexamples to the printed statement are in `TremblingUniform`.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- **The distribution of errors** (Laffont-Martimort, p. 359): `G` is a continuous distribution
function on `[-b, b]` with the density `g > 0` in the interior and `G/g` nondecreasing (the book
assumes a positive derivative of `G/g`). -/
structure ErrorLaw where
  /-- The distribution function. -/
  G : ℝ → ℝ
  /-- The density. -/
  g : ℝ → ℝ
  /-- The largest error `ε̄`. -/
  b : ℝ
  b_pos : 0 < b
  cont : Continuous G
  below : ∀ x, x ≤ -b → G x = 0
  above : ∀ x, b ≤ x → G x = 1
  deriv : ∀ x, -b < x → x < b → HasDerivAt G (g x) x
  dens_pos : ∀ x, -b < x → x < b → 0 < g x
  hazard : ∀ x y, -b < x → x ≤ y → y < b → G x / g x ≤ G y / g y

namespace ErrorLaw

variable (E : ErrorLaw)

theorem strictMonoOn : StrictMonoOn E.G (Set.Icc (-E.b) E.b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) E.cont.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(E.deriv x hx.1 hx.2).deriv]
  exact E.dens_pos x hx.1 hx.2

theorem mem_unit (x : ℝ) : 0 ≤ E.G x ∧ E.G x ≤ 1 := by
  have hb := E.b_pos
  rcases le_total x (-E.b) with h | h
  · rw [E.below x h]; norm_num
  · rcases le_total E.b x with h2 | h2
    · rw [E.above x h2]; norm_num
    · have hx : x ∈ Set.Icc (-E.b) E.b := ⟨h, h2⟩
      have h3 := E.strictMonoOn.monotoneOn (Set.left_mem_Icc.2 (by linarith)) hx h
      have h4 := E.strictMonoOn.monotoneOn hx (Set.right_mem_Icc.2 (by linarith)) h2
      rw [E.below _ le_rfl] at h3
      rw [E.above _ le_rfl] at h4
      exact ⟨h3, h4⟩

theorem pos_iff (x : ℝ) : 0 < E.G x ↔ -E.b < x := by
  have hb := E.b_pos
  constructor
  · intro h
    by_contra hc
    rw [E.below x (not_lt.1 hc)] at h
    exact lt_irrefl _ h
  · intro h
    rcases le_total E.b x with h2 | h2
    · rw [E.above x h2]; norm_num
    · have := E.strictMonoOn (Set.left_mem_Icc.2 (by linarith)) ⟨h.le, h2⟩ h
      rwa [E.below _ le_rfl] at this

theorem lt_one_iff (x : ℝ) : E.G x < 1 ↔ x < E.b := by
  have hb := E.b_pos
  constructor
  · intro h
    by_contra hc
    rw [E.above x (not_lt.1 hc)] at h
    exact lt_irrefl _ h
  · intro h
    rcases le_total x (-E.b) with h2 | h2
    · rw [E.below x h2]; norm_num
    · have := E.strictMonoOn ⟨h2, h.le⟩ (Set.right_mem_Icc.2 (by linarith)) h
      rwa [E.above _ le_rfl] at this

end ErrorLaw

variable (M : BasicModel) (E : ErrorLaw)

/-- The slack `ε̂ = U̲ - Ū - Δθ q̄` in the efficient type's incentive constraint. -/
def slack (K : RentContract ℝ) : ℝ := K.Ue - K.Ui - M.Δθ * K.qi

/-- The constraints of the program (P), p. 360: nonnegative outputs and **(9.83)**. -/
structure TrembleFeasible (K : RentContract ℝ) : Prop where
  qe_nonneg : 0 ≤ K.qe
  qi_nonneg : 0 ≤ K.qi
  equation_9_83 : 0 ≤ K.Ui

/-- The principal's payoff in the program (P), p. 360: with probability `1 - G(ε̂)` the efficient
type takes the contract of the inefficient type. -/
noncomputable def trembleValue (K : RentContract ℝ) : ℝ :=
  M.ν * E.G (slack M K) * (M.S K.qe - M.θL * K.qe - K.Ue) +
    (1 - M.ν * E.G (slack M K)) * (M.S K.qi - M.θH * K.qi - K.Ui)

/-- The left-hand side of (9.85): the loss of surplus when the efficient type produces `q`. -/
noncomputable def mistakeLoss (q : ℝ) : ℝ :=
  M.S M.qL - M.θL * M.qL - (M.S q - M.θL * q)

/-- The payoff in the slack and the output `q̄`. -/
noncomputable def reducedValue (s q : ℝ) : ℝ :=
  M.S q - M.θH * q + M.ν * E.G s * (mistakeLoss M q - s)

/-- **The choice (9.82)** (Laffont-Martimort, p. 359): the efficient type takes his contract iff the
error is at most the slack. -/
theorem equation_9_82 (K : RentContract ℝ) (ε : ℝ) :
    K.Ue ≥ K.Ui + M.Δθ * K.qi + ε ↔ ε ≤ slack M K := by
  unfold slack
  constructor <;> intro h <;> linarith

/-- **The program (P')** (Laffont-Martimort, p. 360): the payoff is the reduced payoff minus the
loss from a distorted `q̲` and minus the rent `Ū`. -/
theorem trembleValue_eq (K : RentContract ℝ) : trembleValue M E K =
    reducedValue M E (slack M K) K.qi -
      M.ν * E.G (slack M K) * (M.S M.qL - M.θL * M.qL - (M.S K.qe - M.θL * K.qe)) - K.Ui := by
  have h : K.Ue = slack M K + K.Ui + M.Δθ * K.qi := by unfold slack; ring
  unfold trembleValue reducedValue mistakeLoss
  generalize E.G (slack M K) = G
  rw [h]
  unfold BasicModel.Δθ
  ring

/-- The contract with the slack `s`, the output `q` and no other rent. -/
noncomputable def trembleContract (s q : ℝ) : RentContract ℝ := ⟨s + M.Δθ * q, M.qL, 0, q⟩

theorem trembleContract_facts {s q : ℝ} (hq : 0 ≤ q) :
    TrembleFeasible (trembleContract M s q) ∧
      trembleValue M E (trembleContract M s q) = reducedValue M E s q := by
  have h : slack M (trembleContract M s q) = s := by
    simp only [slack, trembleContract]; ring
  refine ⟨⟨M.qL_nonneg, hq, le_rfl⟩, ?_⟩
  rw [trembleValue_eq, h]
  simp only [trembleContract]
  ring

theorem mistakeLoss_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ mistakeLoss M q :=
  sub_nonneg.2 (M.qL_spec.2 q hq)

/-- `Because q̄ < q̲*, the left-hand side of (9.85) is strictly positive` (p. 360). -/
theorem claim_9_mistakeLoss_pos {q : ℝ} (hq : 0 ≤ q) (h : q < M.qL) : 0 < mistakeLoss M q :=
  sub_pos.2 ((M.surplus.net M.θL).max_strict M.qL_spec hq h.ne)

theorem trembleValue_le {K : RentContract ℝ} (h : TrembleFeasible K) :
    trembleValue M E K ≤ reducedValue M E (slack M K) K.qi := by
  rw [trembleValue_eq]
  have h1 := mul_nonneg (mul_nonneg M.ν_pos.le (E.mem_unit (slack M K)).1)
    (sub_nonneg.2 (M.qL_spec.2 K.qe h.qe_nonneg))
  simp only at h1
  linarith [h.equation_9_83]

/-- The virtual cost of the inefficient type when the probability of the efficient type's contract
is `ν G(s)`. -/
noncomputable def trembleCost (s : ℝ) : ℝ :=
  M.θH + M.ν * E.G s / (1 - M.ν * E.G s) * M.Δθ

theorem weight_mem (s : ℝ) : 0 ≤ M.ν * E.G s ∧ M.ν * E.G s ≤ M.ν ∧ 0 < 1 - M.ν * E.G s := by
  have h := E.mem_unit s
  have h1 := mul_nonneg M.ν_pos.le h.1
  have h2 := mul_le_mul_of_nonneg_left h.2 M.ν_pos.le
  rw [mul_one] at h2
  exact ⟨h1, h2, by linarith [M.ν_lt]⟩

theorem reducedValue_eq (s q : ℝ) : reducedValue M E s q =
    (1 - M.ν * E.G s) * (M.S q - trembleCost M E s * q) +
      M.ν * E.G s * (M.S M.qL - M.θL * M.qL - s) := by
  have h := (weight_mem M E s).2.2.ne'
  have e : (1 - M.ν * E.G s) * trembleCost M E s =
      (1 - M.ν * E.G s) * M.θH + M.ν * E.G s * M.Δθ := by
    unfold trembleCost
    field_simp
  have e2 : (1 - M.ν * E.G s) * (M.S q - trembleCost M E s * q) =
      (1 - M.ν * E.G s) * M.S q - ((1 - M.ν * E.G s) * trembleCost M E s) * q := by ring
  rw [e2, e]
  unfold reducedValue mistakeLoss BasicModel.Δθ
  ring

/-- **An optimal contract exists** (Laffont-Martimort, p. 360), for every distribution of errors. -/
theorem proposition_9_8_exists :
    ∃ K, IsBest TrembleFeasible (trembleValue M E) K := by
  have hb := E.b_pos
  have hν := M.ν_pos
  have hqH := M.qH_spec.1
  have hcont : ContinuousOn (fun x : ℝ × ℝ => reducedValue M E x.1 x.2)
      (Set.Icc (-E.b) E.b ×ˢ Set.Icc 0 M.qH) := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => M.S x.2)
        (Set.Icc (-E.b) E.b ×ˢ Set.Icc 0 M.qH) :=
      M.surplus.cont.comp continuousOn_snd fun x hx => Set.mem_Ici.2 hx.2.1
    have h2 : Continuous fun x : ℝ × ℝ => E.G x.1 := E.cont.comp continuous_fst
    have h3 : Continuous fun x : ℝ × ℝ => M.θH * x.2 := by fun_prop
    have h4 : Continuous fun x : ℝ × ℝ => M.θL * x.2 := by fun_prop
    exact (h1.sub h3.continuousOn).add ((continuous_const.mul h2).continuousOn.mul
      ((continuousOn_const.sub (h1.sub h4.continuousOn)).sub continuousOn_fst))
  obtain ⟨⟨s, q⟩, hx, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨by linarith, by linarith⟩, le_rfl, hqH⟩ hcont
  have hq0 : 0 ≤ q := hx.2.1
  obtain ⟨hf, hv⟩ := trembleContract_facts M E (s := s) hq0
  refine ⟨_, hf, fun K hK => ?_⟩
  rw [hv]
  refine (trembleValue_le M E hK).trans ?_
  generalize slack M K = s'
  -- reduce the slack to `[-b, b]`
  have h1 : ∃ s'' ∈ Set.Icc (-E.b) E.b, reducedValue M E s' K.qi ≤ reducedValue M E s'' K.qi := by
    rcases le_total s' (-E.b) with h | h
    · refine ⟨-E.b, ⟨le_rfl, by linarith⟩, ?_⟩
      unfold reducedValue
      rw [E.below _ h, E.below _ le_rfl]
      simp
    · rcases le_total E.b s' with h2 | h2
      · refine ⟨E.b, ⟨by linarith, le_rfl⟩, ?_⟩
        unfold reducedValue
        rw [E.above _ h2, E.above _ le_rfl]
        linarith [mul_le_mul_of_nonneg_left h2 hν.le]
      · exact ⟨s', ⟨h, h2⟩, le_rfl⟩
  obtain ⟨s'', hs'', h2⟩ := h1
  refine h2.trans ?_
  -- reduce the output to `[0, qH]`
  rcases le_total K.qi M.qH with h3 | h3
  · exact hmax (show (s'', K.qi) ∈ _ from ⟨hs'', hK.qi_nonneg, h3⟩)
  · refine le_trans ?_ (hmax (show (s'', M.qH) ∈ _ from ⟨hs'', hqH, le_rfl⟩))
    have h4 := M.qH_spec.2 K.qi hK.qi_nonneg
    simp only at h4
    obtain ⟨w1, w2, w3⟩ := weight_mem M E s''
    have h5 := mul_le_mul_of_nonneg_left h4 w3.le
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 M.Δθ_pos.le) w1
    simp only [reducedValue, mistakeLoss]
    unfold BasicModel.Δθ at h6
    linarith

variable {M E}

/-- The slack of an optimal contract maximises `G(s) (D - s)`, and the output maximises the reduced
payoff. -/
theorem tremble_optimal {K : RentContract ℝ} (h : IsBest TrembleFeasible (trembleValue M E) K) :
    0 < E.G (slack M K) ∧ K.Ui = 0 ∧ K.qe = M.qL ∧
      (∀ s, E.G s * (mistakeLoss M K.qi - s) ≤
        E.G (slack M K) * (mistakeLoss M K.qi - slack M K)) ∧
      ∀ q, 0 ≤ q → reducedValue M E (slack M K) q ≤ reducedValue M E (slack M K) K.qi := by
  have hν := M.ν_pos
  have hb := E.b_pos
  have hle := trembleValue_le M E h.1
  have hD := mistakeLoss_nonneg M h.1.qi_nonneg
  have hall : ∀ s q, 0 ≤ q → reducedValue M E s q ≤ trembleValue M E K := by
    intro s q hq
    obtain ⟨h1, h2⟩ := trembleContract_facts M E (s := s) hq
    rw [← h2]
    exact h.2 _ h1
  have hs : ∀ s, E.G s * (mistakeLoss M K.qi - s) ≤
      E.G (slack M K) * (mistakeLoss M K.qi - slack M K) := by
    intro s
    have h1 := (hall s K.qi h.1.qi_nonneg).trans hle
    unfold reducedValue at h1
    refine le_of_mul_le_mul_left ?_ hν
    linarith
  have hG : 0 < E.G (slack M K) := by
    refine lt_of_le_of_ne (E.mem_unit _).1 fun h0 => ?_
    have h1 := hs (-E.b / 2)
    rw [← h0, zero_mul] at h1
    have h2 := mul_pos ((E.pos_iff (-E.b / 2)).2 (by linarith))
      (by linarith : 0 < mistakeLoss M K.qi - -E.b / 2)
    linarith
  have h1 := hall (slack M K) K.qi h.1.qi_nonneg
  rw [trembleValue_eq] at h1
  have h2 := mul_pos hν hG
  have h3 := M.qL_spec.2 _ h.1.qe_nonneg
  simp only at h3
  have h4 := mul_nonneg h2.le (sub_nonneg.2 h3)
  have h5 := h.1.equation_9_83
  refine ⟨hG, by linarith, ?_, hs, fun q hq => (hall _ q hq).trans hle⟩
  by_contra hne
  have h6 := (M.surplus.net M.θL).max_strict M.qL_spec h.1.qe_nonneg hne
  linarith [mul_pos h2 (sub_pos.2 h6)]

/-- **Proposition 9.8** (Laffont-Martimort, p. 360), the part that is true for every distribution of
errors. In every optimal contract of the program (P): the efficient type produces `q̲*`; the
constraint (9.83) binds; `q̄^BR` is the best output for the marginal cost `θH + ν G(ε̂)/(1 - ν
G(ε̂)) Δθ`, that is, **(9.84)** if it is positive; and it is below `q̄*`, strictly if `q̄* > 0`. The
slack satisfies `-ε̄ < ε̂ ≤ ε̄`. -/
theorem proposition_9_8 {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    K.qe = M.qL ∧ K.Ui = 0 ∧ K.Ue = M.Δθ * K.qi + slack M K ∧
      OutputMax (fun q => M.S q - trembleCost M E (slack M K) * q) K.qi ∧
      (0 < K.qi → M.S' K.qi = M.θH + M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) * M.Δθ) ∧
      K.qi ≤ M.qH ∧ (0 < M.qH → K.qi < M.qH) ∧ -E.b < slack M K ∧ slack M K ≤ E.b := by
  obtain ⟨hG, hUi, hqe, hs, hq⟩ := tremble_optimal h
  obtain ⟨-, -, w3⟩ := weight_mem M E (slack M K)
  have hcost : M.θH < trembleCost M E (slack M K) := by
    have : 0 < M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) * M.Δθ :=
      mul_pos (div_pos (mul_pos M.ν_pos hG) w3) M.Δθ_pos
    unfold trembleCost
    linarith
  have hmax : OutputMax (fun q => M.S q - trembleCost M E (slack M K) * q) K.qi := by
    refine ⟨h.1.qi_nonneg, fun q hq0 => ?_⟩
    have h1 := hq q hq0
    rw [reducedValue_eq, reducedValue_eq] at h1
    exact le_of_mul_le_mul_left (by linarith) w3
  refine ⟨hqe, hUi, by unfold slack; rw [hUi]; ring, hmax, fun h0 =>
    (M.surplus.output_iff_foc h0).1 hmax, M.surplus.output_anti hcost.le M.qH_spec hmax,
    fun h0 => M.surplus.output_strictAnti hcost M.qH_spec hmax h0, (E.pos_iff _).1 hG, ?_⟩
  by_contra hc
  push Not at hc
  have h1 := hs E.b
  rw [E.above _ le_rfl, E.above _ hc.le] at h1
  linarith

/-- **(9.85), corrected** (Laffont-Martimort, p. 360). If the slack is interior,
`S(q̲*) - θL q̲* - (S(q̄) - θL q̄) = ε̂ + G(ε̂)/g(ε̂)`. The draft multiplies the last term by the
left-hand side. -/
theorem equation_9_85 {K : RentContract ℝ} (h : IsBest TrembleFeasible (trembleValue M E) K)
    (hi : slack M K < E.b) :
    M.S M.qL - M.θL * M.qL - (M.S K.qi - M.θL * K.qi) =
      slack M K + E.G (slack M K) / E.g (slack M K) := by
  obtain ⟨hG, -, -, hs, -⟩ := tremble_optimal h
  have h0 := (E.pos_iff _).1 hG
  have hd := (E.deriv _ h0 hi).mul ((hasDerivAt_id' (slack M K)).const_sub (mistakeLoss M K.qi))
  have hmax : IsLocalMax (E.G * fun s => mistakeLoss M K.qi - s) (slack M K) :=
    Filter.Eventually.of_forall hs
  have h1 := hmax.hasDerivAt_eq_zero hd
  have hg := E.dens_pos _ h0 hi
  change mistakeLoss M K.qi = _
  have h2 : E.G (slack M K) / E.g (slack M K) = mistakeLoss M K.qi - slack M K := by
    rw [div_eq_iff hg.ne']
    linarith
  linarith

/-- **An interior slack.** If `D(q̄) ≤ x + G(x)/g(x)` for some error `x < ε̄`, where `D(q̄)` is the
left-hand side of (9.85), then `ε̂ ≤ x < ε̄`, and (9.85) holds. This is so when `G/g` is unbounded
near `ε̄`. -/
theorem claim_9_trembling_interior {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) {x : ℝ} (h1 : -E.b < x) (h2 : x < E.b)
    (hx : mistakeLoss M K.qi ≤ x + E.G x / E.g x) : slack M K ≤ x := by
  obtain ⟨-, -, -, hs, -⟩ := tremble_optimal h
  have hle : slack M K ≤ E.b := (proposition_9_8 h).2.2.2.2.2.2.2.2
  by_contra hc
  push Not at hc
  have hanti : StrictAntiOn (fun s => E.G s * (mistakeLoss M K.qi - s)) (Set.Icc x E.b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by have := E.cont; fun_prop) fun y hy => ?_
    rw [interior_Icc] at hy
    have hy1 : -E.b < y := h1.trans hy.1
    have hd := (E.deriv y hy1 hy.2).mul ((hasDerivAt_id' y).const_sub (mistakeLoss M K.qi))
    have hg := E.dens_pos y hy1 hy.2
    have he : HasDerivAt (fun s => E.G s * (mistakeLoss M K.qi - s))
        (E.g y * (mistakeLoss M K.qi - y) + E.G y * -1) y := hd
    rw [he.deriv]
    have h3 : mistakeLoss M K.qi < y + E.G y / E.g y := by
      linarith [E.hazard x y h1 hy.1.le hy.2, hy.1]
    have h4 := mul_lt_mul_of_pos_left h3 hg
    have h5 : E.g y * (E.G y / E.g y) = E.G y := mul_div_cancel₀ _ hg.ne'
    linarith
  have := hanti ⟨le_rfl, h2.le⟩ ⟨hc.le, hle⟩ hc
  exact absurd (hs x) this.not_ge

/-- **The corner.** If `x + G(x)/g(x) < D(q̄)` for every error `x < ε̄`, then `ε̂ = ε̄`: the
principal pays so much that the efficient type never makes a mistake. And conversely. -/
theorem claim_9_trembling_corner {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    slack M K = E.b ↔ ∀ x, -E.b < x → x < E.b → x + E.G x / E.g x < mistakeLoss M K.qi := by
  obtain ⟨-, -, -, -, -, -, -, h0, hle⟩ := proposition_9_8 h
  constructor
  · intro he x h1 h2
    by_contra hc
    have := claim_9_trembling_interior h h1 h2 (not_lt.1 hc)
    linarith
  · intro hx
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have h1 := equation_9_85 h hlt
    have h2 := hx _ h0 hlt
    unfold mistakeLoss at h2
    linarith

/-- **The sign of the slack** (Laffont-Martimort, p. 360). The slack is positive iff the left-hand
side of (9.85) exceeds `G(0)/g(0)`. The book says that it is necessarily positive;
`proposition_9_8_printed_false` is a counterexample. -/
theorem claim_9_slack_sign {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    0 < slack M K ↔ E.G 0 / E.g 0 < mistakeLoss M K.qi := by
  have hb := E.b_pos
  have h0 := (proposition_9_8 h).2.2.2.2.2.2.2.1
  constructor
  · intro hs
    by_contra hc
    have := claim_9_trembling_interior h (x := 0) (by linarith) hb (by linarith)
    linarith
  · intro hD
    by_contra hc
    push Not at hc
    have h1 := equation_9_85 h (by linarith)
    have h2 := E.hazard _ 0 h0 hc hb
    unfold mistakeLoss at hD
    linarith

/-- **The distortion compared with Chapter 2** (Laffont-Martimort, p. 360): `q̄^BR ≥ q̄^SB`. For a
positive `q̄^BR` the inequality is strict iff `G(ε̂) < 1`, iff `ε̂ < ε̄`. The book asserts `G(ε̂) <
1` without conditions. -/
theorem claim_9_trembling_distortion {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    M.qSB ≤ K.qi ∧ (0 < K.qi → (M.qSB < K.qi ↔ E.G (slack M K) < 1)) ∧
      (E.G (slack M K) < 1 ↔ slack M K < E.b) := by
  obtain ⟨-, -, -, hmax, -⟩ := proposition_9_8 h
  obtain ⟨-, w2, w3⟩ := weight_mem M E (slack M K)
  have hν' := M.one_sub_ν_pos
  have hc : trembleCost M E (slack M K) ≤ M.cV := by
    unfold trembleCost BasicModel.cV
    have : M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) ≤ M.ν / (1 - M.ν) :=
      div_le_div₀ M.ν_pos.le w2 hν' (by linarith)
    linarith [mul_le_mul_of_nonneg_right this M.Δθ_pos.le]
  refine ⟨M.surplus.output_anti hc hmax M.qSB_spec, fun h0 => ⟨fun hlt => ?_, fun hlt => ?_⟩,
    E.lt_one_iff _⟩
  · refine lt_of_le_of_ne (E.mem_unit _).2 fun h1 => ?_
    have : trembleCost M E (slack M K) = M.cV := by
      unfold trembleCost BasicModel.cV; rw [h1, mul_one]
    rw [this] at hmax
    exact hlt.ne ((M.surplus.net M.cV).max_unique M.qSB_spec hmax)
  · have h2 : M.ν * E.G (slack M K) < M.ν := mul_lt_of_lt_one_right M.ν_pos hlt
    have h3 : trembleCost M E (slack M K) < M.cV := by
      unfold trembleCost BasicModel.cV
      have : M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) < M.ν / (1 - M.ν) :=
        div_lt_div₀ h2 (by linarith) M.ν_pos.le hν'
      linarith [mul_lt_mul_of_pos_right this M.Δθ_pos]
    exact M.surplus.output_strictAnti h3 hmax M.qSB_spec h0

/-- **The inefficient type makes no mistake** (Laffont-Martimort, p. 359), if errors are small, in
the sense `2 ε̄ ≤ Δθ (q̲* - q̄*)`: for every error in `[-ε̄, ε̄]` he takes his own contract. -/
theorem claim_9_inefficient_no_error {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) (hb : 2 * E.b ≤ M.Δθ * (M.qL - M.qH))
    {ε : ℝ} (hε : ε ≤ E.b) : K.Ui ≥ K.Ue - M.Δθ * K.qe + ε := by
  obtain ⟨h1, h2, h3, -, -, h4, -, -, h5⟩ := proposition_9_8 h
  rw [h1, h2, h3]
  linarith [mul_le_mul_of_nonneg_left h4 M.Δθ_pos.le]

/-- **Footnote 25** (Laffont-Martimort, p. 360): if `ε̄ < Δθ q̄^SB`, the efficient type's
participation constraint, which the program omits, holds strictly at every optimal contract. -/
theorem footnote_9_25 {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) (hb : E.b < M.Δθ * M.qSB) :
    0 < E.G (slack M K) * K.Ue + (1 - E.G (slack M K)) * (K.Ui + M.Δθ * K.qi) := by
  obtain ⟨-, h2, h3, -, -, -, -, h5, -⟩ := proposition_9_8 h
  have h6 := mul_le_mul_of_nonneg_left (claim_9_trembling_distortion h).1 M.Δθ_pos.le
  have hG := E.mem_unit (slack M K)
  have h7 : -E.b ≤ E.G (slack M K) * slack M K := by
    have h8 := mul_le_mul_of_nonneg_left h5.le hG.1
    have h9 := mul_le_mul_of_nonneg_right hG.2 E.b_pos.le
    linarith
  have e : E.G (slack M K) * K.Ue + (1 - E.G (slack M K)) * (K.Ui + M.Δθ * K.qi) =
      M.Δθ * K.qi + E.G (slack M K) * slack M K := by rw [h2, h3]; ring
  rw [e]
  linarith

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Trembling-hand behaviour with uniform errors (Section 9.8.1)

Laffont and Martimort, pp. 359-360. For uniform errors on `[-b, b]` the slack has a closed form. It
shows which parts of the printed Proposition 9.8 need further conditions.

* `uniformError`: the uniform law satisfies all assumptions of the section.
* `claim_9_uniform_slack`: `ε̂ = min b ((D - b)/2)`, where `D` is the left-hand side of (9.85).
* `proposition_9_8_printed_false`: large errors; the slack is negative, and (9.85) as printed fails.
* `claim_9_trembling_printed_false`: small errors; `G(ε̂) = 1` and `q̄^BR = q̄^SB`, so that mistakes
  do not reduce the distortion.
* `proposition_9_8_instance`: a case in which all inequalities of the text hold.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- The uniform distribution on `[-b, b]`. -/
noncomputable def uniformError (b : ℝ) (hb : 0 < b) : ErrorLaw where
  G := fun x => max 0 (min 1 ((x + b) / (2 * b)))
  g := fun _ => 1 / (2 * b)
  b := b
  b_pos := hb
  cont := by fun_prop
  below := fun x hx => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  above := fun x hx => by
    have : 1 ≤ (x + b) / (2 * b) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [min_eq_left this]
    exact max_eq_right zero_le_one
  deriv := fun x h1 h2 => by
    have hd : HasDerivAt (fun x => (x + b) / (2 * b)) (1 / (2 * b)) x :=
      ((hasDerivAt_id' x).add_const b).div_const (2 * b)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    have h3 : (y + b) / (2 * b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hy.2]
    have h4 : 0 ≤ (y + b) / (2 * b) := div_nonneg (by linarith [hy.1]) (by linarith)
    rw [min_eq_right h3, max_eq_right h4]
  dens_pos := fun _ _ _ => by positivity
  hazard := fun x y _ hxy _ => by
    have h2 : (x + b) / (2 * b) ≤ (y + b) / (2 * b) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact div_le_div_of_nonneg_right (max_le_max le_rfl (min_le_min le_rfl h2)) (by positivity)

/-- `G/g = x + b`, which is strictly increasing. -/
theorem uniformError_hazard {b : ℝ} (hb : 0 < b) {x : ℝ} (h1 : -b ≤ x) (h2 : x ≤ b) :
    (uniformError b hb).G x = (x + b) / (2 * b) ∧
      (uniformError b hb).G x / (uniformError b hb).g x = x + b := by
  have h3 : (x + b) / (2 * b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 : 0 ≤ (x + b) / (2 * b) := div_nonneg (by linarith) (by linarith)
  have h5 : (uniformError b hb).G x = (x + b) / (2 * b) := by
    change max 0 (min 1 ((x + b) / (2 * b))) = _
    rw [min_eq_right h3, max_eq_right h4]
  refine ⟨h5, ?_⟩
  rw [h5]
  change (x + b) / (2 * b) / (1 / (2 * b)) = x + b
  field_simp

/-- **The slack for uniform errors**: `ε̂ = min b ((D - b)/2)`, where `D` is the left-hand side of
(9.85). So `ε̂ > 0` iff `D > b`, and `G(ε̂) < 1` iff `D < 3 b`: the claims of p. 360 hold only for
errors of an intermediate size, `D/3 < b < D`. -/
theorem claim_9_uniform_slack {M : BasicModel} {b : ℝ} (hb : 0 < b) {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M (uniformError b hb)) K) :
    slack M K = min b ((mistakeLoss M K.qi - b) / 2) ∧
      (0 < slack M K ↔ b < mistakeLoss M K.qi) ∧
      ((uniformError b hb).G (slack M K) < 1 ↔ mistakeLoss M K.qi < 3 * b) := by
  obtain ⟨-, -, -, -, -, -, -, h0, hle⟩ := proposition_9_8 h
  change -b < slack M K at h0
  change slack M K ≤ b at hle
  have e : slack M K = min b ((mistakeLoss M K.qi - b) / 2) := by
    rcases hle.eq_or_lt with h1 | h1
    · have h2 := (claim_9_trembling_corner h).1 h1
      have h3 : 3 * b ≤ mistakeLoss M K.qi := by
        by_contra hc
        push Not at hc
        obtain ⟨x, hx1, hx2⟩ := exists_between
          (max_lt (by linarith : -b < b) (by linarith : (mistakeLoss M K.qi - b) / 2 < b))
        have hx3 := (le_max_left _ _).trans_lt hx1
        have hx4 := (le_max_right _ _).trans_lt hx1
        have h4 := h2 x hx3 hx2
        rw [(uniformError_hazard hb hx3.le hx2.le).2] at h4
        linarith
      rw [h1, min_eq_left (by linarith)]
    · have h2 := equation_9_85 h h1
      rw [(uniformError_hazard hb h0.le h1.le).2] at h2
      have h3 : mistakeLoss M K.qi = slack M K + (slack M K + b) := h2
      rw [min_eq_right (by linarith)]
      linarith
  refine ⟨e, ?_, ?_⟩
  · rw [e, lt_min_iff]
    constructor
    · rintro ⟨-, h1⟩; linarith
    · intro h1; exact ⟨hb, by linarith⟩
  · rw [(uniformError b hb).lt_one_iff]
    change slack M K < b ↔ _
    rw [e, min_lt_iff]
    constructor
    · rintro (h1 | h1) <;> linarith
    · intro h1; right; linarith

/-- The model with `S(q) = 2√q`, costs 1 and 2 and `ν = 1/2`: the left-hand side of (9.85) is
between `1/4` and `4/9` at every optimal contract, for every distribution of errors. -/
theorem sqrtTremble_bounds {E : ErrorLaw} {K : RentContract ℝ}
    (h : IsBest TrembleFeasible
      (trembleValue (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) E) K) :
    1 / 4 < mistakeLoss (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) K.qi ∧
      mistakeLoss (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) K.qi ≤ 4 / 9 ∧
      1 / 9 ≤ K.qi ∧ (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)).qSB = 1 / 9 := by
  set M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num) with hM
  have out : ∀ c : ℝ, 0 < c → output M.S c = 1 / c ^ 2 := fun c hc =>
    M.surplus.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have eL : M.qL = 1 := (out 1 one_pos).trans (by norm_num)
  have eH : M.qH = 1 / 4 := (out 2 two_pos).trans (by norm_num)
  have ecV : M.cV = 3 := by
    change (2 : ℝ) + 1 / 2 / (1 - 1 / 2) * (2 - 1) = 3
    norm_num
  have eSB : M.qSB = 1 / 9 := by
    have : M.qSB = output M.S M.cV := rfl
    rw [this, ecV, out 3 (by norm_num)]
    norm_num
  have hu : K.qi < 1 / 4 := by
    rw [← eH]; exact (proposition_9_8 h).2.2.2.2.2.2.1 (by rw [eH]; norm_num)
  have hl : 1 / 9 ≤ K.qi := by rw [← eSB]; exact (claim_9_trembling_distortion h).1
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ K.qi)
  have hs0 := Real.sqrt_nonneg K.qi
  have e : mistakeLoss M K.qi = (1 - √K.qi) ^ 2 := by
    unfold mistakeLoss
    rw [eL]
    change 2 * √1 - 1 * 1 - (2 * √K.qi - 1 * K.qi) = _
    rw [Real.sqrt_one]
    linarith
  have h1 : √K.qi < 1 / 2 := by nlinarith
  have h2 : 1 / 3 ≤ √K.qi := by nlinarith
  rw [e]
  refine ⟨by nlinarith, by nlinarith, hl, eSB⟩

/-- **Proposition 9.8 as printed is false** (Laffont-Martimort, p. 360): the slack need not be
positive, and (9.85) as printed is wrong. With `S(q) = 2√q`, costs 1 and 2, `ν = 1/2` and uniform
errors on `[-1, 1]`, at every optimal contract, and there is one, the slack is negative although it
is interior, and the printed equation `D = ε̂ + D G(ε̂)/g(ε̂)` fails. -/
theorem proposition_9_8_printed_false :
    let M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let E := uniformError 1 one_pos
    (∃ K, IsBest TrembleFeasible (trembleValue M E) K) ∧
      ∀ K, IsBest TrembleFeasible (trembleValue M E) K →
        slack M K < 0 ∧ E.G (slack M K) < 1 ∧
          mistakeLoss M K.qi ≠
            slack M K + mistakeLoss M K.qi * (E.G (slack M K) / E.g (slack M K)) := by
  intro M E
  refine ⟨proposition_9_8_exists M E, fun K h => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := sqrtTremble_bounds h
  obtain ⟨e, -, h3⟩ := claim_9_uniform_slack one_pos h
  rw [min_eq_right (by linarith)] at e
  have hG : E.G (slack M K) / E.g (slack M K) = slack M K + 1 :=
    (uniformError_hazard one_pos (by linarith) (by linarith)).2
  refine ⟨by linarith, h3.2 (by linarith), fun hc => ?_⟩
  rw [hG, e] at hc
  have h4 : mistakeLoss M K.qi ^ 2 = 1 := by linarith
  nlinarith

/-- **Mistakes need not reduce the distortion** (Laffont-Martimort, p. 360, which states `G(ε̂) < 1`
and `q̄^BR > q̄^SB`). In the same model with uniform errors on `[-1/12, 1/12]` every optimal
contract has `ε̂ = ε̄`, `G(ε̂) = 1` and `q̄^BR = q̄^SB`: the principal pays the efficient type
enough to exclude mistakes. -/
theorem claim_9_trembling_printed_false :
    let M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let E := uniformError (1 / 12) (by norm_num)
    (∃ K, IsBest TrembleFeasible (trembleValue M E) K) ∧
      ∀ K, IsBest TrembleFeasible (trembleValue M E) K →
        slack M K = E.b ∧ E.G (slack M K) = 1 ∧ K.qi = M.qSB := by
  intro M E
  refine ⟨proposition_9_8_exists M E, fun K h => ?_⟩
  obtain ⟨h1, h2, h5, h6⟩ := sqrtTremble_bounds h
  obtain ⟨e, -, h3⟩ := claim_9_uniform_slack (by norm_num) h
  rw [min_eq_left (by linarith)] at e
  have hG : ¬E.G (slack M K) < 1 := fun hc => by linarith [h3.1 hc]
  have hq := claim_9_trembling_distortion h
  refine ⟨e, le_antisymm (E.mem_unit _).2 (not_lt.1 hG), ?_⟩
  by_contra hne
  exact hG ((hq.2.1 (by linarith)).1 (lt_of_le_of_ne hq.1 (Ne.symm hne)))

/-- **A case in which the text is right.** In the same model with uniform errors on `[-1/5, 1/5]`
every optimal contract has `0 < ε̂ < ε̄`, `G(ε̂) < 1` and `q̄^SB < q̄^BR < q̄*`. -/
theorem proposition_9_8_instance :
    let M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let E := uniformError (1 / 5) (by norm_num)
    (∃ K, IsBest TrembleFeasible (trembleValue M E) K) ∧
      ∀ K, IsBest TrembleFeasible (trembleValue M E) K →
        0 < slack M K ∧ slack M K < E.b ∧ E.G (slack M K) < 1 ∧ M.qSB < K.qi ∧ K.qi < M.qH := by
  intro M E
  refine ⟨proposition_9_8_exists M E, fun K h => ?_⟩
  obtain ⟨h1, h2, h5, h6⟩ := sqrtTremble_bounds h
  obtain ⟨-, e, h3⟩ := claim_9_uniform_slack (by norm_num) h
  have hG := h3.2 (by linarith)
  have hq := claim_9_trembling_distortion h
  have h7 := (hq.2.1 (by linarith)).2 hG
  have h8 := proposition_9_8 h
  refine ⟨e.2 (by linarith), (E.lt_one_iff _).1 hG, hG, h7, h8.2.2.2.2.2.2.1 ?_⟩
  exact (by linarith : 0 < K.qi).trans_le h8.2.2.2.2.2.1

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Satisficing behaviour (Section 9.8.2)

Laffont and Martimort, p. 361. The agent looks only at the contracts next to his current one, and
moves if one of them is better. The section has three types; the results below hold for any finite
number.

* `OrderedMenu`: a menu ordered by output, incentive compatible for all types, (9.86)-(9.91), with
  the Spence-Mirrlees property.
* `OrderedMenu.claim_9_single_peaked`: payoffs increase towards the agent's own contract.
* `OrderedMenu.claim_9_satisficing`: from any starting point the agent reaches the best payoff in
  the menu.
* `claim_9_tatonnement_linear`: the computation of the text for linear costs and three types.
* `claim_9_satisficing_stuck`: without the Spence-Mirrlees property the agent can get stuck.
-/

namespace Incentives.LimitsExtensions

/-- **An ordered menu**, (9.86)-(9.91) (Laffont-Martimort, p. 361): the contracts `(t k, q k)` and
the types `k` with the cost functions `C k`, for `k = 0, …, N`; larger `k` means less efficient and
a lower output. `spence_mirrlees` says that less efficient types have larger marginal costs. -/
structure OrderedMenu where
  /-- The index of the last type. -/
  N : ℕ
  /-- The transfers. -/
  t : ℕ → ℝ
  /-- The outputs. -/
  q : ℕ → ℝ
  /-- The cost functions. -/
  C : ℕ → ℝ → ℝ
  q_nonneg : ∀ k, k ≤ N → 0 ≤ q k
  ordered : ∀ i j, i < j → j ≤ N → q j < q i
  incentive : ∀ i k, i ≤ N → k ≤ N → t i - C i (q i) ≥ t k - C i (q k)
  spence_mirrlees : ∀ i j, i < j → j ≤ N → ∀ x y, 0 ≤ x → x < y → C i y - C i x < C j y - C j x

/-- One step of the search with the payoffs `U` over the contracts `0, …, N`: from `x` the agent
moves to a contract `y` next to it if it is strictly better. -/
def LocalMove (N : ℕ) (U : ℕ → ℝ) (x y : ℕ) : Prop :=
  (y = x + 1 ∨ x = y + 1) ∧ y ≤ N ∧ U x < U y

/-- A path of the search: at every date the agent moves to a better contract next to the current
one, or stays if there is none. The menu does not change during the search (footnote 26). -/
def SearchPath (N : ℕ) (U : ℕ → ℝ) (x : ℕ → ℕ) : Prop :=
  x 0 ≤ N ∧ ∀ n, LocalMove N U (x n) (x (n + 1)) ∨
    (x (n + 1) = x n ∧ ∀ y, ¬LocalMove N U (x n) y)

namespace OrderedMenu

variable (M : OrderedMenu)

/-- The payoff of the type `j` from the contract `k`. -/
def payoff (j k : ℕ) : ℝ := M.t k - M.C j (M.q k)

/-- **Payoffs increase towards the own contract** (Laffont-Martimort, p. 361): "he will move in the
right direction". The payoff of the type `j` increases strictly with each step towards `j`, except
possibly for the last one, where it does not decrease. -/
theorem claim_9_single_peaked {j k : ℕ} (hj : j ≤ M.N) :
    (k + 1 < j → M.payoff j k < M.payoff j (k + 1)) ∧
      (k + 1 = j → M.payoff j k ≤ M.payoff j (k + 1)) ∧
      (j < k → k + 1 ≤ M.N → M.payoff j (k + 1) < M.payoff j k) ∧
      (j = k → k + 1 ≤ M.N → M.payoff j (k + 1) ≤ M.payoff j k) := by
  unfold payoff
  refine ⟨fun h => ?_, fun h => ?_, fun h hN => ?_, fun h hN => ?_⟩
  · have h1 := M.incentive (k + 1) k (by omega) (by omega)
    have h2 := M.spence_mirrlees (k + 1) j h hj _ _ (M.q_nonneg (k + 1) (by omega))
      (M.ordered k (k + 1) (by omega) (by omega))
    linarith
  · subst h
    exact M.incentive (k + 1) k hj (by omega)
  · have h1 := M.incentive k (k + 1) (by omega) hN
    have h2 := M.spence_mirrlees j k h (by omega) _ _ (M.q_nonneg (k + 1) hN)
      (M.ordered k (k + 1) (by omega) hN)
    linarith
  · subst h
    exact M.incentive j (j + 1) hj hN

/-- **Satisficing agents reach the optimum** (Laffont-Martimort, p. 361). Whatever the initial
contract, after at most `N` steps the agent of type `j` has the best payoff in the menu, that of his
own contract. -/
theorem claim_9_satisficing {j : ℕ} (hj : j ≤ M.N) {x : ℕ → ℕ}
    (hx : SearchPath M.N (M.payoff j) x) {n : ℕ} (hn : M.N ≤ n) :
    M.payoff j (x n) = M.payoff j j ∧ ∀ k, k ≤ M.N → M.payoff j k ≤ M.payoff j (x n) := by
  have hbest : ∀ k, k ≤ M.N → M.payoff j k ≤ M.payoff j j := fun k hk => M.incentive j k hj hk
  have key : ∀ n, x n ≤ M.N ∧ (M.payoff j (x n) = M.payoff j j ∨
      ((x n ≤ j ∧ j - x n + n ≤ M.N) ∨ (j ≤ x n ∧ x n - j + n ≤ M.N))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx.1, Or.inr ?_⟩
      have := hx.1
      omega
    | succ n ih =>
      obtain ⟨hN, ih⟩ := ih
      have hN' : x (n + 1) ≤ M.N := by
        rcases hx.2 n with h | h
        · exact h.2.1
        · rw [h.1]; exact hN
      refine ⟨hN', ?_⟩
      by_cases hmax : M.payoff j (x n) = M.payoff j j
      · left
        rcases hx.2 n with h | h
        · have := hbest _ hN'
          have := h.2.2
          linarith
        · rw [h.1]; exact hmax
      · have ih := ih.resolve_left hmax
        have hne : x n ≠ j := fun h => hmax (by rw [h])
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hs := M.claim_9_single_peaked (k := x n) hj
          rcases hx.2 n with h | h
          · rcases h.1 with h1 | h1
            · right; omega
            · have h2 := (M.claim_9_single_peaked (k := x (n + 1)) hj).1 (by omega)
              rw [← h1] at h2
              exact absurd h.2.2 h2.not_gt
          · left
            have h1 : ¬M.payoff j (x n) < M.payoff j (x n + 1) := fun h2 =>
              h.2 (x n + 1) ⟨Or.inl rfl, by omega, h2⟩
            have h3 : x n + 1 = j := by
              by_contra h4
              exact h1 (hs.1 (by omega))
            rw [h3] at h1
            rw [h.1]
            exact le_antisymm (hbest _ hN) (not_lt.1 h1)
        · obtain ⟨m, hm⟩ : ∃ m, x n = m + 1 := ⟨x n - 1, by omega⟩
          have hs := M.claim_9_single_peaked (k := m) hj
          rcases hx.2 n with h | h
          · rcases h.1 with h1 | h1
            · have h2 := (M.claim_9_single_peaked (k := x n) hj).2.2.1 hgt (by omega)
              rw [← h1] at h2
              exact absurd h.2.2 h2.not_gt
            · right; omega
          · left
            have h1 : ¬M.payoff j (x n) < M.payoff j m := fun h2 =>
              h.2 m ⟨Or.inr hm, by omega, h2⟩
            have h3 : m = j := by
              by_contra h4
              refine h1 ?_
              rw [hm]
              exact hs.2.2.1 (by omega) (by omega)
            rw [h3] at h1
            rw [h.1]
            exact le_antisymm (hbest _ hN) (not_lt.1 h1)
  have h := key n
  have h1 : M.payoff j (x n) = M.payoff j j := by
    rcases h.2 with h2 | h2
    · exact h2
    · have : x n = j := by omega
      rw [this]
  exact ⟨h1, fun k hk => by rw [h1]; exact hbest k hk⟩

/-- An instance: three types with the costs `(k + 1) q`, the outputs `3 - k` and transfers for which
every less efficient neighbour's contract leaves the more efficient type indifferent. -/
noncomputable def satisficingMenu : OrderedMenu where
  N := 2
  t := fun k => if k = 0 then 6 else if k = 1 then 5 else 3
  q := fun k => 3 - k
  C := fun k x => (k + 1) * x
  q_nonneg := fun k hk => by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  ordered := fun i j h _ => by
    have : (i : ℝ) < j := by exact_mod_cast h
    linarith
  incentive := fun i k hi hk => by interval_cases i <;> interval_cases k <;> norm_num
  spence_mirrlees := fun i j h _ x y _ hxy => by
    have : (i : ℝ) < j := by exact_mod_cast h
    nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 hxy)]

end OrderedMenu

/-- **The computation for linear costs** (Laffont-Martimort, p. 361), with the types `θ₁, θ₂ < θ₃`,
where `Δθ = θ₃ - θ₂`. The type `θ₃` weakly prefers the middle contract to the first one iff
`t₂ - θ₂ q₂ ≥ t₁ - θ₂ q₁ + Δθ (q₂ - q₁)`; this follows from `q₂ ≤ q₁` and the incentive
constraint of the type `θ₂`; and he prefers his own contract to the middle one by his own
constraint. -/
theorem claim_9_tatonnement_linear {θ2 θ3 t1 t2 t3 q1 q2 q3 : ℝ} (hθ : θ2 < θ3) (hq : q2 ≤ q1)
    (h2 : t2 - θ2 * q2 ≥ t1 - θ2 * q1) (h3 : t3 - θ3 * q3 ≥ t2 - θ3 * q2) :
    (t2 - θ3 * q2 ≥ t1 - θ3 * q1 ↔ t2 - θ2 * q2 ≥ t1 - θ2 * q1 + (θ3 - θ2) * (q2 - q1)) ∧
      t3 - θ3 * q3 ≥ t2 - θ3 * q2 ∧ t2 - θ3 * q2 ≥ t1 - θ3 * q1 := by
  have h := mul_nonneg (sub_pos.2 hθ).le (sub_nonneg.2 hq)
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, h3, by linarith⟩

/-- **Without the Spence-Mirrlees property the agent may get stuck** (Laffont-Martimort, p. 361).
The outputs are `2, 1, 0`, the transfers `5, 1, 0`, and the costs `q`, `max (q/2) (9q/2 - 4)` and `3
q`. All incentive constraints hold; but the least efficient type, starting from the first contract,
finds the middle contract worse and never reaches his own contract, which is the best one for him.
-/
theorem claim_9_satisficing_stuck :
    let t : ℕ → ℝ := fun k => if k = 0 then 5 else if k = 1 then 1 else 0
    let q : ℕ → ℝ := fun k => if k = 0 then 2 else if k = 1 then 1 else 0
    let C : ℕ → ℝ → ℝ := fun k x =>
      if k = 0 then x else if k = 1 then max (x / 2) (9 * x / 2 - 4) else 3 * x
    (∀ i k, i ≤ 2 → k ≤ 2 → t i - C i (q i) ≥ t k - C i (q k)) ∧
      SearchPath 2 (fun k => t k - C 2 (q k)) (fun _ => 0) ∧
      t 0 - C 2 (q 0) < t 2 - C 2 (q 2) := by
  intro t q C
  refine ⟨fun i k hi hk => ?_, ⟨by norm_num, fun n => Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
  · interval_cases i <;> interval_cases k <;> norm_num [t, q, C]
  · rintro y ⟨h1, h2, h3⟩
    have h1 : y = 0 + 1 ∨ 0 = y + 1 := h1
    have hy : y = 1 := by omega
    subst hy
    norm_num [t, q, C] at h3
  · norm_num [t, q, C]

end Incentives.LimitsExtensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Endogenous information structures (Section 9.9)

Laffont and Martimort, pp. 362-363. The agent does not know his type when he accepts the contract;
he can then learn it at the cost `c`. A contract is a set of options `(t, q)`: this includes menus
with two options and nonlinear schedules.

* `LearningPlan`, `LearningContract`: the agent's plan and the principal's problem.
* `equation_9_92`: when it is efficient to learn; `claim_9_information_value`: this is so for small
  positive costs.
* `claim_9_residual_schedule`: under `t(q) = S(q) - T` the agent learns iff (9.92) holds.
* `claim_9_information_gathering`: such a schedule is optimal among all contracts, with the fees of
  p. 363.
* `claim_9_information_optimal`: what every optimal contract does.

The survey of the literature on p. 363 is not formalised.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- The agent's plan (Figure 9.7, p. 362): whether to learn the type, and an option `(t, q)` for
each type. -/
structure LearningPlan where
  /-- Whether the agent learns his type. -/
  learn : Bool
  /-- The option of the type `θL`. -/
  optL : ℝ × ℝ
  /-- The option of the type `θH`. -/
  optH : ℝ × ℝ

/-- A contract is a set of options, with the plan that the agent follows. -/
structure LearningContract where
  /-- The options. -/
  options : Set (ℝ × ℝ)
  /-- The plan. -/
  plan : LearningPlan

/-- A plan is available if it uses options of the contract, the same for both types when the agent
does not learn his type. -/
def LearningPlan.Available (A : Set (ℝ × ℝ)) (P : LearningPlan) : Prop :=
  P.optL ∈ A ∧ P.optH ∈ A ∧ (P.learn = false → P.optL = P.optH)

variable (M : BasicModel) (c : ℝ)

/-- The agent's expected payoff before he learns anything. -/
def learnerPayoff (P : LearningPlan) : ℝ :=
  M.ν * (P.optL.1 - M.θL * P.optL.2) + (1 - M.ν) * (P.optH.1 - M.θH * P.optH.2) -
    if P.learn then c else 0

/-- The principal's expected payoff. -/
def learningValue (K : LearningContract) : ℝ :=
  M.ν * (M.S K.plan.optL.2 - K.plan.optL.1) + (1 - M.ν) * (M.S K.plan.optH.2 - K.plan.optH.1)

/-- The principal's problem: outputs are nonnegative, the plan is the best available one, and the
agent accepts the contract before he can learn his type. -/
structure LearningFeasible (K : LearningContract) : Prop where
  nonneg : ∀ x ∈ K.options, 0 ≤ x.2
  available : K.plan.Available K.options
  best : ∀ P : LearningPlan, P.Available K.options →
    learnerPayoff M c P ≤ learnerPayoff M c K.plan
  accept : 0 ≤ learnerPayoff M c K.plan

/-- The mean cost `E(θ) = ν θL + (1 - ν) θH`. -/
def meanCost : ℝ := M.ν * M.θL + (1 - M.ν) * M.θH

/-- The output `q̃` that is best without information. -/
noncomputable def qMean : ℝ := output M.S (meanCost M)

/-- The expected first-best surplus with information, before its cost. -/
noncomputable def informedSurplus : ℝ :=
  M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH)

/-- The best surplus without information. -/
noncomputable def uninformedSurplus : ℝ := M.S (qMean M) - meanCost M * qMean M

/-- The total surplus of a plan. -/
noncomputable def planSurplus (P : LearningPlan) : ℝ :=
  M.ν * (M.S P.optL.2 - M.θL * P.optL.2) + (1 - M.ν) * (M.S P.optH.2 - M.θH * P.optH.2) -
    if P.learn then c else 0

theorem meanCost_mem : M.θL < meanCost M ∧ meanCost M < M.θH := by
  have h1 := mul_pos M.ν_pos M.Δθ_pos
  have h2 := mul_pos M.one_sub_ν_pos M.Δθ_pos
  unfold BasicModel.Δθ at h1 h2
  unfold meanCost
  constructor <;> linarith

theorem qMean_spec : OutputMax (fun x => M.S x - meanCost M * x) (qMean M) :=
  M.surplus.output_spec (M.attain_of_le (meanCost_mem M).1.le)

/-- `S'(q̃) = E(θ)` characterises a positive `q̃` (Laffont-Martimort, p. 363). -/
theorem claim_9_uninformed_output {q : ℝ} (hq : 0 < q) :
    q = qMean M ↔ M.S' q = meanCost M := by
  rw [← M.surplus.output_iff_foc hq]
  constructor
  · rintro rfl; exact qMean_spec M
  · intro h; exact (M.surplus.output_eq h).symm

/-- **(9.92)** (Laffont-Martimort, p. 362): a principal who produces himself learns the cost iff the
expected surplus with information, net of `c`, is at least the best surplus without it. Both sides
are the values of the maximisation problems. -/
theorem equation_9_92 :
    (∀ a b, 0 ≤ a → 0 ≤ b → M.ν * (M.S a - M.θL * a) + (1 - M.ν) * (M.S b - M.θH * b) ≤
      informedSurplus M) ∧
    (∀ q, 0 ≤ q → M.S q - meanCost M * q ≤ uninformedSurplus M) ∧
    (informedSurplus M - c ≥ uninformedSurplus M ↔
      c ≤ informedSurplus M - uninformedSurplus M) := by
  refine ⟨fun a b ha hb => ?_, fun q hq => (qMean_spec M).2 q hq, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (M.qL_spec.2 a ha) M.ν_pos.le)
      (mul_le_mul_of_nonneg_left (M.qH_spec.2 b hb) M.one_sub_ν_pos.le)
  · constructor <;> intro h <;> linarith

theorem uninformedSurplus_eq : uninformedSurplus M =
    M.ν * (M.S (qMean M) - M.θL * qMean M) + (1 - M.ν) * (M.S (qMean M) - M.θH * qMean M) := by
  unfold uninformedSurplus meanCost; ring

/-- **The value of information** is positive when the efficient type's first-best output is; so
there are positive costs `c` for which (9.92) holds, and for larger costs it fails. -/
theorem claim_9_information_value :
    uninformedSurplus M ≤ informedSurplus M ∧
      (0 < M.qL → uninformedSurplus M < informedSurplus M) := by
  have h0 := (qMean_spec M).1
  have h1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h0) M.ν_pos.le
  have h2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h0) M.one_sub_ν_pos.le
  simp only at h1 h2
  rw [uninformedSurplus_eq]
  unfold informedSurplus
  refine ⟨by linarith, fun hq => ?_⟩
  have h3 := M.surplus.output_strictAnti (meanCost_mem M).1 M.qL_spec (qMean_spec M) hq
  have h4 := mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec h0 h3.ne) M.ν_pos
  linarith

variable {M c}

/-- The surplus of a plan is at most `max (I - c) U`, and the plans that attain it are efficient. -/
theorem planSurplus_le {A : Set (ℝ × ℝ)} (hA : ∀ x ∈ A, 0 ≤ x.2) {P : LearningPlan}
    (hP : P.Available A) :
    (P.learn = true → planSurplus M c P ≤ informedSurplus M - c ∧
      (informedSurplus M - c ≤ planSurplus M c P → P.optL.2 = M.qL ∧ P.optH.2 = M.qH)) ∧
    (P.learn = false → planSurplus M c P ≤ uninformedSurplus M ∧
      (uninformedSurplus M ≤ planSurplus M c P → P.optL.2 = qMean M ∧ P.optH.2 = qMean M)) := by
  have hL := hA _ hP.1
  have hH := hA _ hP.2.1
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hL) hν.le
    have h2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hH) hν'.le
    simp only at h1 h2
    unfold planSurplus informedSurplus
    simp only [h, ↓reduceIte]
    refine ⟨by linarith, fun h3 => ⟨?_, ?_⟩⟩
    · by_contra hne
      linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec hL hne) hν]
    · by_contra hne
      linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.θH).max_strict M.qH_spec hH hne) hν']
  · intro h
    have e := hP.2.2 h
    have e2 : planSurplus M c P = M.S P.optH.2 - meanCost M * P.optH.2 := by
      unfold planSurplus meanCost
      simp only [h, e, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [e2, e]
    refine ⟨(qMean_spec M).2 _ hH, fun h3 => ?_⟩
    have : P.optH.2 = qMean M := by
      by_contra hne
      exact absurd ((M.surplus.net (meanCost M)).max_strict (qMean_spec M) hH hne) h3.not_gt
    exact ⟨this, this⟩

theorem value_add_payoff (K : LearningContract) :
    learningValue M K + learnerPayoff M c K.plan = planSurplus M c K.plan := by
  unfold learningValue learnerPayoff planSurplus
  ring

variable (M c)

/-- The schedule `t(q) = S(q) - T`, for outputs `q ≥ 0`. -/
def residualOptions (T : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.2 ∧ x.1 = M.S x.2 - T}

/-- The best plan under the schedule `t(q) = S(q) - T`. -/
noncomputable def residualPlan (T : ℝ) (learn : Bool) : LearningPlan :=
  if learn then ⟨true, (M.S M.qL - T, M.qL), (M.S M.qH - T, M.qH)⟩
  else ⟨false, (M.S (qMean M) - T, qMean M), (M.S (qMean M) - T, qMean M)⟩

theorem residualPlan_facts (T : ℝ) (b : Bool) :
    (residualPlan M T b).Available (residualOptions M T) ∧
      learnerPayoff M c (residualPlan M T b) =
        (if b then informedSurplus M - c else uninformedSurplus M) - T := by
  cases b
  · refine ⟨⟨⟨(qMean_spec M).1, rfl⟩, ⟨(qMean_spec M).1, rfl⟩, fun _ => rfl⟩, ?_⟩
    simp only [residualPlan, learnerPayoff, Bool.false_eq_true, ↓reduceIte, uninformedSurplus_eq]
    ring
  · refine ⟨⟨⟨M.qL_spec.1, rfl⟩, ⟨M.qH_spec.1, rfl⟩, fun h => by cases h⟩, ?_⟩
    simp only [residualPlan, learnerPayoff, ↓reduceIte, informedSurplus]
    ring

/-- Under `t(q) = S(q) - T` the agent's payoff is the total surplus minus `T`. -/
theorem residual_payoff {T : ℝ} {P : LearningPlan} (hP : P.Available (residualOptions M T)) :
    learnerPayoff M c P = planSurplus M c P - T := by
  unfold learnerPayoff planSurplus
  rw [hP.1.2, hP.2.1.2]
  ring

/-- **The agent as residual claimant** (Laffont-Martimort, p. 363). Under the schedule `t(q) = S(q)
- T` the plan "learn, and produce the first-best outputs" is a best plan iff (9.92) holds, and the
plan "do not learn, and produce `q̃`" is a best plan iff the reverse inequality holds, for every
`T`. -/
theorem claim_9_residual_schedule (T : ℝ) :
    ((∀ P : LearningPlan, P.Available (residualOptions M T) →
        learnerPayoff M c P ≤ learnerPayoff M c (residualPlan M T true)) ↔
      informedSurplus M - c ≥ uninformedSurplus M) ∧
    ((∀ P : LearningPlan, P.Available (residualOptions M T) →
        learnerPayoff M c P ≤ learnerPayoff M c (residualPlan M T false)) ↔
      informedSurplus M - c ≤ uninformedSurplus M) := by
  have ht := residualPlan_facts M c T true
  have hf := residualPlan_facts M c T false
  simp only [↓reduceIte] at ht
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  have hb : ∀ P : LearningPlan, P.Available (residualOptions M T) →
      learnerPayoff M c P ≤ max (informedSurplus M - c) (uninformedSurplus M) - T := by
    intro P hP
    rw [residual_payoff M c hP]
    refine sub_le_sub_right ?_ T
    have h := planSurplus_le (M := M) (c := c) (fun x hx => hx.1) hP
    cases hl : P.learn
    · exact le_max_of_le_right (h.2 hl).1
    · exact le_max_of_le_left (h.1 hl).1
  refine ⟨⟨fun h => ?_, fun h P hP => ?_⟩, ⟨fun h => ?_, fun h P hP => ?_⟩⟩
  · have := h _ hf.1
    rw [ht.2, hf.2] at this
    linarith
  · have := hb P hP
    rw [max_eq_left h] at this
    rwa [ht.2]
  · have := h _ ht.1
    rw [ht.2, hf.2] at this
    linarith
  · have := hb P hP
    rw [max_eq_right h] at this
    rwa [hf.2]

theorem learningValue_le {K : LearningContract} (h : LearningFeasible M c K) :
    learningValue M K ≤ max (informedSurplus M - c) (uninformedSurplus M) := by
  have h1 := value_add_payoff (M := M) (c := c) K
  have h2 := h.accept
  have h3 := planSurplus_le (M := M) (c := c) h.nonneg h.available
  cases hl : K.plan.learn
  · exact le_max_of_le_right (by linarith [(h3.2 hl).1])
  · exact le_max_of_le_left (by linarith [(h3.1 hl).1])

/-- **The optimal schedule** (Laffont-Martimort, p. 363), among all sets of options. If (9.92)
holds, the schedule `t(q) = S(q) - T` with `T = ν (S(q̲*) - θL q̲*) + (1 - ν)(S(q̄*) - θH q̄*) - c`,
under which the agent learns, is optimal. Otherwise `t(q) = S(q) - T` with `T = S(q̃) - E(θ) q̃` is
optimal, and the agent does not learn. The principal gets the fee `T` and the agent gets nothing. -/
theorem claim_9_information_gathering :
    (informedSurplus M - c ≥ uninformedSurplus M →
      let T := informedSurplus M - c
      let K : LearningContract := ⟨residualOptions M T, residualPlan M T true⟩
      IsBest (LearningFeasible M c) (learningValue M) K ∧ learningValue M K = T ∧
        learnerPayoff M c K.plan = 0) ∧
    (informedSurplus M - c ≤ uninformedSurplus M →
      let T := uninformedSurplus M
      let K : LearningContract := ⟨residualOptions M T, residualPlan M T false⟩
      IsBest (LearningFeasible M c) (learningValue M) K ∧ learningValue M K = T ∧
        learnerPayoff M c K.plan = 0) := by
  constructor
  · intro h T K
    obtain ⟨h1, h2⟩ := residualPlan_facts M c T true
    simp only [↓reduceIte] at h2
    have h3 : learnerPayoff M c K.plan = 0 := by rw [h2]; exact sub_self _
    have h4 : learningValue M K = T := by
      simp only [learningValue, K, residualPlan, ↓reduceIte]
      ring
    refine ⟨⟨⟨fun x hx => hx.1, h1, ((claim_9_residual_schedule M c T).1).2 h, h3.ge⟩,
      fun K' hK' => ?_⟩, h4, h3⟩
    have := learningValue_le M c hK'
    rw [max_eq_left h] at this
    exact this.trans h4.ge
  · intro h T K
    obtain ⟨h1, h2⟩ := residualPlan_facts M c T false
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have h3 : learnerPayoff M c K.plan = 0 := by rw [h2]; exact sub_self _
    have h4 : learningValue M K = T := by
      simp only [learningValue, K, residualPlan, Bool.false_eq_true, ↓reduceIte]
      ring
    refine ⟨⟨⟨fun x hx => hx.1, h1, ((claim_9_residual_schedule M c T).2).2 h, h3.ge⟩,
      fun K' hK' => ?_⟩, h4, h3⟩
    have := learningValue_le M c hK'
    rw [max_eq_right h] at this
    exact this.trans h4.ge

/-- **All optimal contracts** (Laffont-Martimort, p. 363). Under every optimal contract the
principal gets `max (I - c) U` and the agent gets nothing. If the agent learns, then (9.92) holds
and the outputs are the first-best ones; if not, the reverse inequality holds and both types produce
`q̃`. -/
theorem claim_9_information_optimal {K : LearningContract}
    (h : IsBest (LearningFeasible M c) (learningValue M) K) :
    learningValue M K = max (informedSurplus M - c) (uninformedSurplus M) ∧
      learnerPayoff M c K.plan = 0 ∧
      (K.plan.learn = true → informedSurplus M - c ≥ uninformedSurplus M ∧
        K.plan.optL.2 = M.qL ∧ K.plan.optH.2 = M.qH) ∧
      (K.plan.learn = false → informedSurplus M - c ≤ uninformedSurplus M ∧
        K.plan.optL.2 = qMean M ∧ K.plan.optH.2 = qMean M) := by
  obtain ⟨hA, hB⟩ := claim_9_information_gathering M c
  have h0 : max (informedSurplus M - c) (uninformedSurplus M) ≤ learningValue M K := by
    rcases le_total (uninformedSurplus M) (informedSurplus M - c) with h1 | h1
    · rw [max_eq_left h1, ← (hA h1).2.1]
      exact h.2 _ (hA h1).1.1
    · rw [max_eq_right h1, ← (hB h1).2.1]
      exact h.2 _ (hB h1).1.1
  have h1 := learningValue_le M c h.1
  have h2 := value_add_payoff (M := M) (c := c) K
  have h3 := h.1.accept
  have h4 := planSurplus_le (M := M) (c := c) h.1.nonneg h.1.available
  have hI := le_max_left (informedSurplus M - c) (uninformedSurplus M)
  have hU := le_max_right (informedSurplus M - c) (uninformedSurplus M)
  have h5 : planSurplus M c K.plan ≤ max (informedSurplus M - c) (uninformedSurplus M) := by
    cases hl : K.plan.learn
    · exact (h4.2 hl).1.trans hU
    · exact (h4.1 hl).1.trans hI
  refine ⟨le_antisymm h1 h0, by linarith, fun hl => ?_, fun hl => ?_⟩
  · have h6 := (h4.1 hl).1
    exact ⟨by linarith, (h4.1 hl).2 (by linarith)⟩
  · have h6 := (h4.2 hl).1
    exact ⟨by linarith, (h4.2 hl).2 (by linarith)⟩

end Incentives.LimitsExtensions

set_option linter.style.longLine false
#print axioms Incentives.LimitsExtensions.InformedModel
#print axioms Incentives.LimitsExtensions.InformedModel.mk
#print axioms Incentives.LimitsExtensions.InformedModel.SL
#print axioms Incentives.LimitsExtensions.InformedModel.SL'
#print axioms Incentives.LimitsExtensions.InformedModel.SH
#print axioms Incentives.LimitsExtensions.InformedModel.SH'
#print axioms Incentives.LimitsExtensions.InformedModel.θL
#print axioms Incentives.LimitsExtensions.InformedModel.θH
#print axioms Incentives.LimitsExtensions.InformedModel.ν
#print axioms Incentives.LimitsExtensions.InformedModel.concaveL
#print axioms Incentives.LimitsExtensions.InformedModel.concaveH
#print axioms Incentives.LimitsExtensions.InformedModel.spence
#print axioms Incentives.LimitsExtensions.InformedModel.θ_lt
#print axioms Incentives.LimitsExtensions.InformedModel.ν_pos
#print axioms Incentives.LimitsExtensions.InformedModel.ν_lt
#print axioms Incentives.LimitsExtensions.InformedModel.attain
#print axioms Incentives.LimitsExtensions.RentPair
#print axioms Incentives.LimitsExtensions.RentPair.mk
#print axioms Incentives.LimitsExtensions.RentPair.VL
#print axioms Incentives.LimitsExtensions.RentPair.qL
#print axioms Incentives.LimitsExtensions.RentPair.VH
#print axioms Incentives.LimitsExtensions.RentPair.qH
#print axioms Incentives.LimitsExtensions.informed_eventually_pos
#print axioms Incentives.LimitsExtensions.InformedModel.Φ
#print axioms Incentives.LimitsExtensions.InformedModel.WL
#print axioms Incentives.LimitsExtensions.InformedModel.WH
#print axioms Incentives.LimitsExtensions.InformedModel.mimic
#print axioms Incentives.LimitsExtensions.InformedModel.qL
#print axioms Incentives.LimitsExtensions.InformedModel.qH
#print axioms Incentives.LimitsExtensions.InformedModel.moneyL
#print axioms Incentives.LimitsExtensions.InformedModel.moneyH
#print axioms Incentives.LimitsExtensions.InformedModel.PrincipalIC
#print axioms Incentives.LimitsExtensions.InformedModel.AgentPC
#print axioms Incentives.LimitsExtensions.InformedModel.Feasible
#print axioms Incentives.LimitsExtensions.InformedModel.value
#print axioms Incentives.LimitsExtensions.InformedModel.Optimal
#print axioms Incentives.LimitsExtensions.InformedModel.FirstBestFails
#print axioms Incentives.LimitsExtensions.InformedModel.firstBest
#print axioms Incentives.LimitsExtensions.InformedModel.one_sub_ν_pos
#print axioms Incentives.LimitsExtensions.InformedModel.attainH
#print axioms Incentives.LimitsExtensions.InformedModel.WL_concave
#print axioms Incentives.LimitsExtensions.InformedModel.WH_concave
#print axioms Incentives.LimitsExtensions.InformedModel.mimic_concave
#print axioms Incentives.LimitsExtensions.InformedModel.qL_spec
#print axioms Incentives.LimitsExtensions.InformedModel.qH_spec
#print axioms Incentives.LimitsExtensions.InformedModel.Φ_strictMonoOn
#print axioms Incentives.LimitsExtensions.InformedModel.mimic_eq
#print axioms Incentives.LimitsExtensions.InformedModel.mimic_eq'
#print axioms Incentives.LimitsExtensions.InformedModel.equation_9_3
#print axioms Incentives.LimitsExtensions.InformedModel.equation_9_1_5
#print axioms Incentives.LimitsExtensions.InformedModel.informed_revelation
#print axioms Incentives.LimitsExtensions.InformedModel.claim_9_firstBest_order
#print axioms Incentives.LimitsExtensions.InformedModel.FirstBestFails.qL_pos
#print axioms Incentives.LimitsExtensions.InformedModel.foc_qL
#print axioms Incentives.LimitsExtensions.InformedModel.footnote_9_4
#print axioms Incentives.LimitsExtensions.InformedModel.Relaxed
#print axioms Incentives.LimitsExtensions.InformedModel.relaxedValue
#print axioms Incentives.LimitsExtensions.InformedModel.feasible_iff
#print axioms Incentives.LimitsExtensions.InformedModel.value_eq
#print axioms Incentives.LimitsExtensions.InformedModel.pc_cost
#print axioms Incentives.LimitsExtensions.InformedModel.relaxed_le_firstBest
#print axioms Incentives.LimitsExtensions.InformedModel.relaxed_firstBest_iff
#print axioms Incentives.LimitsExtensions.InformedModel.relaxed_opt
#print axioms Incentives.LimitsExtensions.InformedModel.multiplier
#print axioms Incentives.LimitsExtensions.InformedModel.relaxed_foc
#print axioms Incentives.LimitsExtensions.InformedModel.relaxed_lottery
#print axioms Incentives.LimitsExtensions.InformedModel.equation_9_20
#print axioms Incentives.LimitsExtensions.InformedModel.relaxed_exists
#print axioms Incentives.LimitsExtensions.InformedModel.optimal_iff_relaxed
#print axioms Incentives.LimitsExtensions.InformedModel.proposition_9_1_exists
#print axioms Incentives.LimitsExtensions.InformedModel.proposition_9_1
#print axioms Incentives.LimitsExtensions.InformedModel.equation_9_8_13
#print axioms Incentives.LimitsExtensions.InformedModel.proposition_9_1_unique
#print axioms Incentives.LimitsExtensions.InformedModel.proposition_9_1_no_conflict
#print axioms Incentives.LimitsExtensions.InformedModel.sqrtInformed
#print axioms Incentives.LimitsExtensions.InformedModel.sqrtInformed_values
#print axioms Incentives.LimitsExtensions.InformedModel.proposition_9_1_printed_false
#print axioms Incentives.LimitsExtensions.InformedModel.firstBestValue
#print axioms Incentives.LimitsExtensions.InformedModel.equation_9_15_16
#print axioms Incentives.LimitsExtensions.InformedModel.SafeFeasible
#print axioms Incentives.LimitsExtensions.InformedModel.equation_9_19
#print axioms Incentives.LimitsExtensions.InformedModel.claim_9_infinite_risk_aversion
#print axioms Incentives.LimitsExtensions.InformedModel.marketPrice
#print axioms Incentives.LimitsExtensions.InformedModel.IsBelief
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.mk
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.belief
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.ne
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.nonneg
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.bayes
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.bestL
#print axioms Incentives.LimitsExtensions.InformedModel.SeparatingEq.bestH
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq.mk
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq.belief
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq.nonneg
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq.bayes
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq.bestL
#print axioms Incentives.LimitsExtensions.InformedModel.PoolingEq.bestH
#print axioms Incentives.LimitsExtensions.InformedModel.marketPrice_one
#print axioms Incentives.LimitsExtensions.InformedModel.marketPrice_zero
#print axioms Incentives.LimitsExtensions.InformedModel.marketPrice_mem
#print axioms Incentives.LimitsExtensions.InformedModel.claim_9_separating
#print axioms Incentives.LimitsExtensions.InformedModel.claim_9_least_cost
#print axioms Incentives.LimitsExtensions.InformedModel.FailsIntuitive
#print axioms Incentives.LimitsExtensions.InformedModel.claim_9_intuitive_criterion
#print axioms Incentives.LimitsExtensions.InformedModel.claim_9_pooling_iff
#print axioms Incentives.LimitsExtensions.InformedModel.poolingEq_instance
#print axioms Incentives.LimitsExtensions.claim_9_private_values
#print axioms Incentives.LimitsExtensions.EnforcementCost
#print axioms Incentives.LimitsExtensions.EnforcementCost.mk
#print axioms Incentives.LimitsExtensions.EnforcementCost.zero
#print axioms Incentives.LimitsExtensions.EnforcementCost.cont
#print axioms Incentives.LimitsExtensions.EnforcementCost.deriv
#print axioms Incentives.LimitsExtensions.EnforcementCost.pos
#print axioms Incentives.LimitsExtensions.EnforcementCost.convex
#print axioms Incentives.LimitsExtensions.EnforcementCost.inadaZero
#print axioms Incentives.LimitsExtensions.EnforcementCost.inadaOne
#print axioms Incentives.LimitsExtensions.EnforcementModel
#print axioms Incentives.LimitsExtensions.EnforcementModel.mk
#print axioms Incentives.LimitsExtensions.EnforcementModel.base
#print axioms Incentives.LimitsExtensions.EnforcementModel.c
#print axioms Incentives.LimitsExtensions.EnforcementModel.c'
#print axioms Incentives.LimitsExtensions.EnforcementModel.l
#print axioms Incentives.LimitsExtensions.EnforcementModel.cost
#print axioms Incentives.LimitsExtensions.EnforcementModel.l_pos
#print axioms Incentives.LimitsExtensions.EnforcedContract
#print axioms Incentives.LimitsExtensions.EnforcedContract.mk
#print axioms Incentives.LimitsExtensions.EnforcedContract.Ue
#print axioms Incentives.LimitsExtensions.EnforcedContract.qe
#print axioms Incentives.LimitsExtensions.EnforcedContract.Ui
#print axioms Incentives.LimitsExtensions.EnforcedContract.qi
#print axioms Incentives.LimitsExtensions.EnforcedContract.p
#print axioms Incentives.LimitsExtensions.EnforcedContract.P
#print axioms Incentives.LimitsExtensions.EnforcementCost.strictMonoOn
#print axioms Incentives.LimitsExtensions.EnforcementCost.small
#print axioms Incentives.LimitsExtensions.EnforcementModel.relief
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.mk
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.qe_nonneg
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.qi_nonneg
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.p_mem
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.equation_9_23
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.equation_9_25
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.equation_9_26
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.incentive_high
#print axioms Incentives.LimitsExtensions.EnforcementModel.Feasible.equation_9_27
#print axioms Incentives.LimitsExtensions.EnforcementModel.WL
#print axioms Incentives.LimitsExtensions.EnforcementModel.WH
#print axioms Incentives.LimitsExtensions.EnforcementModel.payoff
#print axioms Incentives.LimitsExtensions.EnforcementModel.Optimal
#print axioms Incentives.LimitsExtensions.EnforcementModel.selfValue
#print axioms Incentives.LimitsExtensions.EnforcementModel.equation_9_22_23
#print axioms Incentives.LimitsExtensions.EnforcementModel.footnote_9_8
#print axioms Incentives.LimitsExtensions.EnforcementModel.selfValue_eq
#print axioms Incentives.LimitsExtensions.EnforcementModel.firstBestValue_eq
#print axioms Incentives.LimitsExtensions.EnforcementModel.WH_concave
#print axioms Incentives.LimitsExtensions.EnforcementModel.virtual_max
#print axioms Incentives.LimitsExtensions.EnforcementModel.claim_9_self_enforcing
#print axioms Incentives.LimitsExtensions.EnforcementModel.equation_9_21
#print axioms Incentives.LimitsExtensions.EnforcementModel.relaxedGain
#print axioms Incentives.LimitsExtensions.EnforcementModel.bestOutput
#print axioms Incentives.LimitsExtensions.EnforcementModel.rate_pos
#print axioms Incentives.LimitsExtensions.EnforcementModel.bestOutput_mem
#print axioms Incentives.LimitsExtensions.EnforcementModel.relaxedGain_max
#print axioms Incentives.LimitsExtensions.EnforcementModel.relief_nonneg
#print axioms Incentives.LimitsExtensions.EnforcementModel.relief_zero
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforced
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforcedValue
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforced_feasible
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforced_payoff
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforced_bound
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforcedValue_le
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforcedValue_zero
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforcedValue_cap
#print axioms Incentives.LimitsExtensions.EnforcementModel.claim_9_positive_enforcement
#print axioms Incentives.LimitsExtensions.EnforcementModel.enforcedValue_continuousOn
#print axioms Incentives.LimitsExtensions.EnforcementModel.exists_optimal
#print axioms Incentives.LimitsExtensions.EnforcementModel.optimal_properties
#print axioms Incentives.LimitsExtensions.EnforcementModel.equation_9_28_30
#print axioms Incentives.LimitsExtensions.EnforcementModel.claim_9_regime_sufficient
#print axioms Incentives.LimitsExtensions.EnforcementModel.equation_9_31
#print axioms Incentives.LimitsExtensions.EnforcementModel.equation_9_31_printed_false
#print axioms Incentives.LimitsExtensions.EnforcementModel.scaleCost
#print axioms Incentives.LimitsExtensions.EnforcementModel.claim_9_regime_costly
#print axioms Incentives.LimitsExtensions.EnforcementModel.claim_9_probability
#print axioms Incentives.LimitsExtensions.quadraticEnforcement
#print axioms Incentives.LimitsExtensions.equation_9_29_printed_false
#print axioms Incentives.LimitsExtensions.sqrtEnforcement
#print axioms Incentives.LimitsExtensions.CourtMechanism
#print axioms Incentives.LimitsExtensions.CourtMechanism.mk
#print axioms Incentives.LimitsExtensions.CourtMechanism.t
#print axioms Incentives.LimitsExtensions.CourtMechanism.q
#print axioms Incentives.LimitsExtensions.CourtMechanism.P
#print axioms Incentives.LimitsExtensions.CourtMechanism.agent
#print axioms Incentives.LimitsExtensions.CourtMechanism.principal
#print axioms Incentives.LimitsExtensions.CourtMechanism.IsBestPlan
#print axioms Incentives.LimitsExtensions.CourtMechanism.BoundedLoss
#print axioms Incentives.LimitsExtensions.EnforcementModel.courtPayoff
#print axioms Incentives.LimitsExtensions.EnforcementModel.proposition_9_2
#print axioms Incentives.LimitsExtensions.EnforcementModel.claim_9_endogenous_penalty
#print axioms Incentives.LimitsExtensions.EnforcementModel.proposition_9_2_threat
#print axioms Incentives.LimitsExtensions.quadraticEnforcement_scaled
#print axioms Incentives.LimitsExtensions.courtExample
#print axioms Incentives.LimitsExtensions.courtExampleMechanism
#print axioms Incentives.LimitsExtensions.proposition_9_2_printed_false
#print axioms Incentives.LimitsExtensions.LongContract
#print axioms Incentives.LimitsExtensions.LongContract.mk
#print axioms Incentives.LimitsExtensions.LongContract.first
#print axioms Incentives.LimitsExtensions.LongContract.second
#print axioms Incentives.LimitsExtensions.LongContract.rentL
#print axioms Incentives.LimitsExtensions.LongContract.rentH
#print axioms Incentives.LimitsExtensions.LongContract.value
#print axioms Incentives.LimitsExtensions.LongContract.Nonneg
#print axioms Incentives.LimitsExtensions.LongContract.Commitment
#print axioms Incentives.LimitsExtensions.LongContract.Commitment.mk
#print axioms Incentives.LimitsExtensions.LongContract.Commitment.nonneg
#print axioms Incentives.LimitsExtensions.LongContract.Commitment.equation_9_32
#print axioms Incentives.LimitsExtensions.LongContract.Commitment.incentive_high
#print axioms Incentives.LimitsExtensions.LongContract.Commitment.equation_9_33
#print axioms Incentives.LimitsExtensions.LongContract.Commitment.participation_low
#print axioms Incentives.LimitsExtensions.LongContract.KnownProof
#print axioms Incentives.LimitsExtensions.LongContract.Separating
#print axioms Incentives.LimitsExtensions.LongContract.BeliefProof
#print axioms Incentives.LimitsExtensions.LongContract.Pooling
#print axioms Incentives.LimitsExtensions.LongContract.Pooling.mk
#print axioms Incentives.LimitsExtensions.LongContract.Pooling.nonneg
#print axioms Incentives.LimitsExtensions.LongContract.Pooling.pooled
#print axioms Incentives.LimitsExtensions.LongContract.Pooling.proof_second
#print axioms Incentives.LimitsExtensions.LongContract.Pooling.participation_high
#print axioms Incentives.LimitsExtensions.LongContract.Pooling.participation_low
#print axioms Incentives.LimitsExtensions.LongContract.separating_iff_outputs
#print axioms Incentives.LimitsExtensions.LongContract.staticValue
#print axioms Incentives.LimitsExtensions.LongContract.staticValue_eq
#print axioms Incentives.LimitsExtensions.LongContract.staticValue_virtual
#print axioms Incentives.LimitsExtensions.LongContract.staticValue_pool
#print axioms Incentives.LimitsExtensions.LongContract.equation_9_34
#print axioms Incentives.LimitsExtensions.LongContract.value_le
#print axioms Incentives.LimitsExtensions.LongContract.staticValue_le
#print axioms Incentives.LimitsExtensions.LongContract.separatingContract
#print axioms Incentives.LimitsExtensions.LongContract.poolingContract
#print axioms Incentives.LimitsExtensions.LongContract.separatingValue
#print axioms Incentives.LimitsExtensions.LongContract.poolingValue
#print axioms Incentives.LimitsExtensions.LongContract.equation_9_35
#print axioms Incentives.LimitsExtensions.LongContract.sbMenu_beliefProof
#print axioms Incentives.LimitsExtensions.LongContract.equation_9_36
#print axioms Incentives.LimitsExtensions.LongContract.equation_9_37
#print axioms Incentives.LimitsExtensions.LongContract.equation_9_38
#print axioms Incentives.LimitsExtensions.LongContract.criticalDiscount
#print axioms Incentives.LimitsExtensions.LongContract.proposition_9_3
#print axioms Incentives.LimitsExtensions.LongContract.proposition_9_3_threshold_gt_one
#print axioms Incentives.LimitsExtensions.LongContract.claim_9_full_commitment
#print axioms Incentives.LimitsExtensions.PartialContract
#print axioms Incentives.LimitsExtensions.PartialContract.mk
#print axioms Incentives.LimitsExtensions.PartialContract.x1
#print axioms Incentives.LimitsExtensions.PartialContract.x2
#print axioms Incentives.LimitsExtensions.PartialContract.tx
#print axioms Incentives.LimitsExtensions.PartialContract.y1
#print axioms Incentives.LimitsExtensions.PartialContract.ty
#print axioms Incentives.LimitsExtensions.PartialContract.m
#print axioms Incentives.LimitsExtensions.poolBelief
#print axioms Incentives.LimitsExtensions.PartialContract.rentReveal
#print axioms Incentives.LimitsExtensions.PartialContract.rentJoin
#print axioms Incentives.LimitsExtensions.PartialContract.rentHigh
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.mk
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.nonneg
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.reveal
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.join
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.high
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.honest
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.known
#print axioms Incentives.LimitsExtensions.PartialContract.Feasible.pool
#print axioms Incentives.LimitsExtensions.PartialContract.value
#print axioms Incentives.LimitsExtensions.BasicModelPartial.poolCost
#print axioms Incentives.LimitsExtensions.BasicModelPartial.firstCost
#print axioms Incentives.LimitsExtensions.BasicModelPartial.q1
#print axioms Incentives.LimitsExtensions.BasicModelPartial.q2
#print axioms Incentives.LimitsExtensions.BasicModelPartial.firstValue
#print axioms Incentives.LimitsExtensions.BasicModelPartial.secondValue
#print axioms Incentives.LimitsExtensions.BasicModelPartial.partialValue
#print axioms Incentives.LimitsExtensions.BasicModelPartial.one_sub_mul_pos
#print axioms Incentives.LimitsExtensions.BasicModelPartial.poolBelief_mem
#print axioms Incentives.LimitsExtensions.BasicModelPartial.firstCost_ge
#print axioms Incentives.LimitsExtensions.BasicModelPartial.poolCost_mem
#print axioms Incentives.LimitsExtensions.BasicModelPartial.q1_spec
#print axioms Incentives.LimitsExtensions.BasicModelPartial.q2_spec
#print axioms Incentives.LimitsExtensions.BasicModelPartial.q2_mem
#print axioms Incentives.LimitsExtensions.BasicModelPartial.partialValue_ends
#print axioms Incentives.LimitsExtensions.BasicModelPartial.firstValue_pool
#print axioms Incentives.LimitsExtensions.BasicModelPartial.pool_objective
#print axioms Incentives.LimitsExtensions.BasicModelPartial.beliefProof_output
#print axioms Incentives.LimitsExtensions.BasicModelPartial.partialContract
#print axioms Incentives.LimitsExtensions.BasicModelPartial.partialMenu_proof
#print axioms Incentives.LimitsExtensions.BasicModelPartial.claim_9_partial_value
#print axioms Incentives.LimitsExtensions.BasicModelPartial.claim_9_partial_beats_pooling
#print axioms Incentives.LimitsExtensions.BasicModelPartial.partialValue_continuousOn
#print axioms Incentives.LimitsExtensions.BasicModelPartial.claim_9_partial_interior
#print axioms Incentives.LimitsExtensions.BasicModelPartial.firstValue_strictMono
#print axioms Incentives.LimitsExtensions.BasicModelPartial.claim_9_revelation_speed
#print axioms Incentives.LimitsExtensions.BasicModelPartial.claim_9_partial_printed_false
#print axioms Incentives.LimitsExtensions.typeRent
#print axioms Incentives.LimitsExtensions.StageReply
#print axioms Incentives.LimitsExtensions.StageReply.mk
#print axioms Incentives.LimitsExtensions.StageReply.acceptL
#print axioms Incentives.LimitsExtensions.StageReply.acceptH
#print axioms Incentives.LimitsExtensions.StageReply.xL
#print axioms Incentives.LimitsExtensions.StageReply.xH
#print axioms Incentives.LimitsExtensions.StageReply.outcome
#print axioms Incentives.LimitsExtensions.StageOffer
#print axioms Incentives.LimitsExtensions.BestReply
#print axioms Incentives.LimitsExtensions.StageEq
#print axioms Incentives.LimitsExtensions.StageEq.mk
#print axioms Incentives.LimitsExtensions.StageEq.offer
#print axioms Incentives.LimitsExtensions.StageEq.low
#print axioms Incentives.LimitsExtensions.StageEq.high
#print axioms Incentives.LimitsExtensions.StageEq.best
#print axioms Incentives.LimitsExtensions.BestReply.mem
#print axioms Incentives.LimitsExtensions.stage_payoff
#print axioms Incentives.LimitsExtensions.stage_feasible_iff
#print axioms Incentives.LimitsExtensions.reply_feasible
#print axioms Incentives.LimitsExtensions.strict_offer
#print axioms Incentives.LimitsExtensions.stage_beliefProof
#print axioms Incentives.LimitsExtensions.bestReply_exists
#print axioms Incentives.LimitsExtensions.stage_exists
#print axioms Incentives.LimitsExtensions.OptionContract
#print axioms Incentives.LimitsExtensions.OptionContract.mk
#print axioms Incentives.LimitsExtensions.OptionContract.t
#print axioms Incentives.LimitsExtensions.OptionContract.q
#print axioms Incentives.LimitsExtensions.OptionContract.menu
#print axioms Incentives.LimitsExtensions.Continuation
#print axioms Incentives.LimitsExtensions.Continuation.mk
#print axioms Incentives.LimitsExtensions.Continuation.σL
#print axioms Incentives.LimitsExtensions.Continuation.σH
#print axioms Incentives.LimitsExtensions.Continuation.β
#print axioms Incentives.LimitsExtensions.Continuation.offer
#print axioms Incentives.LimitsExtensions.Continuation.reply
#print axioms Incentives.LimitsExtensions.OptionContract.Valid
#print axioms Incentives.LimitsExtensions.OptionContract.final
#print axioms Incentives.LimitsExtensions.OptionContract.optionRentL
#print axioms Incentives.LimitsExtensions.OptionContract.optionRentH
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.mk
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.probL
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.probH
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.reportL
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.reportH
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.acceptL
#print axioms Incentives.LimitsExtensions.OptionContract.ReportEq.acceptH
#print axioms Incentives.LimitsExtensions.OptionContract.BeliefEq
#print axioms Incentives.LimitsExtensions.OptionContract.IsEquilibrium
#print axioms Incentives.LimitsExtensions.OptionContract.IsEquilibrium.mk
#print axioms Incentives.LimitsExtensions.OptionContract.IsEquilibrium.reports
#print axioms Incentives.LimitsExtensions.OptionContract.IsEquilibrium.beliefs
#print axioms Incentives.LimitsExtensions.OptionContract.IsEquilibrium.stage
#print axioms Incentives.LimitsExtensions.OptionContract.reportValue
#print axioms Incentives.LimitsExtensions.OptionContract.value
#print axioms Incentives.LimitsExtensions.OptionContract.NoRenegotiation
#print axioms Incentives.LimitsExtensions.OptionContract.RenegotiationProof
#print axioms Incentives.LimitsExtensions.OptionContract.option_equilibrium
#print axioms Incentives.LimitsExtensions.OptionContract.proof_equilibrium
#print axioms Incentives.LimitsExtensions.OptionContract.proof_of_noRenegotiation
#print axioms Incentives.LimitsExtensions.OptionContract.renegotiated
#print axioms Incentives.LimitsExtensions.OptionContract.footnote_9_12
#print axioms Incentives.LimitsExtensions.OptionContract.value_le_firstBest
#print axioms Incentives.LimitsExtensions.OptionContract.values
#print axioms Incentives.LimitsExtensions.OptionContract.proofValues
#print axioms Incentives.LimitsExtensions.OptionContract.claim_9_no_loss
#print axioms Incentives.LimitsExtensions.flatMenu
#print axioms Incentives.LimitsExtensions.beliefProof_low
#print axioms Incentives.LimitsExtensions.beliefProof_zero
#print axioms Incentives.LimitsExtensions.beliefProof_one
#print axioms Incentives.LimitsExtensions.known_low_iff
#print axioms Incentives.LimitsExtensions.known_high_iff
#print axioms Incentives.LimitsExtensions.bestReply_single
#print axioms Incentives.LimitsExtensions.final_single
#print axioms Incentives.LimitsExtensions.truthL
#print axioms Incentives.LimitsExtensions.truthH
#print axioms Incentives.LimitsExtensions.truth_belief
#print axioms Incentives.LimitsExtensions.LongContract.reportOptions
#print axioms Incentives.LimitsExtensions.LongContract.poolOption
#print axioms Incentives.LimitsExtensions.LongContract.reportOptions_valid
#print axioms Incentives.LimitsExtensions.LongContract.reportFinal
#print axioms Incentives.LimitsExtensions.LongContract.reportOptions_reports
#print axioms Incentives.LimitsExtensions.LongContract.separating_iff_equilibrium
#print axioms Incentives.LimitsExtensions.LongContract.pooling_iff_equilibrium
#print axioms Incentives.LimitsExtensions.LongContract.claim_9_commitment_not_proof
#print axioms Incentives.LimitsExtensions.LongContract.claim_9_commitment_not_truthful
#print axioms Incentives.LimitsExtensions.LongContract.claim_9_commitment_renegotiated
#print axioms Incentives.LimitsExtensions.LongContract.commitment_renegotiated_example
#print axioms Incentives.LimitsExtensions.PartialContract.partialOptions
#print axioms Incentives.LimitsExtensions.PartialContract.feasible_equilibrium
#print axioms Incentives.LimitsExtensions.MixedModel.holdUpOutput
#print axioms Incentives.LimitsExtensions.MixedModel.holdUpContract
#print axioms Incentives.LimitsExtensions.MixedModel.mixProb
#print axioms Incentives.LimitsExtensions.MixedModel.beliefModel
#print axioms Incentives.LimitsExtensions.MixedModel.effortValue
#print axioms Incentives.LimitsExtensions.MixedModel.HoldUpEq
#print axioms Incentives.LimitsExtensions.MixedModel.HoldUpEq.mk
#print axioms Incentives.LimitsExtensions.MixedModel.HoldUpEq.mem
#print axioms Incentives.LimitsExtensions.MixedModel.HoldUpEq.effort
#print axioms Incentives.LimitsExtensions.MixedModel.HoldUpEq.contract
#print axioms Incentives.LimitsExtensions.MixedModel.mixProb_mem
#print axioms Incentives.LimitsExtensions.MixedModel.mixProb_one
#print axioms Incentives.LimitsExtensions.MixedModel.mixProb_zero
#print axioms Incentives.LimitsExtensions.MixedModel.holdUp_response
#print axioms Incentives.LimitsExtensions.MixedModel.holdUpOutput_spec
#print axioms Incentives.LimitsExtensions.MixedModel.equation_9_40
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_rent_decreasing
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_effort_response
#print axioms Incentives.LimitsExtensions.MixedModel.holdUpEq_iff
#print axioms Incentives.LimitsExtensions.MixedModel.holdUpOutput_continuousOn
#print axioms Incentives.LimitsExtensions.MixedModel.proposition_9_4
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_under_investment
#print axioms Incentives.LimitsExtensions.MixedModel.sqrtMixed_holdUp
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_under_investment_instance
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_under_investment_printed_false
#print axioms Incentives.LimitsExtensions.MixedModel.bestL
#print axioms Incentives.LimitsExtensions.MixedModel.bestH
#print axioms Incentives.LimitsExtensions.MixedModel.expectedBest
#print axioms Incentives.LimitsExtensions.MixedModel.bargainValue
#print axioms Incentives.LimitsExtensions.MixedModel.UnderInvestment
#print axioms Incentives.LimitsExtensions.MixedModel.withPsi
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_bargained_shares
#print axioms Incentives.LimitsExtensions.MixedModel.bargainValue_diff
#print axioms Incentives.LimitsExtensions.MixedModel.equation_9_41
#print axioms Incentives.LimitsExtensions.MixedModel.proposition_9_5
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_residual_agent
#print axioms Incentives.LimitsExtensions.MixedModel.equation_9_42
#print axioms Incentives.LimitsExtensions.MixedModel.statusOutput
#print axioms Incentives.LimitsExtensions.MixedModel.statusTransfer
#print axioms Incentives.LimitsExtensions.MixedModel.statusAgent
#print axioms Incentives.LimitsExtensions.MixedModel.statusPrincipal
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_status_quo
#print axioms Incentives.LimitsExtensions.MixedModel.claim_9_principal_investment_printed_false
#print axioms Incentives.LimitsExtensions.MixedModel.underInvestment_instance
#print axioms Incentives.LimitsExtensions.LinearMenuModel
#print axioms Incentives.LimitsExtensions.LinearMenuModel.mk
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S'
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c'
#print axioms Incentives.LimitsExtensions.LinearMenuModel.D
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S_zero
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S_cont
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S_deriv
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S_pos
#print axioms Incentives.LimitsExtensions.LinearMenuModel.S_anti
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_zero
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_cont
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_deriv
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_pos
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_mono
#print axioms Incentives.LimitsExtensions.LinearMenuModel.lo_pos
#print axioms Incentives.LimitsExtensions.LinearMenuModel.attain
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_strictMonoOn
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_nonneg
#print axioms Incentives.LimitsExtensions.LinearMenuModel.linear_sub_cost
#print axioms Incentives.LimitsExtensions.LinearMenuModel.c_surj
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_spec
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_c
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_strictMonoOn
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_zero
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_pos
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_image
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_continuousOn
#print axioms Incentives.LimitsExtensions.LinearMenuModel.costInv_deriv
#print axioms Incentives.LimitsExtensions.LinearMenuModel.effortSurplus
#print axioms Incentives.LimitsExtensions.LinearMenuModel.effortMarginal
#print axioms Incentives.LimitsExtensions.LinearMenuModel.effortSurplus_fn
#print axioms Incentives.LimitsExtensions.LinearMenuModel.effort_attain
#print axioms Incentives.LimitsExtensions.LinearMenuModel.effort
#print axioms Incentives.LimitsExtensions.LinearMenuModel.qSB
#print axioms Incentives.LimitsExtensions.LinearMenuModel.tSB
#print axioms Incentives.LimitsExtensions.LinearMenuModel.Feasible
#print axioms Incentives.LimitsExtensions.LinearMenuModel.effort_spec
#print axioms Incentives.LimitsExtensions.LinearMenuModel.qSB_facts
#print axioms Incentives.LimitsExtensions.LinearMenuModel.claim_9_second_best
#print axioms Incentives.LimitsExtensions.LinearMenuModel.equation_9_43
#print axioms Incentives.LimitsExtensions.LinearMenuModel.equation_9_44
#print axioms Incentives.LimitsExtensions.LinearMenuModel.Interior
#print axioms Incentives.LimitsExtensions.LinearMenuModel.schedule_facts
#print axioms Incentives.LimitsExtensions.LinearMenuModel.claim_9_tariff
#print axioms Incentives.LimitsExtensions.LinearMenuModel.slope
#print axioms Incentives.LimitsExtensions.LinearMenuModel.tangent
#print axioms Incentives.LimitsExtensions.LinearMenuModel.ConvexCase
#print axioms Incentives.LimitsExtensions.LinearMenuModel.ConvexCase.mk
#print axioms Incentives.LimitsExtensions.LinearMenuModel.ConvexCase.hazard
#print axioms Incentives.LimitsExtensions.LinearMenuModel.ConvexCase.dens_cont
#print axioms Incentives.LimitsExtensions.LinearMenuModel.ConvexCase.interior
#print axioms Incentives.LimitsExtensions.LinearMenuModel.ConvexCase.slope_anti
#print axioms Incentives.LimitsExtensions.LinearMenuModel.sb_incentive
#print axioms Incentives.LimitsExtensions.LinearMenuModel.schedule_mean_value
#print axioms Incentives.LimitsExtensions.LinearMenuModel.tangent_below
#print axioms Incentives.LimitsExtensions.LinearMenuModel.claim_9_schedule_convex
#print axioms Incentives.LimitsExtensions.LinearMenuModel.claim_9_tangent_menu
#print axioms Incentives.LimitsExtensions.LinearMenuModel.proposition_9_6
#print axioms Incentives.LimitsExtensions.equation_9_47
#print axioms Incentives.LimitsExtensions.equation_9_48
#print axioms Incentives.LimitsExtensions.equation_9_49
#print axioms Incentives.LimitsExtensions.equation_9_51_52
#print axioms Incentives.LimitsExtensions.equation_9_53
#print axioms Incentives.LimitsExtensions.equation_9_53_printed_false
#print axioms Incentives.LimitsExtensions.claim_9_hessian_condition
#print axioms Incentives.LimitsExtensions.claim_9_noise
#print axioms Incentives.LimitsExtensions.linearMenuExample
#print axioms Incentives.LimitsExtensions.linearMenuExample_facts
#print axioms Incentives.LimitsExtensions.StaticEffort
#print axioms Incentives.LimitsExtensions.StaticEffort.mk
#print axioms Incentives.LimitsExtensions.StaticEffort.r
#print axioms Incentives.LimitsExtensions.StaticEffort.p
#print axioms Incentives.LimitsExtensions.StaticEffort.ψ
#print axioms Incentives.LimitsExtensions.StaticEffort.star
#print axioms Incentives.LimitsExtensions.StaticEffort.r_pos
#print axioms Incentives.LimitsExtensions.StaticEffort.p_nonneg
#print axioms Incentives.LimitsExtensions.StaticEffort.p_sum
#print axioms Incentives.LimitsExtensions.StaticEffort.star_pos
#print axioms Incentives.LimitsExtensions.StaticEffort.utility
#print axioms Incentives.LimitsExtensions.StaticEffort.StaticFeasible
#print axioms Incentives.LimitsExtensions.StaticEffort.mean
#print axioms Incentives.LimitsExtensions.StaticEffort.expect
#print axioms Incentives.LimitsExtensions.StaticEffort.pathCost
#print axioms Incentives.LimitsExtensions.StaticEffort.pathProb
#print axioms Incentives.LimitsExtensions.StaticEffort.value
#print axioms Incentives.LimitsExtensions.StaticEffort.always
#print axioms Incentives.LimitsExtensions.StaticEffort.Feasible
#print axioms Incentives.LimitsExtensions.StaticEffort.payoff
#print axioms Incentives.LimitsExtensions.StaticEffort.sumContract
#print axioms Incentives.LimitsExtensions.StaticEffort.caraU_add
#print axioms Incentives.LimitsExtensions.StaticEffort.utility_eq
#print axioms Incentives.LimitsExtensions.StaticEffort.expect_eq_sum
#print axioms Incentives.LimitsExtensions.StaticEffort.expect_congr
#print axioms Incentives.LimitsExtensions.StaticEffort.expect_const_mul
#print axioms Incentives.LimitsExtensions.StaticEffort.expect_sub
#print axioms Incentives.LimitsExtensions.StaticEffort.expect_const_add
#print axioms Incentives.LimitsExtensions.StaticEffort.equation_9_54
#print axioms Incentives.LimitsExtensions.StaticEffort.equation_9_55
#print axioms Incentives.LimitsExtensions.StaticEffort.value_neg
#print axioms Incentives.LimitsExtensions.StaticEffort.equation_9_55_printed_false
#print axioms Incentives.LimitsExtensions.StaticEffort.certain
#print axioms Incentives.LimitsExtensions.StaticEffort.caraU_certain
#print axioms Incentives.LimitsExtensions.StaticEffort.node
#print axioms Incentives.LimitsExtensions.StaticEffort.static_translation
#print axioms Incentives.LimitsExtensions.StaticEffort.mean_sub
#print axioms Incentives.LimitsExtensions.StaticEffort.sumContract_feasible
#print axioms Incentives.LimitsExtensions.StaticEffort.repeated_cost
#print axioms Incentives.LimitsExtensions.StaticEffort.expect_sum
#print axioms Incentives.LimitsExtensions.StaticEffort.repeated_optimal
#print axioms Incentives.LimitsExtensions.binaryEffort
#print axioms Incentives.LimitsExtensions.binaryEffort_static
#print axioms Incentives.LimitsExtensions.staticTransfer
#print axioms Incentives.LimitsExtensions.staticTransfer_optimal
#print axioms Incentives.LimitsExtensions.sum_staticTransfer
#print axioms Incentives.LimitsExtensions.proposition_9_7_general
#print axioms Incentives.LimitsExtensions.proposition_9_7
#print axioms Incentives.LimitsExtensions.equation_9_59
#print axioms Incentives.LimitsExtensions.claim_9_fixed_fee
#print axioms Incentives.LimitsExtensions.claim_9_program
#print axioms Incentives.LimitsExtensions.proposition_9_7_instance
#print axioms Incentives.LimitsExtensions.normalVar
#print axioms Incentives.LimitsExtensions.equation_9_60
#print axioms Incentives.LimitsExtensions.equation_9_60_printed_false
#print axioms Incentives.LimitsExtensions.normalWealth
#print axioms Incentives.LimitsExtensions.equation_9_61
#print axioms Incentives.LimitsExtensions.claim_9_effort_choice
#print axioms Incentives.LimitsExtensions.claim_9_zero_wealth
#print axioms Incentives.LimitsExtensions.equation_9_62
#print axioms Incentives.LimitsExtensions.NormalContract
#print axioms Incentives.LimitsExtensions.NormalContract.mk
#print axioms Incentives.LimitsExtensions.NormalContract.a
#print axioms Incentives.LimitsExtensions.NormalContract.b
#print axioms Incentives.LimitsExtensions.NormalContract.e
#print axioms Incentives.LimitsExtensions.NormalFeasible
#print axioms Incentives.LimitsExtensions.equation_9_63
#print axioms Incentives.LimitsExtensions.claim_9_normal_statics
#print axioms Incentives.LimitsExtensions.priceValue
#print axioms Incentives.LimitsExtensions.equation_9_64
#print axioms Incentives.LimitsExtensions.SignalModel
#print axioms Incentives.LimitsExtensions.SignalModel.mk
#print axioms Incentives.LimitsExtensions.SignalModel.V
#print axioms Incentives.LimitsExtensions.SignalModel.θL
#print axioms Incentives.LimitsExtensions.SignalModel.θH
#print axioms Incentives.LimitsExtensions.SignalModel.ν
#print axioms Incentives.LimitsExtensions.SignalModel.cL
#print axioms Incentives.LimitsExtensions.SignalModel.cL'
#print axioms Incentives.LimitsExtensions.SignalModel.cH
#print axioms Incentives.LimitsExtensions.SignalModel.cH'
#print axioms Incentives.LimitsExtensions.SignalModel.θ_lt
#print axioms Incentives.LimitsExtensions.SignalModel.ν_pos
#print axioms Incentives.LimitsExtensions.SignalModel.ν_lt
#print axioms Incentives.LimitsExtensions.SignalModel.cL_zero
#print axioms Incentives.LimitsExtensions.SignalModel.cH_zero
#print axioms Incentives.LimitsExtensions.SignalModel.cL_cont
#print axioms Incentives.LimitsExtensions.SignalModel.cH_cont
#print axioms Incentives.LimitsExtensions.SignalModel.cL_deriv
#print axioms Incentives.LimitsExtensions.SignalModel.cH_deriv
#print axioms Incentives.LimitsExtensions.SignalModel.cH_pos
#print axioms Incentives.LimitsExtensions.SignalModel.cL_gt
#print axioms Incentives.LimitsExtensions.SignalModel.concave
#print axioms Incentives.LimitsExtensions.SignalModel.bounded
#print axioms Incentives.LimitsExtensions.SignalContract
#print axioms Incentives.LimitsExtensions.SignalContract.mk
#print axioms Incentives.LimitsExtensions.SignalContract.UL
#print axioms Incentives.LimitsExtensions.SignalContract.sL
#print axioms Incentives.LimitsExtensions.SignalContract.UH
#print axioms Incentives.LimitsExtensions.SignalContract.sH
#print axioms Incentives.LimitsExtensions.SignalModel.Δθ
#print axioms Incentives.LimitsExtensions.SignalModel.gap
#print axioms Incentives.LimitsExtensions.SignalModel.gain
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.mk
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.sL_nonneg
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.sH_nonneg
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.equation_9_65
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.equation_9_66
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.equation_9_67
#print axioms Incentives.LimitsExtensions.SignalModel.Feasible.equation_9_68
#print axioms Incentives.LimitsExtensions.SignalModel.payoff
#print axioms Incentives.LimitsExtensions.SignalModel.Δθ_pos
#print axioms Incentives.LimitsExtensions.SignalModel.one_sub_ν_pos
#print axioms Incentives.LimitsExtensions.SignalModel.gain_concave
#print axioms Incentives.LimitsExtensions.SignalModel.cH_strictMonoOn
#print axioms Incentives.LimitsExtensions.SignalModel.gap_continuousOn
#print axioms Incentives.LimitsExtensions.SignalModel.gap_strictMonoOn
#print axioms Incentives.LimitsExtensions.SignalModel.gap_zero
#print axioms Incentives.LimitsExtensions.SignalModel.gain_zero
#print axioms Incentives.LimitsExtensions.SignalModel.cH_nonneg
#print axioms Incentives.LimitsExtensions.SignalModel.claim_9_signal_cost
#print axioms Incentives.LimitsExtensions.SignalModel.equation_9_66
#print axioms Incentives.LimitsExtensions.SignalModel.equation_9_69
#print axioms Incentives.LimitsExtensions.SignalModel.signal_existsUnique
#print axioms Incentives.LimitsExtensions.SignalModel.payoff_le
#print axioms Incentives.LimitsExtensions.SignalModel.minimal_feasible
#print axioms Incentives.LimitsExtensions.SignalModel.minimal_payoff
#print axioms Incentives.LimitsExtensions.SignalModel.claim_9_signal_optimal
#print axioms Incentives.LimitsExtensions.SignalModel.claim_9_countervailing
#print axioms Incentives.LimitsExtensions.SignalModel.equation_9_71
#print axioms Incentives.LimitsExtensions.SignalModel.equation_9_71_printed_false
#print axioms Incentives.LimitsExtensions.SignalModel.neg_of_tendsto_zero
#print axioms Incentives.LimitsExtensions.SignalModel.claim_9_inada_printed_false
#print axioms Incentives.LimitsExtensions.SignalModel.claim_9_assumptions_inconsistent
#print axioms Incentives.LimitsExtensions.SignalModel.equation_9_72_73
#print axioms Incentives.LimitsExtensions.SignalModel.signalExample
#print axioms Incentives.LimitsExtensions.SignalModel.signalExample_facts
#print axioms Incentives.LimitsExtensions.CostFn
#print axioms Incentives.LimitsExtensions.CostFn.mk
#print axioms Incentives.LimitsExtensions.CostFn.zero
#print axioms Incentives.LimitsExtensions.CostFn.cont
#print axioms Incentives.LimitsExtensions.CostFn.deriv
#print axioms Incentives.LimitsExtensions.CostFn.pos
#print axioms Incentives.LimitsExtensions.CostFn.mono
#print axioms Incentives.LimitsExtensions.CostFn.unbounded
#print axioms Incentives.LimitsExtensions.outputFor
#print axioms Incentives.LimitsExtensions.CostFn.strictMonoOn
#print axioms Incentives.LimitsExtensions.CostFn.outputFor_spec
#print axioms Incentives.LimitsExtensions.CostFn.outputFor_cost
#print axioms Incentives.LimitsExtensions.CostFn.cost_nonneg
#print axioms Incentives.LimitsExtensions.CostFn.outputFor_deriv
#print axioms Incentives.LimitsExtensions.CostModel
#print axioms Incentives.LimitsExtensions.CostModel.mk
#print axioms Incentives.LimitsExtensions.CostModel.S
#print axioms Incentives.LimitsExtensions.CostModel.S'
#print axioms Incentives.LimitsExtensions.CostModel.CL
#print axioms Incentives.LimitsExtensions.CostModel.CL'
#print axioms Incentives.LimitsExtensions.CostModel.CH
#print axioms Incentives.LimitsExtensions.CostModel.CH'
#print axioms Incentives.LimitsExtensions.CostModel.ν
#print axioms Incentives.LimitsExtensions.CostModel.surplus
#print axioms Incentives.LimitsExtensions.CostModel.costL
#print axioms Incentives.LimitsExtensions.CostModel.costH
#print axioms Incentives.LimitsExtensions.CostModel.cost_lt
#print axioms Incentives.LimitsExtensions.CostModel.ν_pos
#print axioms Incentives.LimitsExtensions.CostModel.ν_lt
#print axioms Incentives.LimitsExtensions.CostModel.attainL
#print axioms Incentives.LimitsExtensions.CostModel.attainH
#print axioms Incentives.LimitsExtensions.CostContract
#print axioms Incentives.LimitsExtensions.CostContract.mk
#print axioms Incentives.LimitsExtensions.CostContract.tL
#print axioms Incentives.LimitsExtensions.CostContract.xL
#print axioms Incentives.LimitsExtensions.CostContract.tH
#print axioms Incentives.LimitsExtensions.CostContract.xH
#print axioms Incentives.LimitsExtensions.CostModel.Feasible
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.mk
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.xL_nonneg
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.xH_nonneg
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.equation_9_74
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.equation_9_75
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.equation_9_76
#print axioms Incentives.LimitsExtensions.CostModel.Feasible.equation_9_77
#print axioms Incentives.LimitsExtensions.CostModel.payoff
#print axioms Incentives.LimitsExtensions.CostModel.claim_9_equal_rents
#print axioms Incentives.LimitsExtensions.CostModel.netL
#print axioms Incentives.LimitsExtensions.CostModel.netH
#print axioms Incentives.LimitsExtensions.CostModel.firstBest_exists
#print axioms Incentives.LimitsExtensions.CostModel.claim_9_cost_observation
#print axioms Incentives.LimitsExtensions.CostModel.equation_9_78_81
#print axioms Incentives.LimitsExtensions.CostModel.claim_9_both_observed
#print axioms Incentives.LimitsExtensions.linear_costFn
#print axioms Incentives.LimitsExtensions.ofBasic
#print axioms Incentives.LimitsExtensions.claim_9_cost_beats_output
#print axioms Incentives.LimitsExtensions.ErrorLaw
#print axioms Incentives.LimitsExtensions.ErrorLaw.mk
#print axioms Incentives.LimitsExtensions.ErrorLaw.G
#print axioms Incentives.LimitsExtensions.ErrorLaw.g
#print axioms Incentives.LimitsExtensions.ErrorLaw.b
#print axioms Incentives.LimitsExtensions.ErrorLaw.b_pos
#print axioms Incentives.LimitsExtensions.ErrorLaw.cont
#print axioms Incentives.LimitsExtensions.ErrorLaw.below
#print axioms Incentives.LimitsExtensions.ErrorLaw.above
#print axioms Incentives.LimitsExtensions.ErrorLaw.deriv
#print axioms Incentives.LimitsExtensions.ErrorLaw.dens_pos
#print axioms Incentives.LimitsExtensions.ErrorLaw.hazard
#print axioms Incentives.LimitsExtensions.ErrorLaw.strictMonoOn
#print axioms Incentives.LimitsExtensions.ErrorLaw.mem_unit
#print axioms Incentives.LimitsExtensions.ErrorLaw.pos_iff
#print axioms Incentives.LimitsExtensions.ErrorLaw.lt_one_iff
#print axioms Incentives.LimitsExtensions.slack
#print axioms Incentives.LimitsExtensions.TrembleFeasible
#print axioms Incentives.LimitsExtensions.TrembleFeasible.mk
#print axioms Incentives.LimitsExtensions.TrembleFeasible.qe_nonneg
#print axioms Incentives.LimitsExtensions.TrembleFeasible.qi_nonneg
#print axioms Incentives.LimitsExtensions.TrembleFeasible.equation_9_83
#print axioms Incentives.LimitsExtensions.trembleValue
#print axioms Incentives.LimitsExtensions.mistakeLoss
#print axioms Incentives.LimitsExtensions.reducedValue
#print axioms Incentives.LimitsExtensions.equation_9_82
#print axioms Incentives.LimitsExtensions.trembleValue_eq
#print axioms Incentives.LimitsExtensions.trembleContract
#print axioms Incentives.LimitsExtensions.trembleContract_facts
#print axioms Incentives.LimitsExtensions.mistakeLoss_nonneg
#print axioms Incentives.LimitsExtensions.claim_9_mistakeLoss_pos
#print axioms Incentives.LimitsExtensions.trembleValue_le
#print axioms Incentives.LimitsExtensions.trembleCost
#print axioms Incentives.LimitsExtensions.weight_mem
#print axioms Incentives.LimitsExtensions.reducedValue_eq
#print axioms Incentives.LimitsExtensions.proposition_9_8_exists
#print axioms Incentives.LimitsExtensions.tremble_optimal
#print axioms Incentives.LimitsExtensions.proposition_9_8
#print axioms Incentives.LimitsExtensions.equation_9_85
#print axioms Incentives.LimitsExtensions.claim_9_trembling_interior
#print axioms Incentives.LimitsExtensions.claim_9_trembling_corner
#print axioms Incentives.LimitsExtensions.claim_9_slack_sign
#print axioms Incentives.LimitsExtensions.claim_9_trembling_distortion
#print axioms Incentives.LimitsExtensions.claim_9_inefficient_no_error
#print axioms Incentives.LimitsExtensions.footnote_9_25
#print axioms Incentives.LimitsExtensions.uniformError
#print axioms Incentives.LimitsExtensions.uniformError_hazard
#print axioms Incentives.LimitsExtensions.claim_9_uniform_slack
#print axioms Incentives.LimitsExtensions.sqrtTremble_bounds
#print axioms Incentives.LimitsExtensions.proposition_9_8_printed_false
#print axioms Incentives.LimitsExtensions.claim_9_trembling_printed_false
#print axioms Incentives.LimitsExtensions.proposition_9_8_instance
#print axioms Incentives.LimitsExtensions.OrderedMenu
#print axioms Incentives.LimitsExtensions.OrderedMenu.mk
#print axioms Incentives.LimitsExtensions.OrderedMenu.N
#print axioms Incentives.LimitsExtensions.OrderedMenu.t
#print axioms Incentives.LimitsExtensions.OrderedMenu.q
#print axioms Incentives.LimitsExtensions.OrderedMenu.C
#print axioms Incentives.LimitsExtensions.OrderedMenu.q_nonneg
#print axioms Incentives.LimitsExtensions.OrderedMenu.ordered
#print axioms Incentives.LimitsExtensions.OrderedMenu.incentive
#print axioms Incentives.LimitsExtensions.OrderedMenu.spence_mirrlees
#print axioms Incentives.LimitsExtensions.LocalMove
#print axioms Incentives.LimitsExtensions.SearchPath
#print axioms Incentives.LimitsExtensions.OrderedMenu.payoff
#print axioms Incentives.LimitsExtensions.OrderedMenu.claim_9_single_peaked
#print axioms Incentives.LimitsExtensions.OrderedMenu.claim_9_satisficing
#print axioms Incentives.LimitsExtensions.OrderedMenu.satisficingMenu
#print axioms Incentives.LimitsExtensions.claim_9_tatonnement_linear
#print axioms Incentives.LimitsExtensions.claim_9_satisficing_stuck
#print axioms Incentives.LimitsExtensions.LearningPlan
#print axioms Incentives.LimitsExtensions.LearningPlan.mk
#print axioms Incentives.LimitsExtensions.LearningPlan.learn
#print axioms Incentives.LimitsExtensions.LearningPlan.optL
#print axioms Incentives.LimitsExtensions.LearningPlan.optH
#print axioms Incentives.LimitsExtensions.LearningContract
#print axioms Incentives.LimitsExtensions.LearningContract.mk
#print axioms Incentives.LimitsExtensions.LearningContract.options
#print axioms Incentives.LimitsExtensions.LearningContract.plan
#print axioms Incentives.LimitsExtensions.LearningPlan.Available
#print axioms Incentives.LimitsExtensions.learnerPayoff
#print axioms Incentives.LimitsExtensions.learningValue
#print axioms Incentives.LimitsExtensions.LearningFeasible
#print axioms Incentives.LimitsExtensions.LearningFeasible.mk
#print axioms Incentives.LimitsExtensions.LearningFeasible.nonneg
#print axioms Incentives.LimitsExtensions.LearningFeasible.available
#print axioms Incentives.LimitsExtensions.LearningFeasible.best
#print axioms Incentives.LimitsExtensions.LearningFeasible.accept
#print axioms Incentives.LimitsExtensions.meanCost
#print axioms Incentives.LimitsExtensions.qMean
#print axioms Incentives.LimitsExtensions.informedSurplus
#print axioms Incentives.LimitsExtensions.uninformedSurplus
#print axioms Incentives.LimitsExtensions.planSurplus
#print axioms Incentives.LimitsExtensions.meanCost_mem
#print axioms Incentives.LimitsExtensions.qMean_spec
#print axioms Incentives.LimitsExtensions.claim_9_uninformed_output
#print axioms Incentives.LimitsExtensions.equation_9_92
#print axioms Incentives.LimitsExtensions.uninformedSurplus_eq
#print axioms Incentives.LimitsExtensions.claim_9_information_value
#print axioms Incentives.LimitsExtensions.planSurplus_le
#print axioms Incentives.LimitsExtensions.value_add_payoff
#print axioms Incentives.LimitsExtensions.residualOptions
#print axioms Incentives.LimitsExtensions.residualPlan
#print axioms Incentives.LimitsExtensions.residualPlan_facts
#print axioms Incentives.LimitsExtensions.residual_payoff
#print axioms Incentives.LimitsExtensions.claim_9_residual_schedule
#print axioms Incentives.LimitsExtensions.learningValue_le
#print axioms Incentives.LimitsExtensions.claim_9_information_gathering
#print axioms Incentives.LimitsExtensions.claim_9_information_optimal
