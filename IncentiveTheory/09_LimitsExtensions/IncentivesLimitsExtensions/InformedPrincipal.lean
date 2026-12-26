/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte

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
