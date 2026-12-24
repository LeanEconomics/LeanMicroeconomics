/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte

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
