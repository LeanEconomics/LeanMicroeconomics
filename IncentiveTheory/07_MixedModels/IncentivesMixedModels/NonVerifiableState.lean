/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.EffortThenScreening

/-!
# Moral hazard followed by non-verifiability (Section 7.4)

Laffont and Martimort, pp. 285-288. A risk-averse agent chooses an unobservable effort; then both
parties observe the cost `θ`, which no court can verify.

* `pureMoralHazard_optimal_iff`: the optimal contract when `θ` is verifiable, (7.72)-(7.75), for all
  feasible contracts;
* `claim_7_no_contract`: without a contract the agent exerts no effort (hold-up);
* `RevelationGame`: the game of Figure 7.8; `equation_7_76_7_81`: under (7.76)-(7.81) truth is a
  strictly dominant report for the agent, and truth by both is the unique Nash equilibrium for each
  `θ`, also in mixed strategies;
* `claim_7_sets_nonempty`: the sets `E` and `F` of Figure 7.7 are not empty;
* `claim_7_nonverifiability`: non-verifiability costs nothing beyond moral hazard.

Corrections.
* (7.75): `Ū^MH < 0` needs `ν₀ > 0`; for `ν₀ = 0` this rent is zero.
* p. 288: the pair `(t̂₂, q̂₂)` has to satisfy (7.77), (7.78) and (7.80), not (7.81).
* p. 287: signing no contract is dominated iff `Δν(W* - W̄*)` exceeds the cost of the moral hazard
  contract; (7.63) is not enough (`claim_7_no_contract_printed_false`).
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

namespace MixedModel

variable (M : MixedModel)

/-! ### Pure moral hazard -/

/-- **(7.72), (7.73)** (Laffont-Martimort, p. 286): the contracts in rents that make the agent exert
effort and that he accepts, when `θ` is verifiable. -/
def EffortFeasible (U : Utility) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (K.Ue ∈ U.transfers ∧ K.Ui ∈ U.transfers) ∧
    U.u K.Ue - U.u K.Ui ≥ M.reward ∧
    0 ≤ M.effort.p1 * U.u K.Ue + (1 - M.effort.p1) * U.u K.Ui - M.effort.psi

/-- The moral hazard contract: first-best outputs and the rents (7.74), (7.75). -/
noncomputable def hazardContract (U : Utility) : RentContract ℝ :=
  ⟨U.h (M.effort.psi + (1 - M.effort.p1) * M.reward), M.qL,
    U.h (M.effort.psi - M.effort.p1 * M.reward), M.qH⟩

/-- The two utility levels of the moral hazard contract are attainable. -/
def LevelsAttained (U : Utility) : Prop :=
  M.effort.psi + (1 - M.effort.p1) * M.reward ∈ U.levels ∧
    M.effort.psi - M.effort.p1 * M.reward ∈ U.levels

theorem effortFeasible_iff (U : Utility) (K : RentContract ℝ) : M.EffortFeasible U K ↔
    (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ M.effort.IncentiveFeasible U 0 ⟨K.Ue, K.Ui⟩ := by
  have h := M.effort.level_ic_iff (v := (⟨K.Ue, K.Ui⟩ : Pair).map U.u)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ Iff.rfl
  exact h.symm

theorem hazardContract_eq (U : Utility) :
    (⟨(M.hazardContract U).Ue, (M.hazardContract U).Ui⟩ : Pair) =
      M.effort.bindingContract U 0 := by
  simp only [hazardContract, Binary.bindingContract, Binary.binding, Pair.map, reward, zero_add]

/-- **The optimal contract of pure moral hazard** (Laffont-Martimort, p. 286). For a risk-averse
agent with `u(0) = 0`, among all contracts that satisfy (7.72) and (7.73), the only optimal one has
the first-best outputs and the rents (7.74), (7.75). -/
theorem pureMoralHazard_optimal_iff {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U)
    (K : RentContract ℝ) :
    IsBest (M.EffortFeasible U) (M.payoff true) K ↔ K = M.hazardContract U := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hb : (M.effort.binding 0).InSet U.levels := by
    simp only [Binary.binding, zero_add]; exact hl
  obtain ⟨c1, c2, -⟩ := Binary.proposition_4_4 hU hb
  have hf : M.EffortFeasible U (M.hazardContract U) := by
    rw [effortFeasible_iff, hazardContract_eq]
    exact ⟨⟨M.qL_spec.1, M.qH_spec.1⟩, c1.1⟩
  have key : ∀ x, M.EffortFeasible U x → M.payoff true x ≤ M.payoff true (M.hazardContract U) ∧
      (M.payoff true (M.hazardContract U) ≤ M.payoff true x → x = M.hazardContract U) := by
    intro x hx
    obtain ⟨hq, hi⟩ := (M.effortFeasible_iff U x).1 hx
    have h1 := c1.2 _ hi
    rw [← hazardContract_eq] at h1
    simp only [Pair.mean] at h1
    have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hq.1) p1.le
    have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hq.2) p2.le
    have e1 : (M.hazardContract U).qe = M.qL := rfl
    have e2 : (M.hazardContract U).qi = M.qH := rfl
    simp only [payoff, Binary.prob, ↓reduceIte, e1, e2]
    refine ⟨by linarith, fun hw => ?_⟩
    have d1 : x.qe = M.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (M.surplusL_concave.max_strict M.qL_spec hq.1 hne) p1
      linarith
    have d2 : x.qi = M.qH := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (M.surplusH_concave.max_strict M.qH_spec hq.2 hne) p2
      linarith
    have d3 := c2 ⟨x.Ue, x.Ui⟩ ⟨hi, fun c' hc' => by
      refine le_trans ?_ (c1.2 _ hc')
      rw [← hazardContract_eq]
      simp only [Pair.mean]
      linarith⟩
    rw [← hazardContract_eq] at d3
    obtain ⟨Ue, qe, Ui, qi⟩ := x
    simp only [Pair.mk.injEq] at d1 d2 d3
    rw [d1, d2, d3.1, d3.2]
    rfl
  constructor
  · exact fun h => (key K h.1).2 (h.2 _ hf)
  · rintro rfl
    exact ⟨hf, fun x hx => (key x hx).1⟩

/-- **(7.74), (7.75)** (Laffont-Martimort, p. 286), at every optimal contract: (7.72) and (7.73)
bind; `U^MH = h(ψ + (1 - ν₁)ψ/Δν) > 0`; `Ū^MH = h(ψ - ν₁ψ/Δν)` is negative iff `ν₀ > 0` and zero iff
`ν₀ = 0`; the outputs are first best. -/
theorem equation_7_74_7_75 {U : Utility} (hU : U.RiskAverse) (hn : U.Normalized)
    (hl : M.LevelsAttained U) {K : RentContract ℝ}
    (h : IsBest (M.EffortFeasible U) (M.payoff true) K) :
    (U.u K.Ue - U.u K.Ui = M.reward ∧
        M.effort.p1 * U.u K.Ue + (1 - M.effort.p1) * U.u K.Ui - M.effort.psi = 0) ∧
      (K.Ue = U.h (M.effort.psi + (1 - M.effort.p1) * M.reward) ∧ 0 < K.Ue) ∧
      (K.Ui = U.h (M.effort.psi - M.effort.p1 * M.reward) ∧ (K.Ui < 0 ↔ 0 < M.effort.p0) ∧
        (K.Ui = 0 ↔ M.effort.p0 = 0)) ∧ K.qe = M.qL ∧ K.qi = M.qH := by
  rw [(M.pureMoralHazard_optimal_iff hU hl K).1 h]
  have hx := M.dp_mul_reward
  have hr := M.reward_pos
  rw [Binary.dp] at hx
  have e : M.effort.psi - M.effort.p1 * M.reward = -(M.effort.p0 * M.reward) := by linarith
  have h1 := U.h_lt_iff hn.zero_level hl.1
  have h2 := U.h_lt_iff hl.2 hn.zero_level
  have h3 := U.h_lt_iff hn.zero_level hl.2
  rw [hn.h_zero] at h1 h2 h3
  have a : 0 < M.effort.psi + (1 - M.effort.p1) * M.reward :=
    add_pos M.effort.psi_pos (mul_pos (sub_pos.2 M.effort.p1_lt_one) hr)
  have i1 : (M.hazardContract U).Ui < 0 ↔ 0 < M.effort.p0 := by
    change U.h _ < 0 ↔ _
    rw [h2, e, neg_lt_zero, mul_pos_iff_of_pos_right hr]
  refine ⟨?_, ⟨rfl, h1.2 a⟩, ⟨rfl, i1, ?_⟩, rfl, rfl⟩
  · simp only [hazardContract, U.u_h _ hl.1, U.u_h _ hl.2]
    exact ⟨by ring, by ring⟩
  · constructor
    · intro h0
      by_contra hne
      have := i1.2 (lt_of_le_of_ne M.effort.p0_nonneg (Ne.symm hne))
      linarith
    · intro h0
      change U.h _ = 0
      rw [e, h0, zero_mul, neg_zero, hn.h_zero]

/-- **(7.75) as printed is false for `ν₀ = 0`** (Laffont-Martimort, p. 286): the low rent is then
zero. The utility is logarithmic. -/
theorem equation_7_75_printed_false : ∃ M : MixedModel, ∃ U : Utility, U.RiskAverse ∧
    U.Normalized ∧ M.LevelsAttained U ∧ (M.hazardContract U).Ui = 0 := by
  let M := sqrtMixedZero 1 one_pos
  have hl : M.LevelsAttained logUtility := ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨M, logUtility, logUtility_riskAverse, logUtility_normalized, hl, ?_⟩
  exact (M.equation_7_74_7_75 logUtility_riskAverse logUtility_normalized hl
    ((M.pureMoralHazard_optimal_iff logUtility_riskAverse hl _).2 rfl)).2.2.1.2.2.2 rfl

/-- **Effort observable or not** (Laffont-Martimort, p. 285). If effort were observable, the
principal would get `ν₁ W* + (1 - ν₁) W̄* - h(ψ)`. With unobservable effort his payoff is
`ν₁ W* + (1 - ν₁) W̄*` minus the second-best cost of Chapter 4, which is strictly less. -/
theorem claim_7_hazard_payoff {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U) :
    M.payoff true (M.hazardContract U) = M.effort.p1 * M.surplusL M.qL +
        (1 - M.effort.p1) * M.surplusH M.qH - M.effort.secondBestCost U 0 ∧
      U.h M.effort.psi < M.effort.secondBestCost U 0 := by
  have hb : (M.effort.binding 0).InSet U.levels := by
    simp only [Binary.binding, zero_add]; exact hl
  have h1 := (Binary.equation_4_34 hU hb).1
  rw [zero_add] at h1
  refine ⟨?_, h1⟩
  rw [Binary.secondBestCost_eq, ← hazardContract_eq]
  simp only [payoff, Pair.mean, Binary.prob, ↓reduceIte, hazardContract]
  ring

/-- **The moral hazard contract and adverse selection** (Laffont-Martimort, p. 287). If the agent
alone knew `θ`, the contract with the rents `U`, `Ū` and the first-best outputs would be truthful
iff `Δθ q̄* ≤ U - Ū ≤ Δθ q*`. -/
theorem claim_7_hazard_truthful (U Ub : ℝ) :
    (U ≥ Ub + M.Δθ * M.qH ∧ Ub ≥ U - M.Δθ * M.qL) ↔
      M.Δθ * M.qH ≤ U - Ub ∧ U - Ub ≤ M.Δθ * M.qL := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### No contract: the hold-up problem -/

/-- **Ex post bargaining** (Laffont-Martimort, p. 287). When the principal makes a
take-it-or-leave-it offer `(t, q)` to an agent whose cost `θ` he observes, and the agent accepts
every offer with a nonnegative rent, the only best offer is the first-best output with a zero rent.
-/
theorem claim_7_ex_post_offer {t q : ℝ} (hq : 0 ≤ q) :
    (0 ≤ t - M.θL * q → M.S q - t ≤ M.surplusL M.qL ∧
      (M.S q - t = M.surplusL M.qL ↔ q = M.qL ∧ t = M.θL * M.qL)) ∧
    (0 ≤ t - M.θH * q → M.S q - t ≤ M.surplusH M.qH ∧
      (M.S q - t = M.surplusH M.qH ↔ q = M.qH ∧ t = M.θH * M.qH)) := by
  constructor
  · intro h
    have h1 := M.qL_spec.2 _ hq
    simp only [surplusL] at h1
    refine ⟨by simp only [surplusL]; linarith, fun he => ?_, ?_⟩
    · have e : q = M.qL := by
        by_contra hne
        have := M.surplusL_concave.max_strict M.qL_spec hq hne
        simp only [surplusL] at this he; linarith
      rw [e] at h he
      simp only [surplusL] at he
      exact ⟨e, by linarith⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    have h1 := M.qH_spec.2 _ hq
    simp only [surplusH] at h1
    refine ⟨by simp only [surplusH]; linarith, fun he => ?_, ?_⟩
    · have e : q = M.qH := by
        by_contra hne
        have := M.surplusH_concave.max_strict M.qH_spec hq hne
        simp only [surplusH] at this he; linarith
      rw [e] at h he
      simp only [surplusH] at he
      exact ⟨e, by linarith⟩
    · rintro ⟨rfl, rfl⟩; rfl

/-- The principal's payoff when no contract is signed: first-best trade at the probability `ν₀`. -/
noncomputable def noContractPayoff : ℝ :=
  M.effort.p0 * M.surplusL M.qL + (1 - M.effort.p0) * M.surplusH M.qH

/-- **The hold-up problem** (Laffont-Martimort, p. 287). Without a contract the agent anticipates a
zero rent for each cost, and strictly prefers no effort. The principal's payoff is then
`ν₀ W* + (1 - ν₀) W̄*`. The moral hazard contract is strictly better iff `Δν(W* - W̄*)` exceeds
its cost `ν₁ U^MH + (1 - ν₁) Ū^MH`. -/
theorem claim_7_no_contract {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U) :
    (M.planValue U.u ⟨0, M.qL, 0, M.qH⟩ true id < M.planValue U.u ⟨0, M.qL, 0, M.qH⟩ false id) ∧
      M.payoff false ⟨0, M.qL, 0, M.qH⟩ = M.noContractPayoff ∧
      (M.noContractPayoff < M.payoff true (M.hazardContract U) ↔
        M.effort.secondBestCost U 0 < M.effort.dp * (M.surplusL M.qL - M.surplusH M.qH)) := by
  have hψ := M.effort.psi_pos
  refine ⟨?_, ?_, ?_⟩
  · simp only [planValue, rentOf, id, Binary.disutility, Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp only [payoff, noContractPayoff, Binary.prob, Bool.false_eq_true, ↓reduceIte, sub_zero]
  · rw [(M.claim_7_hazard_payoff hU hl).1, noContractPayoff, Binary.dp]
    constructor <;> intro h <;> linarith

/-- **p. 287 needs more than (7.63)**: in this example effort is socially optimal, but signing no
contract is strictly better for the principal than the moral hazard contract, although `u` satisfies
all assumptions. The utility is logarithmic, `ψ = 6/50`. -/
theorem claim_7_no_contract_printed_false : ∃ M : MixedModel, ∃ U : Utility, U.RiskAverse ∧
    U.Normalized ∧ M.LevelsAttained U ∧ M.EffortEfficient ∧
      M.payoff true (M.hazardContract U) < M.noContractPayoff := by
  have h : (0 : ℝ) < 6 / 50 := by norm_num
  obtain ⟨a1, a2, -, -, a5, a6, a7, a8⟩ := sqrtMixed_values h
  let M := sqrtMixed (6 / 50) h
  have hl : M.LevelsAttained logUtility := ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨M, logUtility, logUtility_riskAverse, logUtility_normalized, hl, a8.2 (by norm_num), ?_⟩
  have e1 : M.qL = 1 := a1
  have e2 : M.qH = 1 / 4 := a2
  have e5 : M.reward = 4 * (6 / 50) := a5
  have e6 : M.surplusL 1 = 1 := a6
  have e7 : M.surplusH (1 / 4) = 1 / 2 := a7
  have q0 : M.effort.p0 = 1 / 4 := rfl
  have q1 : M.effort.p1 = 1 / 2 := rfl
  have q2 : M.effort.psi = 6 / 50 := rfl
  have b1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 25 by norm_num)
  have b2 := Real.add_one_le_exp (-(3 / 25) : ℝ)
  simp only [payoff, noContractPayoff, hazardContract, Binary.prob, ↓reduceIte, e1, e2, e5, e6, e7,
    q0, q1, q2, logUtility]
  rw [show (6 / 50 + (1 - 1 / 2) * (4 * (6 / 50)) : ℝ) = 9 / 25 by norm_num,
    show (6 / 50 - 1 / 2 * (4 * (6 / 50)) : ℝ) = -(3 / 25) by norm_num]
  linarith

end MixedModel

/-! ### The game of Figure 7.8 -/

/-- **The game of Figure 7.8** (Laffont-Martimort, p. 288): the pairs (transfer, output) after the
reports "both `θ`", "both `θ̄`", "agent `θ̄`, principal `θ`" (`t1`, `q1`) and "agent `θ`, principal
`θ̄`" (`t2`, `q2`). -/
structure RevelationGame where
  /-- The transfer when both report the low cost. -/
  tL : ℝ
  /-- The output when both report the low cost. -/
  qL : ℝ
  /-- The transfer when both report the high cost. -/
  tH : ℝ
  /-- The output when both report the high cost. -/
  qH : ℝ
  /-- The transfer `t̂₁`. -/
  t1 : ℝ
  /-- The output `q̂₁`. -/
  q1 : ℝ
  /-- The transfer `t̂₂`. -/
  t2 : ℝ
  /-- The output `q̂₂`. -/
  q2 : ℝ

namespace RevelationGame

variable (G : RevelationGame)

/-- The outcome after the agent's report `a` and the principal's report `p` (`true` for the low
cost). -/
def outcome : Bool → Bool → ℝ × ℝ
  | true, true => (G.tL, G.qL)
  | false, false => (G.tH, G.qH)
  | false, true => (G.t1, G.q1)
  | true, false => (G.t2, G.q2)

/-- The agent's rent at the cost `θ`. -/
def rent (θ : ℝ) (a p : Bool) : ℝ := (G.outcome a p).1 - θ * (G.outcome a p).2

/-- The principal's payoff. -/
def profit (S : ℝ → ℝ) (a p : Bool) : ℝ := S (G.outcome a p).2 - (G.outcome a p).1

/-- A Nash equilibrium of the game at the cost `θ`. -/
def IsNash (S : ℝ → ℝ) (θ : ℝ) (a p : Bool) : Prop :=
  (∀ a', G.rent θ a' p ≤ G.rent θ a p) ∧ ∀ p', G.profit S a p' ≤ G.profit S a p

/-- Expected value of a function of the reports when they are `true` with probabilities `x` and `y`.
-/
def mix (f : Bool → Bool → ℝ) (x y : ℝ) : ℝ :=
  x * (y * f true true + (1 - y) * f true false) +
    (1 - x) * (y * f false true + (1 - y) * f false false)

/-- A Nash equilibrium in mixed strategies, for a utility `u` of the agent and `v` of the principal.
-/
def IsMixedNash (S u v : ℝ → ℝ) (θ x y : ℝ) : Prop :=
  (x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1) ∧
    (∀ x' ∈ Set.Icc (0 : ℝ) 1, mix (fun a p => u (G.rent θ a p)) x' y ≤
      mix (fun a p => u (G.rent θ a p)) x y) ∧
    ∀ y' ∈ Set.Icc (0 : ℝ) 1, mix (fun a p => v (G.profit S a p)) x y' ≤
      mix (fun a p => v (G.profit S a p)) x y

/-- **(7.76)-(7.81)** (Laffont-Martimort, p. 288). -/
structure Truthful (S : ℝ → ℝ) (θL θH : ℝ) : Prop where
  equation_7_76 : G.tL - θL * G.qL > G.t1 - θL * G.q1
  equation_7_77 : S G.qL - G.tL > S G.q2 - G.t2
  equation_7_78 : G.tH - θH * G.qH > G.t2 - θH * G.q2
  equation_7_79 : S G.qH - G.tH > S G.q1 - G.t1
  equation_7_80 : G.tH - θL * G.qH < G.t2 - θL * G.q2
  equation_7_81 : G.tL - θH * G.qL < G.t1 - θH * G.q1

/-- **The game implements truth** (Laffont-Martimort, p. 288). Under (7.76)-(7.81), for each cost
the truthful report is strictly dominant for the agent, and truthful reports by both are the only
Nash equilibrium. They are also the only equilibrium in mixed strategies, for all strictly
increasing utilities of the two parties. -/
theorem equation_7_76_7_81 {S : ℝ → ℝ} {θL θH : ℝ} (h : G.Truthful S θL θH) :
    ((∀ p, G.rent θL false p < G.rent θL true p) ∧ ∀ p, G.rent θH true p < G.rent θH false p) ∧
      ((∀ a p, G.IsNash S θL a p ↔ a = true ∧ p = true) ∧
        ∀ a p, G.IsNash S θH a p ↔ a = false ∧ p = false) ∧
      ∀ u v : ℝ → ℝ, StrictMono u → StrictMono v →
        (∀ x y, G.IsMixedNash S u v θL x y ↔ x = 1 ∧ y = 1) ∧
        ∀ x y, G.IsMixedNash S u v θH x y ↔ x = 0 ∧ y = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have dL : ∀ p, G.rent θL false p < G.rent θL true p := Bool.forall_bool.2 ⟨h5, h1⟩
  have dH : ∀ p, G.rent θH true p < G.rent θH false p := Bool.forall_bool.2 ⟨h3, h6⟩
  have pL : G.profit S true false < G.profit S true true := h2
  have pH : G.profit S false true < G.profit S false false := h4
  refine ⟨⟨dL, dH⟩, ⟨fun a p => ⟨fun hn => ?_, ?_⟩, fun a p => ⟨fun hn => ?_, ?_⟩⟩,
    fun u v hu hv => ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_⟩⟩⟩
  · cases a
    · exact absurd (hn.1 true) (not_le.2 (dL p))
    · cases p
      · exact absurd (hn.2 true) (not_le.2 pL)
      · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Bool.forall_bool.2 ⟨(dL true).le, le_rfl⟩, Bool.forall_bool.2 ⟨pL.le, le_rfl⟩⟩
  · cases a
    · cases p
      · exact ⟨rfl, rfl⟩
      · exact absurd (hn.2 false) (not_le.2 pH)
    · exact absurd (hn.1 false) (not_le.2 (dH p))
  · rintro ⟨rfl, rfl⟩
    exact ⟨Bool.forall_bool.2 ⟨le_rfl, (dH false).le⟩, Bool.forall_bool.2 ⟨le_rfl, pH.le⟩⟩
  · rintro ⟨⟨⟨x0, x1⟩, y0, y1⟩, ha, hp⟩
    have a1 := hu (dL true)
    have a2 := hu (dL false)
    have k := ha 1 ⟨zero_le_one, le_rfl⟩
    simp only [mix] at k
    have ex : x = 1 := by
      by_contra hne
      have hx : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne x1 hne)
      have g : 0 < y * (u (G.rent θL true true) - u (G.rent θL false true)) +
          (1 - y) * (u (G.rent θL true false) - u (G.rent θL false false)) := by
        rcases y0.eq_or_lt with rfl | hy
        · linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hy (sub_pos.2 a1))
            (mul_nonneg (sub_nonneg.2 y1) (sub_pos.2 a2).le)
      nlinarith [mul_pos hx g]
    refine ⟨ex, ?_⟩
    have k' := hp 1 ⟨zero_le_one, le_rfl⟩
    simp only [mix, ex] at k'
    by_contra hne
    have := mul_pos (sub_pos.2 (lt_of_le_of_ne y1 hne)) (sub_pos.2 (hv pL))
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩, fun x' hx => ?_, fun y' hy => ?_⟩
    · have := mul_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 (hu (dL true))).le
      simp only [mix]; linarith
    · have := mul_nonneg (sub_nonneg.2 hy.2) (sub_pos.2 (hv pL)).le
      simp only [mix]; linarith
  · rintro ⟨⟨⟨x0, x1⟩, y0, y1⟩, ha, hp⟩
    have a1 := hu (dH true)
    have a2 := hu (dH false)
    have k := ha 0 ⟨le_rfl, zero_le_one⟩
    simp only [mix] at k
    have ex : x = 0 := by
      by_contra hne
      have hx : 0 < x := lt_of_le_of_ne x0 (Ne.symm hne)
      have g : 0 < y * (u (G.rent θH false true) - u (G.rent θH true true)) +
          (1 - y) * (u (G.rent θH false false) - u (G.rent θH true false)) := by
        rcases y0.eq_or_lt with rfl | hy
        · linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hy (sub_pos.2 a1))
            (mul_nonneg (sub_nonneg.2 y1) (sub_pos.2 a2).le)
      nlinarith [mul_pos hx g]
    refine ⟨ex, ?_⟩
    have k' := hp 0 ⟨le_rfl, zero_le_one⟩
    simp only [mix, ex] at k'
    by_contra hne
    have := mul_pos (lt_of_le_of_ne y0 (Ne.symm hne)) (sub_pos.2 (hv pH))
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, fun x' hx => ?_, fun y' hy => ?_⟩
    · have := mul_nonneg hx.1 (sub_pos.2 (hu (dH false))).le
      simp only [mix]; linarith
    · have := mul_nonneg hy.1 (sub_pos.2 (hv pH)).le
      simp only [mix]; linarith

end RevelationGame

namespace MixedModel

variable (M : MixedModel)

/-- **The sets `E` and `F` are not empty** (Laffont-Martimort, p. 288), "we let the reader check".
For every contract with the first-best outputs and rents `U > Ū`, if `q* > 0`, there are punishments
`(t̂₁, q̂₁)` with (7.76), (7.79), (7.81) and `(t̂₂, q̂₂)` with (7.77), (7.78), (7.80), with
nonnegative outputs. -/
theorem claim_7_sets_nonempty {U Ub : ℝ} (hU : Ub < U) (hq : 0 < M.qL) :
    ∃ t1 q1 t2 q2 : ℝ, 0 ≤ q1 ∧ 0 ≤ q2 ∧
      (⟨U + M.θL * M.qL, M.qL, Ub + M.θH * M.qH, M.qH, t1, q1, t2, q2⟩ :
        RevelationGame).Truthful M.S M.θL M.θH := by
  have hD := M.Δθ_pos
  have hW := M.surplus_gap.2.2
  set ε := min (M.Δθ * M.qL) (U - Ub) / 2 with hε
  have m0 : 0 < min (M.Δθ * M.qL) (U - Ub) := lt_min (mul_pos hD hq) (sub_pos.2 hU)
  have m1 : ε < M.Δθ * M.qL := by linarith [min_le_left (M.Δθ * M.qL) (U - Ub)]
  have m2 : ε < U - Ub := by linarith [min_le_right (M.Δθ * M.qL) (U - Ub)]
  have m3 : 0 < ε := by linarith
  obtain ⟨b, hb, hb'⟩ := M.attain
  set c := M.S b - M.S' b * b with hc
  have hk : 0 < M.θH - M.S' b := by linarith [M.θ_lt]
  -- `S(q) - θ̄ q` is below any level for large `q`
  set q2 := max (M.qH + (ε + 1) / M.Δθ)
    ((c - Ub + ε + |M.surplusL M.qL - U| + 1) / (M.θH - M.S' b)) with hq2
  have q2a : M.qH + (ε + 1) / M.Δθ ≤ q2 := le_max_left _ _
  have q2b : c - Ub + ε + |M.surplusL M.qL - U| + 1 ≤ q2 * (M.θH - M.S' b) :=
    (div_le_iff₀ hk).1 (le_max_right _ _)
  have q20 : 0 ≤ q2 := (add_nonneg M.qH_spec.1 (div_pos (by linarith) hD).le).trans q2a
  have q2c : M.Δθ * M.qH + (ε + 1) ≤ M.Δθ * q2 := by
    have := mul_le_mul_of_nonneg_left q2a hD.le
    rwa [mul_add, mul_div_cancel₀ _ hD.ne'] at this
  have q2d : M.S q2 ≤ c + M.S' b * q2 := by
    have := M.surplus.concaveFn.le_tangent hb q20
    rw [hc]; linarith
  have q2e := neg_abs_le (M.surplusL M.qL - U)
  refine ⟨U - ε, 0, M.θH * q2 + Ub - ε, q2, le_rfl, q20, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; linarith
  · simp only [surplusL] at q2b q2e ⊢; linarith
  · simp only; linarith
  · simp only [M.surplus.zero]
    simp only [surplusH] at hW; linarith
  · simp only [Δθ] at q2c ⊢; linarith
  · simp only [Δθ] at m1 ⊢; linarith

/-- **An upper bound for every mechanism** (Laffont-Martimort, p. 285). Whatever game is played
after the cost is known, let it lead to the transfer `t(θ)` and the output `q(θ)`. If the agent
anticipates this and finds effort at least as good as no effort, and accepts, the principal's payoff
is at most that of the moral hazard contract. -/
theorem claim_7_mechanism_bound {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U)
    {t q : Bool → ℝ} (hq : ∀ θ, 0 ≤ q θ)
    (ht : t true - M.θL * q true ∈ U.transfers ∧ t false - M.θH * q false ∈ U.transfers)
    (heff : M.effort.p0 * U.u (t true - M.θL * q true) +
        (1 - M.effort.p0) * U.u (t false - M.θH * q false) ≤
      M.effort.p1 * U.u (t true - M.θL * q true) +
        (1 - M.effort.p1) * U.u (t false - M.θH * q false) - M.effort.psi)
    (hpc : 0 ≤ M.effort.p1 * U.u (t true - M.θL * q true) +
        (1 - M.effort.p1) * U.u (t false - M.θH * q false) - M.effort.psi) :
    M.effort.p1 * (M.S (q true) - t true) + (1 - M.effort.p1) * (M.S (q false) - t false) ≤
      M.payoff true (M.hazardContract U) := by
  have hb := ((M.pureMoralHazard_optimal_iff hU hl _).2 rfl).2
    ⟨t true - M.θL * q true, q true, t false - M.θH * q false, q false⟩
    ⟨⟨hq _, hq _⟩, ht, by
      change M.reward ≤ _
      rw [reward, div_le_iff₀ M.effort.dp_pos, Binary.dp]; linarith, hpc⟩
  refine le_trans (le_of_eq ?_) hb
  simp only [payoff, surplusL, surplusH, Binary.prob, ↓reduceIte]
  ring

/-- **Non-verifiability costs nothing beyond moral hazard** (Laffont-Martimort, pp. 285-288). For a
risk-averse agent, and `q* > 0`, there is a game of the form of Figure 7.8 in which, for each cost,
truthful reports are the unique Nash equilibrium, and whose equilibrium outcomes are those of the
optimal moral hazard contract. Anticipating them, the agent accepts and is willing to exert
effort. By `claim_7_mechanism_bound` no mechanism gives the principal more. -/
theorem claim_7_nonverifiability {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U)
    (hq : 0 < M.qL) : ∃ G : RevelationGame, (0 ≤ G.q1 ∧ 0 ≤ G.q2) ∧
      (∀ a p, G.IsNash M.S M.θL a p ↔ a = true ∧ p = true) ∧
      (∀ a p, G.IsNash M.S M.θH a p ↔ a = false ∧ p = false) ∧
      M.EffortFeasible U ⟨G.rent M.θL true true, G.qL, G.rent M.θH false false, G.qH⟩ ∧
      M.effort.p1 * G.profit M.S true true + (1 - M.effort.p1) * G.profit M.S false false =
        M.payoff true (M.hazardContract U) := by
  have hbest := (M.pureMoralHazard_optimal_iff hU hl _).2 rfl
  have hlt : (M.hazardContract U).Ui < (M.hazardContract U).Ue := by
    refine (U.h_lt_iff hl.2 hl.1).2 ?_
    have := M.reward_pos
    linarith
  obtain ⟨t1, q1, t2, q2, h1, h2, hT⟩ := M.claim_7_sets_nonempty hlt hq
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := RevelationGame.equation_7_76_7_81 _ hT
  refine ⟨_, ⟨h1, h2⟩, n1, n2, ?_, ?_⟩
  · simp only [RevelationGame.rent, RevelationGame.outcome, add_sub_cancel_right]
    exact hbest.1
  · simp only [RevelationGame.profit, RevelationGame.outcome, payoff, surplusL, surplusH,
      Binary.prob, ↓reduceIte]
    simp only [hazardContract]
    ring

/-- The hypotheses of this section hold in an example: `S(q) = 2√q` and a logarithmic utility. -/
theorem nonverifiability_instance : 0 < (sqrtMixed (1 / 20) (by norm_num)).qL ∧
    logUtility.RiskAverse ∧ logUtility.Normalized ∧
    (sqrtMixed (1 / 20) (by norm_num)).LevelsAttained logUtility := by
  refine ⟨?_, logUtility_riskAverse, logUtility_normalized, Set.mem_univ _, Set.mem_univ _⟩
  rw [(sqrtMixed_values (ψ := 1 / 20) (by norm_num)).1]
  exact one_pos

end MixedModel

end Incentives.MixedModels
