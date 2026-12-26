/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Quadratic

/-!
# Vertical integration and incentives

Laffont and Martimort, Section 5.3.5 (pp. 216-219). A maintenance effort raises the value of an
asset by `V`, which goes to the owner of the asset and cannot be shared. The agent also chooses a
productive effort with a verifiable return. One effort costs `ψ₁`, both cost `ψ₂ > 2 ψ₁`.

* `Ownership.principal`, `Ownership.agent`: the two problems as models of Chapter 4, with the
  disutility `ψ₁` and with the disutility `ψ₂ - ψ₁` and the reservation utility `ψ₁`.
* `Ownership.equation_5_70`, `equation_5_71_5_74`, `equation_5_75`: the least costs under each
  ownership and the rule for the productive effort.
* `Ownership.claim_5_costlier`: productive effort is dearer when the agent owns the asset.
* `Ownership.equation_5_76_5_77` and `Ownership.claim_5_high_powered`: incentives are higher powered
  when the agent owns the asset, for every convex inverse utility and not only for small `r`.
* `Ownership.claim_5_agent_owns`: the agent should own the asset if `V` is large.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The technology of p. 216; the two efforts are substitutes. -/
structure Ownership where
  /-- The probability of the high return without the productive effort. -/
  p0 : ℝ
  /-- The probability of the high return with the productive effort. -/
  p1 : ℝ
  /-- The disutility of one effort. -/
  psi1 : ℝ
  /-- The disutility of both efforts. -/
  psi2 : ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt : p0 < p1
  p1_lt : p1 < 1
  psi1_pos : 0 < psi1
  substitutes : 2 * psi1 < psi2

namespace Ownership

variable (O : Ownership)

/-- The principal owns the asset: the agent does not maintain it, and the productive effort costs
`ψ₁`. -/
def principal : Binary where
  p0 := O.p0
  p1 := O.p1
  psi := O.psi1
  p0_nonneg := O.p0_nonneg
  p0_lt_p1 := O.p0_lt
  p1_lt_one := O.p1_lt
  psi_pos := O.psi1_pos

/-- The agent owns the asset and maintains it: the productive effort costs `ψ₂ - ψ₁` more, and the
utility before this cost must reach `ψ₁`. -/
def agent : Binary where
  p0 := O.p0
  p1 := O.p1
  psi := O.psi2 - O.psi1
  p0_nonneg := O.p0_nonneg
  p0_lt_p1 := O.p0_lt
  p1_lt_one := O.p1_lt
  psi_pos := by linarith [O.substitutes, O.psi1_pos]

/-- The agent's income from the transfers and from his asset. -/
def income (V : ℝ) (t : Pair) : Pair := t.map fun x => x + V

/-- The transfers that induce the productive effort of an agent who owns the asset and maintains it:
(5.71) and (5.72). -/
def AgentFeasible (U : Utility) (V : ℝ) (t : Pair) : Prop :=
  (income V t).InSet U.transfers ∧
    ((income V t).map U.u).mean O.p0 - O.psi1 ≤ ((income V t).map U.u).mean O.p1 - O.psi2 ∧
    0 ≤ ((income V t).map U.u).mean O.p1 - O.psi2

/-- The optimal transfers under the agent's ownership, p. 217. -/
noncomputable def agentContract (U : Utility) (V : ℝ) : Pair :=
  (O.agent.bindingContract U O.psi1).map fun x => x - V

variable {O} {U : Utility} {V r : ℝ}

theorem agentFeasible_iff {t : Pair} :
    O.AgentFeasible U V t ↔ O.agent.IncentiveFeasible U O.psi1 (income V t) := by
  unfold AgentFeasible Binary.IncentiveFeasible Binary.IC Binary.PC
  refine and_congr_right fun _ => and_congr ?_ ?_ <;> simp only [agent] <;>
    constructor <;> intro h <;> linarith

theorem income_agentContract : income V (O.agentContract U V) =
    O.agent.bindingContract U O.psi1 := by
  ext <;> simp [income, agentContract, Pair.map]

theorem income_mean (V p : ℝ) (t : Pair) : (income V t).mean p = t.mean p + V := by
  simp only [income, Pair.map, Pair.mean]; ring

/-- **Equation (5.70)** (Laffont-Martimort, p. 217): when the principal owns the asset, the
productive effort costs `ψ₁ + r ψ₁²/2 + r ψ₁² π₁ (1 - π₁)/(2 Δπ²)`; the first term is printed as
`ψ₁²`. It is induced iff the benefit `Δπ ΔS` covers this cost. -/
theorem equation_5_70 (hr : 0 < r) (hrange : O.p0 / (O.p1 - O.p0) * O.psi1 ≤ 1 / r) (S : Pair) :
    let B := O.principal
    let C := O.psi1 + r * O.psi1 ^ 2 / 2 +
      r * O.psi1 ^ 2 * (O.p1 * (1 - O.p1)) / (2 * (O.p1 - O.p0) ^ 2)
    B.IsCostMin (quadUtility r hr) 0 (B.bindingContract (quadUtility r hr) 0) ∧
      B.secondBestCost (quadUtility r hr) 0 = C ∧
      ((∃ c, B.IsSecondBest (quadUtility r hr) 0 S true c) ↔
        C ≤ (O.p1 - O.p0) * (S.hi - S.lo)) := by
  intro B C
  obtain ⟨h1, h2⟩ := equation_4_37 hr B hrange
  have hn := quadUtility_normalized hr
  refine ⟨h1, h2, ?_⟩
  have h3 := (Binary.second_best_effort hn.zero_level h1 S).1
  rw [hn.h_zero, sub_zero, ← Binary.secondBestCost_eq, h2] at h3
  exact h3

/-- **Equations (5.71)-(5.73)** (Laffont-Martimort, p. 217): when the agent owns the asset and
maintains it, exactly one contract induces the productive effort at the least cost, the two
constraints bind, and the expected transfer is `C₂^SB - V`. -/
theorem equation_5_71_5_73 (hU : U.RiskAverse) (hb : (O.agent.binding O.psi1).InSet U.levels) :
    O.AgentFeasible U V (O.agentContract U V) ∧
      (∀ t, O.AgentFeasible U V t → (O.agentContract U V).mean O.p1 ≤ t.mean O.p1) ∧
      (∀ t, O.AgentFeasible U V t → t.mean O.p1 ≤ (O.agentContract U V).mean O.p1 →
        t = O.agentContract U V) ∧
      (O.agentContract U V).mean O.p1 = O.agent.secondBestCost U O.psi1 - V := by
  obtain ⟨h1, h2, -⟩ := Binary.proposition_4_4 hU hb
  have e : ∀ t : Pair, t.mean O.p1 = (income V t).mean O.agent.p1 - V := fun t => by
    rw [income_mean]; simp [agent]
  refine ⟨?_, fun t ht => ?_, fun t ht hc => ?_, ?_⟩
  · rw [agentFeasible_iff, income_agentContract]; exact h1.1
  · have := h1.2 _ (agentFeasible_iff.1 ht)
    rw [e, e t, income_agentContract]; linarith
  · have h3 := h2 (income V t) ⟨agentFeasible_iff.1 ht, fun c hc' => by
      have := h1.2 c hc'
      rw [e, e (O.agentContract U V), income_agentContract] at hc
      linarith⟩
    ext
    · have := congrArg Pair.hi h3
      simp only [income, Pair.map] at this
      simp only [agentContract, Pair.map]; linarith
    · have := congrArg Pair.lo h3
      simp only [income, Pair.map] at this
      simp only [agentContract, Pair.map]; linarith
  · rw [e, income_agentContract]; rfl

/-- **Equation (5.74)** (Laffont-Martimort, p. 217): the cost `C₂^SB` with quadratic inverse
utility; the first term is `ψ₂`, printed as `ψ₂²`. -/
theorem equation_5_74 (hr : 0 < r) : O.agent.secondBestCost (quadUtility r hr) O.psi1 =
    O.psi2 + r * O.psi2 ^ 2 / 2 +
      r * (O.psi2 - O.psi1) ^ 2 * (O.p1 * (1 - O.p1)) / (2 * (O.p1 - O.p0) ^ 2) := by
  have hd := (sub_pos.2 O.p0_lt).ne'
  simp only [Binary.secondBestCost, quadUtility]
  rw [quad_cost]
  simp only [agent, Binary.dp]
  field_simp; ring

/-- **Maintenance** (pp. 216-217): if `V` is at least the agent's highest income at the optimal
contract, an owner who neglects the asset gets no more than the reservation utility, with or without
the productive effort. So the deviations that (5.71)-(5.72) leave out are not profitable. -/
theorem claim_5_maintenance (hn : U.Normalized) (hb : (O.agent.binding O.psi1).InSet U.levels)
    (hV : U.h (O.agent.binding O.psi1).hi ≤ V)
    (ht : (O.agentContract U V).InSet U.transfers) (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) : ((O.agentContract U V).map U.u).mean p - c ≤ 0 := by
  have h1 : (O.agentContract U V).hi ≤ 0 := sub_nonpos.2 hV
  have h2 : (O.agentContract U V).lo ≤ 0 := by
    have := (U.h_lt_iff hb.2 hb.1).2 (O.agent.binding_lt O.psi1)
    change U.h (O.agent.binding O.psi1).lo - V ≤ 0; linarith
  have u1 := U.u_strictMono.monotoneOn ht.1 hn.1 h1
  have u2 := U.u_strictMono.monotoneOn ht.2 hn.1 h2
  rw [hn.2] at u1 u2
  have a := mul_nonpos_of_nonneg_of_nonpos hp0 u1
  have b := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp1) u2
  simp only [Pair.map, Pair.mean]; linarith

/-- **Equation (5.75)** (Laffont-Martimort, p. 217): without the productive effort, the agent who
owns and maintains the asset accepts a wage if and only if it is at least `h(ψ₁) - V`; and the
principal prefers to induce the productive effort iff `Δπ ΔS ≥ C₂^SB - h(ψ₁)`. -/
theorem equation_5_75 (hl : O.psi1 ∈ U.levels) (S : Pair) :
    (∀ t, t + V ∈ U.transfers → (0 ≤ U.u (t + V) - O.psi1 ↔ U.h O.psi1 - V ≤ t)) ∧
      (S.mean O.p0 - (U.h O.psi1 - V) ≤
          S.mean O.p1 - (O.agent.secondBestCost U O.psi1 - V) ↔
        O.agent.secondBestCost U O.psi1 - U.h O.psi1 ≤ (O.p1 - O.p0) * (S.hi - S.lo)) := by
  constructor
  · intro t ht
    have := U.h_le_iff hl (U.u_mem _ ht)
    rw [U.h_u _ ht] at this
    constructor
    · intro h; linarith [this.2 (by linarith)]
    · intro h; linarith [this.1 (by linarith)]
  · have := S.mean_sub_mean O.p1 O.p0
    constructor <;> intro h <;> linarith

/-- **Productive effort is dearer under the agent's ownership** (p. 218):
`C₂^SB - C₁^FB > C₁^SB`, for the quadratic inverse utility and every `r > 0`. -/
theorem claim_5_costlier (hr : 0 < r) :
    O.psi1 + r * O.psi1 ^ 2 / 2 +
        r * O.psi1 ^ 2 * (O.p1 * (1 - O.p1)) / (2 * (O.p1 - O.p0) ^ 2) <
      O.agent.secondBestCost (quadUtility r hr) O.psi1 - (quadUtility r hr).h O.psi1 := by
  rw [equation_5_74 hr]
  have h1 := O.psi1_pos
  have h2 := O.substitutes
  have hk : 0 < O.p1 * (1 - O.p1) / (2 * (O.p1 - O.p0) ^ 2) :=
    div_pos (mul_pos (O.p0_nonneg.trans_lt O.p0_lt) (sub_pos.2 O.p1_lt))
      (mul_pos two_pos (pow_pos (sub_pos.2 O.p0_lt) 2))
  have q1 : O.psi1 ^ 2 < (O.psi2 - O.psi1) ^ 2 := by nlinarith
  have q2 : (2 * O.psi1) ^ 2 < O.psi2 ^ 2 := by nlinarith
  have k1 := mul_pos (mul_pos hr (sub_pos.2 q1)) hk
  have k2 := mul_pos hr (sub_pos.2 q2)
  have k3 := mul_pos hr (pow_pos h1 2)
  simp only [quadUtility]
  rw [mul_div_assoc (r * O.psi1 ^ 2), mul_div_assoc (r * (O.psi2 - O.psi1) ^ 2)]
  linarith

/-- **Equations (5.76)-(5.77)** (Laffont-Martimort, p. 218): the power of incentives under the two
ownership structures. -/
theorem equation_5_76_5_77 (hr : 0 < r) :
    (O.agentContract (quadUtility r hr) V).hi - (O.agentContract (quadUtility r hr) V).lo =
        (O.psi2 - O.psi1) / (O.p1 - O.p0) * (1 + r * ((1 - 2 * O.p0) * O.psi2 -
          (1 - 2 * O.p1) * O.psi1) / (2 * (O.p1 - O.p0))) ∧
      (O.principal.bindingContract (quadUtility r hr) 0).hi -
          (O.principal.bindingContract (quadUtility r hr) 0).lo =
        O.psi1 / (O.p1 - O.p0) * (1 + r * (1 - 2 * O.p0) * O.psi1 / (2 * (O.p1 - O.p0))) := by
  have hd := (sub_pos.2 O.p0_lt).ne'
  constructor <;> simp only [agentContract, Binary.bindingContract, Binary.binding, Pair.map, agent,
    principal, Binary.dp, quadUtility] <;> field_simp <;> ring

/-- **Higher-powered incentives under the agent's ownership** (p. 218): for every convex inverse
utility, in particular for every `r` and not only for small `r`, the difference between the two
payments is larger when the agent owns the asset. -/
theorem claim_5_high_powered (hb : (O.agent.binding O.psi1).InSet U.levels)
    (hb' : (O.principal.binding 0).InSet U.levels) :
    (O.principal.bindingContract U 0).hi - (O.principal.bindingContract U 0).lo <
      (O.agentContract U V).hi - (O.agentContract U V).lo := by
  have h1 := O.psi1_pos
  have h2 := O.substitutes
  have hd := sub_pos.2 O.p0_lt
  have hq := sub_pos.2 O.p1_lt
  have c1 := O.principal.binding_lt 0
  have c2 := O.agent.binding_lt O.psi1
  have s1 : O.psi1 / (O.p1 - O.p0) < (O.psi2 - O.psi1) / (O.p1 - O.p0) :=
    div_lt_div_of_pos_right (by linarith) hd
  have e1 : (O.principal.binding 0).hi - (O.principal.binding 0).lo = O.psi1 / (O.p1 - O.p0) := by
    simp only [Binary.binding, principal, Binary.dp]; ring
  have e2 : (O.agent.binding O.psi1).hi - (O.agent.binding O.psi1).lo =
      (O.psi2 - O.psi1) / (O.p1 - O.p0) := by
    simp only [Binary.binding, agent, Binary.dp]; ring
  have hhi : (O.principal.binding 0).hi < (O.agent.binding O.psi1).hi := by
    have := mul_lt_mul_of_pos_left s1 hq
    simp only [Binary.binding, principal, agent, Binary.dp]; linarith
  have m1 := (U.h_lt_iff hb'.1 hb.1).2 hhi
  have m2 := (U.h_lt_iff hb'.2 hb'.1).2 c1
  suffices h : U.h (O.principal.binding 0).hi - U.h (O.principal.binding 0).lo <
      U.h (O.agent.binding O.psi1).hi - U.h (O.agent.binding O.psi1).lo by
    change U.h (O.principal.binding 0).hi - U.h (O.principal.binding 0).lo <
      (U.h (O.agent.binding O.psi1).hi - V) - (U.h (O.agent.binding O.psi1).lo - V)
    linarith
  obtain ⟨l1, l2⟩ := hb
  obtain ⟨l3, l4⟩ := hb'
  generalize (O.principal.binding 0).hi = x' at *
  generalize (O.principal.binding 0).lo = x at *
  generalize (O.agent.binding O.psi1).hi = y' at *
  generalize (O.agent.binding O.psi1).lo = y at *
  rcases le_or_gt y x with hyx | hyx
  · have := (U.h_le_iff l2 l4).2 hyx
    linarith
  · -- the chord of the longer interval, further to the right, is steeper
    have k1 := U.h_convex.secant_mono l4 l3 l1 c1.ne' (c1.trans hhi).ne' hhi.le
    have k2 := U.h_convex.secant_mono l1 l4 l2 (c1.trans hhi).ne c2.ne hyx.le
    have k3 : (U.h y' - U.h x) / (y' - x) = (U.h x - U.h y') / (x - y') := by
      rw [← neg_sub (U.h x), ← neg_sub x, neg_div_neg_eq]
    have k4 : (U.h y' - U.h y) / (y' - y) = (U.h y - U.h y') / (y - y') := by
      rw [← neg_sub (U.h y), ← neg_sub y, neg_div_neg_eq]
    have k5 : (U.h x' - U.h x) / (x' - x) ≤ (U.h y' - U.h y) / (y' - y) := by
      rw [k4]; exact (k1.trans k3.le).trans k2
    have k6 : 0 < (U.h x' - U.h x) / (x' - x) := div_pos (sub_pos.2 m2) (sub_pos.2 c1)
    have k7 : (U.h x' - U.h x) / (x' - x) * (x' - x) = U.h x' - U.h x :=
      div_mul_cancel₀ _ (sub_pos.2 c1).ne'
    have k8 : (U.h y' - U.h y) / (y' - y) * (y' - y) = U.h y' - U.h y :=
      div_mul_cancel₀ _ (sub_pos.2 c2).ne'
    have k9 := mul_lt_mul_of_pos_left (by linarith : x' - x < y' - y) k6
    have k10 := mul_le_mul_of_nonneg_right k5 (sub_pos.2 c2).le
    linarith

/-- **The agent should own the asset when `V` is large** (p. 218). If `V` exceeds the cost `C₂^SB`,
the principal's payoff (5.73) or (5.75) under the agent's ownership exceeds what he gets when he
owns the asset, whatever productive effort he then induces. -/
theorem claim_5_agent_owns (hn : U.Normalized)
    (hb : (O.agent.binding O.psi1).InSet U.levels)
    (hb' : (O.principal.binding 0).InSet U.levels)
    (hV : O.agent.secondBestCost U O.psi1 < V) (S : Pair) :
    max (S.mean O.p1 - O.principal.secondBestCost U 0) (S.mean O.p0) <
      max (S.mean O.p1 - (O.agent.secondBestCost U O.psi1 - V))
        (S.mean O.p0 - (U.h O.psi1 - V)) := by
  have h1 := O.psi1_pos
  have h2 := O.substitutes
  -- both costs exceed the first-best cost
  obtain ⟨a1, a2⟩ := O.agent.binding_between O.psi1
  have hm : O.psi1 + O.agent.psi ∈ U.levels := U.mem_of_between hb.2 hb.1 a1.le a2.le
  obtain ⟨a3, a4⟩ := O.principal.binding_between 0
  have hm' : 0 + O.principal.psi ∈ U.levels := U.mem_of_between hb'.2 hb'.1 a3.le a4.le
  have hl1 : O.psi1 ∈ U.levels := by simpa [principal] using hm'
  have j1 : U.h (O.psi1 + O.agent.psi) ≤ O.agent.secondBestCost U O.psi1 := by
    have := (U.jensen_pair O.agent.p1_pos.le O.agent.p1_lt_one.le hb).2
    rwa [Binary.binding_mean] at this
  have j2 : U.h (0 + O.principal.psi) ≤ O.principal.secondBestCost U 0 := by
    have := (U.jensen_pair O.principal.p1_pos.le O.principal.p1_lt_one.le hb').2
    rwa [Binary.binding_mean] at this
  have j3 : U.h O.psi1 < U.h (O.psi1 + O.agent.psi) :=
    (U.h_lt_iff hl1 hm).2 (by linarith [O.agent.psi_pos])
  have j4 : 0 < U.h (0 + O.principal.psi) := by
    have := (U.h_lt_iff hn.zero_level hm').2 (by linarith [O.principal.psi_pos])
    rwa [hn.h_zero] at this
  exact max_lt_max (by linarith) (by linarith)

/-- An instance of the assumptions: `π₀ = 1/4`, `π₁ = 1/2`, `ψ₁ = 1`, `ψ₂ = 3`, `r = 1/50`; the
utility levels of both problems and, for `V = 8`, the transfers of the agent who owns the asset are
in the domain of the utility function. -/
noncomputable def example1 : Ownership where
  p0 := 1 / 4
  p1 := 1 / 2
  psi1 := 1
  psi2 := 3
  p0_nonneg := by norm_num
  p0_lt := by norm_num
  p1_lt := by norm_num
  psi1_pos := by norm_num
  substitutes := by norm_num

theorem example1_levels (hr : (0 : ℝ) < 1 / 50) :
    (example1.agent.binding example1.psi1).InSet (quadUtility (1 / 50) hr).levels ∧
      (example1.principal.binding 0).InSet (quadUtility (1 / 50) hr).levels ∧
      (quadUtility (1 / 50) hr).h (example1.agent.binding example1.psi1).hi ≤ 8 ∧
      (example1.agentContract (quadUtility (1 / 50) hr) 8).InSet
        (quadUtility (1 / 50) hr).transfers := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [example1, agent, principal, agentContract, Binary.bindingContract, Binary.binding,
      Binary.dp, Pair.map, quadUtility, Set.mem_Ici] <;> norm_num

end Ownership

end Incentives.MoralHazardConstraints
