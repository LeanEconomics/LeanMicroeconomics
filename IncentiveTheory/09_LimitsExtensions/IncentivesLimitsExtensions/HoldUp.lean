/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.LimitedLiability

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
