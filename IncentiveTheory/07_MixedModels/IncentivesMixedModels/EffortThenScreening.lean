/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.RiskAversion
import IncentivesRentExtraction.BasicModel

/-!
# Moral hazard followed by adverse selection (Sections 7.3.1 and 7.3.2)

Laffont and Martimort, pp. 280-283. The agent first chooses an effort that raises the probability of
the low cost `θ`, then learns his cost, then reports it. Contracts are written in rents,
`K = (U, q, Ū, q̄)`.

* `strategy_iff`: effort followed by a truthful report beats every joint plan of effort and reports
  iff (7.66), (7.67) and the effort constraint (7.68) hold; `mixed_revelation`: every mechanism can
  be replaced by such a contract;
* `equation_7_63`, `firstBest_bound`: the first best;
* `proposition_7_3`: with a risk-neutral agent the residual-claimant contract attains it, also for a
  risk-averse principal; `claim_7_risk_averse_no_firstBest`: with a risk-averse agent nothing does.

Correction. In Proposition 7.3 "before risk aversion" should read "before adverse selection".
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

/-- **The model** (Laffont-Martimort, p. 281): the surplus function and the two costs of the basic
model, and an effort that raises the probability of the low cost from `ν₀ = p0` to `ν₁ = p1` at the
disutility `ψ`. -/
structure MixedModel where
  /-- The principal's surplus. -/
  S : ℝ → ℝ
  /-- The marginal surplus. -/
  S' : ℝ → ℝ
  /-- The low cost. -/
  θL : ℝ
  /-- The high cost. -/
  θH : ℝ
  /-- The effort technology. -/
  effort : Binary
  surplus : SurplusFn S S'
  θL_pos : 0 < θL
  θ_lt : θL < θH
  attain : ∃ b, 0 < b ∧ S' b < θL

/-- An example: `S(q) = 2√q`, costs `1` and `2`, probabilities `1/4` and `1/2`. -/
noncomputable def sqrtMixed (ψ : ℝ) (h : 0 < ψ) : MixedModel where
  S := fun q => 2 * √q
  S' := fun q => 1 / √q
  θL := 1
  θH := 2
  effort := ⟨1 / 4, 1 / 2, ψ, by norm_num, by norm_num, by norm_num, h⟩
  surplus := sqrtSurplus.1
  θL_pos := one_pos
  θ_lt := by norm_num
  attain := sqrtSurplus.2.2.exists_lt one_pos

/-- The same example with effort necessary for a low cost: `ν₀ = 0`. -/
noncomputable def sqrtMixedZero (ψ : ℝ) (h : 0 < ψ) : MixedModel where
  S := fun q => 2 * √q
  S' := fun q => 1 / √q
  θL := 1
  θH := 2
  effort := ⟨0, 1 / 2, ψ, le_rfl, by norm_num, by norm_num, h⟩
  surplus := sqrtSurplus.1
  θL_pos := one_pos
  θ_lt := by norm_num
  attain := sqrtSurplus.2.2.exists_lt one_pos

namespace MixedModel

variable (M : MixedModel)

/-- The pure adverse selection model when the agent exerts effort. -/
def base : BasicModel :=
  ⟨M.S, M.S', M.θL, M.θH, M.effort.p1, M.surplus, M.θL_pos, M.θ_lt, M.effort.p1_pos,
    M.effort.p1_lt_one, M.attain⟩

/-- The cost difference. -/
def Δθ : ℝ := M.θH - M.θL

/-- The first-best output `q*` at the low cost. -/
noncomputable def qL : ℝ := output M.S M.θL

/-- The first-best output `q̄*` at the high cost. -/
noncomputable def qH : ℝ := output M.S M.θH

/-- The surplus at the low cost. -/
def surplusL (q : ℝ) : ℝ := M.S q - M.θL * q

/-- The surplus at the high cost. -/
def surplusH (q : ℝ) : ℝ := M.S q - M.θH * q

/-- The reward `ψ/Δν` for a low cost that makes effort worthwhile. -/
noncomputable def reward : ℝ := M.effort.psi / M.effort.dp

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem reward_pos : 0 < M.reward := div_pos M.effort.psi_pos M.effort.dp_pos

theorem dp_mul_reward : M.effort.dp * M.reward = M.effort.psi :=
  mul_div_cancel₀ _ M.effort.dp_pos.ne'

theorem qL_spec : OutputMax M.surplusL M.qL := M.base.qL_spec

theorem qH_spec : OutputMax M.surplusH M.qH := M.base.qH_spec

theorem surplusL_eq (q : ℝ) : M.surplusL q = M.surplusH q + M.Δθ * q := by
  simp only [surplusL, surplusH, Δθ]; ring

theorem surplusL_concave : ConcaveFn M.surplusL fun q => M.S' q - M.θL := M.surplus.net M.θL

theorem surplusH_concave : ConcaveFn M.surplusH fun q => M.S' q - M.θH := M.surplus.net M.θH

theorem qH_le_qL : M.qH ≤ M.qL := M.base.claim_2_firstBest_order.1

/-- The surplus difference lies between `Δθ q̄*` and `Δθ q*`; and `W̄* ≥ 0`. -/
theorem surplus_gap : M.Δθ * M.qH ≤ M.surplusL M.qL - M.surplusH M.qH ∧
    M.surplusL M.qL - M.surplusH M.qH ≤ M.Δθ * M.qL ∧ 0 ≤ M.surplusH M.qH := by
  have h1 := M.qL_spec.2 _ M.qH_spec.1
  have h2 := M.qH_spec.2 _ M.qL_spec.1
  have h3 := M.qH_spec.2 0 le_rfl
  rw [M.surplusL_eq M.qH] at h1
  have h4 := M.surplusL_eq M.qL
  have h5 : M.surplusH 0 = 0 := by simp [surplusH, M.surplus.zero]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Strategies of the agent -/

/-- The rent of an agent with the low (`true`) or high (`false`) cost who reports the low or the
high cost. -/
def rentOf (K : RentContract ℝ) : Bool → Bool → ℝ
  | true, true => K.Ue
  | true, false => K.Ui + M.Δθ * K.qi
  | false, true => K.Ue - M.Δθ * K.qe
  | false, false => K.Ui

/-- The expected utility of the plan "effort `e`, then report `r(θ)`", with utility `u` of the rent.
-/
def planValue (u : ℝ → ℝ) (K : RentContract ℝ) (e : Bool) (r : Bool → Bool) : ℝ :=
  M.effort.prob e * u (M.rentOf K true (r true)) +
    (1 - M.effort.prob e) * u (M.rentOf K false (r false)) - M.effort.disutility e

/-- **Joint deviations** (Laffont-Martimort, pp. 281-283). Exerting effort and reporting truthfully
is a best plan, among all combinations of an effort and a report for each cost, iff the adverse
selection constraints (7.66) and (7.67) and the effort constraint `u(U) - u(Ū) ≥ ψ/Δν` hold. Risk
neutrality (`u = id`) gives (7.68), a risk-averse agent (7.72). -/
theorem strategy_iff {u : ℝ → ℝ} (hu : StrictMono u) (K : RentContract ℝ) :
    (∀ e r, M.planValue u K e r ≤ M.planValue u K true id) ↔
      K.Ue ≥ K.Ui + M.Δθ * K.qi ∧ K.Ui ≥ K.Ue - M.Δθ * K.qe ∧ u K.Ue - u K.Ui ≥ M.reward := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hd := M.effort.dp_pos
  have hψ := M.dp_mul_reward
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h true fun _ => false
      simp only [planValue, rentOf, id] at this
      have h1 : M.effort.prob true * u (K.Ui + M.Δθ * K.qi) ≤ M.effort.prob true * u K.Ue := by
        linarith
      exact hu.le_iff_le.1 (le_of_mul_le_mul_left h1 p1)
    · have := h true fun _ => true
      simp only [planValue, rentOf, id] at this
      have h1 : (1 - M.effort.prob true) * u (K.Ue - M.Δθ * K.qe) ≤
          (1 - M.effort.prob true) * u K.Ui := by linarith
      exact hu.le_iff_le.1 (le_of_mul_le_mul_left h1 p2)
    · have := h false id
      simp only [planValue, rentOf, id, Binary.prob, Binary.disutility, ↓reduceIte,
        Bool.false_eq_true] at this
      refine le_of_mul_le_mul_left ?_ hd
      rw [hψ, Binary.dp]; linarith
  · rintro ⟨h1, h2, h3⟩ e r
    have a1 : u (M.rentOf K true (r true)) ≤ u K.Ue := by
      cases r true
      · exact hu.monotone h1
      · exact le_rfl
    have a2 : u (M.rentOf K false (r false)) ≤ u K.Ui := by
      cases r false
      · exact le_rfl
      · exact hu.monotone h2
    have b := M.effort.prob_mem e
    have k1 := mul_le_mul_of_nonneg_left a1 b.1
    have k2 := mul_le_mul_of_nonneg_left a2 (sub_pos.2 b.2).le
    have k3 := mul_le_mul_of_nonneg_left h3 hd.le
    rw [hψ, Binary.dp] at k3
    cases e
    · simp only [planValue, rentOf, id, Binary.prob, Binary.disutility, ↓reduceIte,
        Bool.false_eq_true] at k1 k2 ⊢
      linarith
    · simp only [planValue, rentOf, id, Binary.prob, Binary.disutility, ↓reduceIte] at k1 k2 ⊢
      linarith

/-- **The revelation principle** (Laffont-Martimort, p. 281). Take any mechanism with messages `m`,
transfers `t(m)` and outputs `q(m)`, and a plan "effort, then message `a(θ)`" that is best for the
agent among all plans. The contract in rents with the same transfers and outputs satisfies the
three constraints of `strategy_iff`, and gives the agent the same expected utility. -/
theorem mixed_revelation {Msg : Type*} {u : ℝ → ℝ} (hu : StrictMono u) (t q : Msg → ℝ)
    (a : Bool → Msg)
    (hbest : ∀ e (b : Bool → Msg),
      M.effort.prob e * u (t (b true) - M.θL * q (b true)) +
          (1 - M.effort.prob e) * u (t (b false) - M.θH * q (b false)) - M.effort.disutility e ≤
        M.effort.prob true * u (t (a true) - M.θL * q (a true)) +
          (1 - M.effort.prob true) * u (t (a false) - M.θH * q (a false)) -
            M.effort.disutility true) :
    let K : RentContract ℝ := ⟨t (a true) - M.θL * q (a true), q (a true),
      t (a false) - M.θH * q (a false), q (a false)⟩
    K.Ue ≥ K.Ui + M.Δθ * K.qi ∧ K.Ui ≥ K.Ue - M.Δθ * K.qe ∧ u K.Ue - u K.Ui ≥ M.reward := by
  intro K
  refine (M.strategy_iff hu K).1 fun e r => ?_
  have h1 : M.rentOf K true (r true) = t (a (r true)) - M.θL * q (a (r true)) := by
    cases r true
    · simp only [rentOf, K, Δθ]; ring
    · rfl
  have h2 : M.rentOf K false (r false) = t (a (r false)) - M.θH * q (a (r false)) := by
    cases r false
    · rfl
    · simp only [rentOf, K, Δθ]; ring
  have := hbest e fun θ => a (r θ)
  rw [planValue, h1, h2]
  exact this

/-! ### The first best -/

/-- The principal's expected payoff from the contract `K` when the agent's effort is `e`. -/
def payoff (e : Bool) (K : RentContract ℝ) : ℝ :=
  M.effort.prob e * (M.surplusL K.qe - K.Ue) + (1 - M.effort.prob e) * (M.surplusH K.qi - K.Ui)

/-- The first-best value with effort, `ν₁ W* + (1 - ν₁) W̄* - ψ`, for a risk-neutral agent. -/
noncomputable def firstBestValue : ℝ :=
  M.effort.p1 * M.surplusL M.qL + (1 - M.effort.p1) * M.surplusH M.qH - M.effort.psi

/-- **(7.63)** (Laffont-Martimort, p. 282): the condition under which effort is socially optimal. -/
def EffortEfficient : Prop :=
  M.effort.psi < M.effort.dp * (M.surplusL M.qL - M.surplusH M.qH)

/-- **(7.63)**: it says that the first-best value with effort exceeds the one without, and that the
reward `ψ/Δν` is below `W* - W̄*`. Then `ψ/Δν < Δθ q*`, and `0 < q*`. -/
theorem equation_7_63 :
    (M.EffortEfficient ↔ M.effort.p0 * M.surplusL M.qL + (1 - M.effort.p0) * M.surplusH M.qH <
      M.firstBestValue) ∧
    (M.EffortEfficient ↔ M.reward < M.surplusL M.qL - M.surplusH M.qH) ∧
    (M.EffortEfficient → M.reward < M.Δθ * M.qL ∧ 0 < M.qL ∧ M.qH < M.qL) := by
  have h2 : M.EffortEfficient ↔ M.reward < M.surplusL M.qL - M.surplusH M.qH := by
    rw [EffortEfficient, reward, div_lt_iff₀ M.effort.dp_pos, mul_comm]
  refine ⟨?_, h2, fun h => ?_⟩
  · simp only [EffortEfficient, firstBestValue, Binary.dp]
    constructor <;> intro h <;> linarith
  · have h3 := (h2.1 h).trans_le M.surplus_gap.2.1
    have h4 : 0 < M.qL := pos_of_mul_pos_right (M.reward_pos.trans h3) M.Δθ_pos.le
    exact ⟨h3, h4, M.base.claim_2_firstBest_order.2 h4⟩

/-- **The first best is an upper bound.** When (7.63) holds, no contract that a risk-neutral agent
accepts, at whatever effort, gives the principal more than the first-best value. No incentive
constraint is imposed. -/
theorem firstBest_bound (h63 : M.EffortEfficient) {e : Bool} {K : RentContract ℝ}
    (hq : 0 ≤ K.qe ∧ 0 ≤ K.qi)
    (hpc : 0 ≤ M.effort.prob e * K.Ue + (1 - M.effort.prob e) * K.Ui - M.effort.disutility e) :
    M.payoff e K ≤ M.firstBestValue := by
  have b := M.effort.prob_mem e
  have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hq.1) b.1
  have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hq.2) (sub_pos.2 b.2).le
  have k3 := (M.equation_7_63.1.1 h63).le
  cases e
  · simp only [payoff, Binary.prob, Binary.disutility, ↓reduceIte, Bool.false_eq_true]
      at k1 k2 hpc ⊢
    linarith
  · simp only [payoff, firstBestValue, Binary.prob, Binary.disutility, ↓reduceIte] at k1 k2 hpc ⊢
    linarith

/-- The contract that makes the agent residual claimant for the fee `T`: `t* = S(q*) - T`,
`t̄* = S(q̄*) - T`. -/
noncomputable def residual (T : ℝ) : RentContract ℝ :=
  ⟨M.surplusL M.qL - T, M.qL, M.surplusH M.qH - T, M.qH⟩

/-- **Proposition 7.3** (Laffont-Martimort, pp. 282-283). Under (7.63), when the agent is risk
neutral, the residual-claimant contract with the fee `T = ν₁ W* + (1 - ν₁) W̄* - ψ` makes truthful
reports strictly better than lies and effort strictly better than no effort. It is a best plan among
all joint deviations, participation binds, and the principal gets the first-best value `T` in each
state of nature. -/
theorem proposition_7_3 (h63 : M.EffortEfficient) :
    let K := M.residual M.firstBestValue
    K.Ue > K.Ui + M.Δθ * K.qi ∧ K.Ui > K.Ue - M.Δθ * K.qe ∧ K.Ue - K.Ui > M.reward ∧
      (∀ e r, M.planValue id K e r ≤ M.planValue id K true id) ∧
      M.planValue id K true id = 0 ∧
      M.surplusL K.qe - K.Ue = M.firstBestValue ∧ M.surplusH K.qi - K.Ui = M.firstBestValue ∧
      M.payoff true K = M.firstBestValue := by
  intro K
  obtain ⟨-, h2, h3⟩ := M.equation_7_63
  obtain ⟨-, -, hlt⟩ := h3 h63
  have hr := h2.1 h63
  have s1 := M.surplusL_concave.max_strict M.qL_spec M.qH_spec.1 hlt.ne
  have s2 := M.surplusH_concave.max_strict M.qH_spec M.qL_spec.1 hlt.ne'
  have e1 := M.surplusL_eq M.qL
  rw [M.surplusL_eq M.qH] at s1
  have c1 : K.Ue > K.Ui + M.Δθ * K.qi := by
    change M.surplusH M.qH - _ + M.Δθ * M.qH < M.surplusL M.qL - _; linarith
  have c2 : K.Ui > K.Ue - M.Δθ * K.qe := by
    change M.surplusL M.qL - _ - M.Δθ * M.qL < M.surplusH M.qH - _; linarith
  have c3 : K.Ue - K.Ui > M.reward := by
    change M.reward < M.surplusL M.qL - _ - (M.surplusH M.qH - _); linarith
  refine ⟨c1, c2, c3, (M.strategy_iff strictMono_id K).2 ⟨c1.le, c2.le, c3.le⟩, ?_, ?_, ?_, ?_⟩
  · simp only [planValue, rentOf, id, K, residual, firstBestValue, Binary.prob, Binary.disutility,
      ↓reduceIte]
    ring
  · simp only [K, residual]; ring
  · simp only [K, residual]; ring
  · simp only [payoff, K, residual]; ring

/-- **A risk-averse principal** (Laffont-Martimort, p. 283). For a concave increasing utility `v` of
the principal, no contract that the risk-neutral agent accepts gives more than `v(T)` in
expectation, and the residual-claimant contract gives `v(T)`. -/
theorem claim_7_risk_averse_principal (h63 : M.EffortEfficient) {v : ℝ → ℝ}
    (hc : ConcaveOn ℝ Set.univ v) (hm : Monotone v) :
    (∀ e (K : RentContract ℝ), 0 ≤ K.qe ∧ 0 ≤ K.qi →
      0 ≤ M.effort.prob e * K.Ue + (1 - M.effort.prob e) * K.Ui - M.effort.disutility e →
      M.effort.prob e * v (M.surplusL K.qe - K.Ue) +
        (1 - M.effort.prob e) * v (M.surplusH K.qi - K.Ui) ≤ v M.firstBestValue) ∧
    M.effort.prob true * v (M.surplusL (M.residual M.firstBestValue).qe -
        (M.residual M.firstBestValue).Ue) +
      (1 - M.effort.prob true) * v (M.surplusH (M.residual M.firstBestValue).qi -
        (M.residual M.firstBestValue).Ui) = v M.firstBestValue := by
  refine ⟨fun e K hq hpc => ?_, ?_⟩
  · have b := M.effort.prob_mem e
    have h1 := hc.2 (Set.mem_univ (M.surplusL K.qe - K.Ue))
      (Set.mem_univ (M.surplusH K.qi - K.Ui)) b.1 (sub_pos.2 b.2).le (by ring)
    simp only [smul_eq_mul] at h1
    exact h1.trans (hm (M.firstBest_bound h63 hq hpc))
  · obtain ⟨-, -, -, -, -, h1, h2, -⟩ := M.proposition_7_3 h63
    rw [h1, h2]; ring

/-- **The agent's risk aversion** (Laffont-Martimort, p. 283). With a risk-averse agent, `u(0) = 0`,
every contract that he accepts and that makes him exert effort gives the principal strictly less
than `ν₁ W* + (1 - ν₁) W̄* - h(ψ)`, the first-best value with effort. -/
theorem claim_7_risk_averse_no_firstBest {U : Utility} (hU : U.RiskAverse) (hn : U.Normalized)
    {K : RentContract ℝ} (hq : 0 ≤ K.qe ∧ 0 ≤ K.qi)
    (ht : K.Ue ∈ U.transfers ∧ K.Ui ∈ U.transfers) (hic : U.u K.Ue - U.u K.Ui ≥ M.reward)
    (hpc : 0 ≤ M.effort.p1 * U.u K.Ue + (1 - M.effort.p1) * U.u K.Ui - M.effort.psi) :
    M.payoff true K <
      M.effort.p1 * M.surplusL M.qL + (1 - M.effort.p1) * M.surplusH M.qH -
        U.h M.effort.psi := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  let v : Pair := ⟨U.u K.Ue, U.u K.Ui⟩
  have hv : v.InSet U.levels := ⟨U.u_mem _ ht.1, U.u_mem _ ht.2⟩
  have hne : v.hi ≠ v.lo := by
    intro h
    have h' : U.u K.Ue = U.u K.Ui := h
    have := M.reward_pos
    linarith
  have j := hU.jensen_pair_lt p1 M.effort.p1_lt_one hv hne
  have hmem := (U.jensen_pair p1.le M.effort.p1_lt_one.le hv).1
  have hle : M.effort.psi ≤ v.mean M.effort.p1 := by
    simp only [Pair.mean, v]; linarith
  have hψ := U.mem_of_between hn.zero_level hmem M.effort.psi_pos.le hle
  have h1 := (U.h_le_iff hψ hmem).2 hle
  have e1 : (v.map U.h).mean M.effort.p1 = M.effort.p1 * K.Ue + (1 - M.effort.p1) * K.Ui := by
    simp only [Pair.mean, Pair.map, v, U.h_u _ ht.1, U.h_u _ ht.2]
  rw [e1] at j
  have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hq.1) p1.le
  have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hq.2) p2.le
  simp only [payoff, Binary.prob, ↓reduceIte]
  linarith

/-! ### The values in the example -/

/-- In the example `q* = 1`, `q̄* = 1/4`, `W* = 1`, `W̄* = 1/2`; the second-best output of pure
adverse selection is `1/9`; `ψ/Δν = 4ψ`; and (7.63) holds iff `ψ < 1/8`. -/
theorem sqrtMixed_values {ψ : ℝ} (h : 0 < ψ) : (sqrtMixed ψ h).qL = 1 ∧ (sqrtMixed ψ h).qH = 1 / 4 ∧
    (sqrtMixed ψ h).base.qSB = 1 / 9 ∧ (sqrtMixed ψ h).Δθ = 1 ∧
    (sqrtMixed ψ h).reward = 4 * ψ ∧ (sqrtMixed ψ h).surplusL 1 = 1 ∧
    (sqrtMixed ψ h).surplusH (1 / 4) = 1 / 2 ∧ ((sqrtMixed ψ h).EffortEfficient ↔ ψ < 1 / 8) := by
  have o : ∀ c : ℝ, 0 < c → output (fun q => 2 * √q) c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have a1 : (sqrtMixed ψ h).qL = 1 := by
    change output (fun q => 2 * √q) 1 = 1
    rw [o 1 one_pos]; norm_num
  have a2 : (sqrtMixed ψ h).qH = 1 / 4 := by
    change output (fun q => 2 * √q) 2 = 1 / 4
    rw [o 2 two_pos]; norm_num
  have a3 : (sqrtMixed ψ h).base.qSB = 1 / 9 := by
    have : (sqrtMixed ψ h).base.cV = 3 := by
      simp only [BasicModel.cV, BasicModel.Δθ, base, sqrtMixed]; norm_num
    rw [BasicModel.qSB, this]
    change output (fun q => 2 * √q) 3 = 1 / 9
    rw [o 3 three_pos]; norm_num
  have a4 : (sqrtMixed ψ h).Δθ = 1 := by simp only [Δθ, sqrtMixed]; norm_num
  have a5 : (sqrtMixed ψ h).reward = 4 * ψ := by
    simp only [reward, Binary.dp, sqrtMixed]; ring
  have a6 : (sqrtMixed ψ h).surplusL 1 = 1 := by
    simp only [surplusL, sqrtMixed, Real.sqrt_one]; norm_num
  have a7 : (sqrtMixed ψ h).surplusH (1 / 4) = 1 / 2 := by
    have : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [surplusH, sqrtMixed, this]; norm_num
  refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
  rw [(equation_7_63 _).2.1, a1, a2, a5, a6, a7]
  constructor <;> intro h <;> linarith

end MixedModel

end Incentives.MixedModels
