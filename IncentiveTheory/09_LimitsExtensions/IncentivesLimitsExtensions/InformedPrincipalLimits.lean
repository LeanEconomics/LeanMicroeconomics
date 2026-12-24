/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.InformedPrincipalOptimum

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
