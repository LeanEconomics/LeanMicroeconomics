/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.ExistenceRefinements
import MWGAdverseSelection.SignalingEq
import Mathlib.Basic.NNReal.Defs

/-!
# Example 1: Spence's education signalling game

Tirole, §11.6.2.2, Example 1 (pp. 448-450), Figure 11.13 and footnotes 31-35, as an instance
of the signalling game `TSigGame` of `ExistenceRefinements`.

* **Model** (`spence`): types `L < H` (`false`, `true`), prior `p₁(L) = α`, actions
  `a₁ = (e, w)` with `e ≥ 0` (`NNReal × ℝ`), responses yes/no; `Π¹ = w − e/t₁` if employed
  (`−e/t₁` if refused). The firm accepts only if `w ≤ E(t₁ | a₁)` (`claim_11_6_k_BR`), always
  for `w < L`, never for `w > H` (`claim_11_6_k`); indifference curves of slope `1/t₁`
  (`claim_11_6_j`, `figure_11_13`). PBE construction from beliefs `η` (`spence_isSigPBE_of`).
* **Separating PBE**: `e(L) = 0`, `w(L) = L` (`claim_11_6_l`); incentive constraints
  (`claim_11_6_m_IC`), `e(H) ∈ [s, r]` (`claim_11_6_m`, `spS_spR`) and conversely
  (`claim_11_6_m_converse`, `spSep_isSigPBE`).
* **Pooling PBE**: `(e, w)` pools iff `w ≤ M` and `w − e/L ≥ L` (`claim_11_6_o_iff`); with
  `w = M`, `e ∈ [0, v]`, `0 < v < s` (`claim_11_6_o`).
* **Elimination of weakly dominated strategies** (`TSigGame.SurvivesDom`, `sigRespectsDom`,
  `TSigGame.WeakDomBR`): with Definition 1 read with best responses, exactly the least-cost
  separating outcome `e = s` survives (`claim_11_6_n`), but pooling outcomes are eliminated
  unless `H − s/H ≤ w − e/H` (`claim_11_6_p_BR`, `claim_11_6_p_BR_M`,
  `claim_11_6_p_printed_false`); read literally, separating outcomes survive iff `e ≤ LH`
  (`claim_11_6_n_literal`, `claim_11_6_n_printed_false`) and pooling outcomes iff
  `H − L ≤ w − e/H` (`claim_11_6_p_literal`, true when `H ≤ 2L`, `claim_11_6_p`; false in
  general, `claim_11_6_p_literal_false`).
* **Intuitive criterion**: every pooling PBE fails it (`claim_11_6_q`), and so does every hybrid
  PBE in which some action is sent by both types (`footnote_11_35`, criterion
  `TSigGame.FailsICHybrid`; a semi-separating instance is `footnote_11_35_instance` in
  `SignalingExamplesThree`); it selects the unique
  least-cost separating equilibrium (`claim_11_6_s`); footnotes 31 and 34 (`footnote_11_31`,
  `footnote_11_34`).
* **Bridge** to MWG Section 13.C (`spenceMWG`, `spenceMWG_valid`, `claim_11_6_m_mwg`,
  `claim_11_6_o_mwg`, `claim_11_6_n_mwg`).

Departures (see the corrections file): the refused worker's payoff `−e/t₁` is not stated by
Tirole; the two readings of Definition 1 give different answers (only the best-response
reading selects `e = s`, and under it the pooling set is reduced); Tirole's pooling wage `M`
is generalised to any `w ≤ M`.
-/

namespace TIO.GameTheoryManual

open MWG.AdverseSelection

/-! ### The model -/

/-- The productivity of type `t₁` (`false = L`, `true = H`). -/
def spTy (L H : ℝ) (t : Bool) : ℝ := if t then H else L

/-- The prior `p₁(L) = α`, `p₁(H) = 1 − α`. -/
def spPrior (α : ℝ) (t : Bool) : ℝ := if t then 1 - α else α

/-- The belief `p̃₁(L | a₁) = η`, `p̃₁(H | a₁) = 1 − η`. -/
def spBelief (η : ℝ) (t : Bool) : ℝ := if t then 1 - η else η

/-- **Example 1** (Tirole, §11.6.2.2, pp. 448-449; Spence 1974). The worker (player 1) chooses
`a₁ = (e, w)`: an education level `e ≥ 0` and a wage demand `w`; the firm (player 2) accepts
(`true` = yes) or refuses (`false` = no). The worker's payoff is `Π¹ = w − e/t₁` if employed and
`−e/t₁` (no wage, education sunk) if refused; the firm earns `t₁ − w` if it employs the worker
and `0` otherwise (the passive firm stands for competitive bidding). -/
noncomputable def spence (L H : ℝ) : TSigGame Bool (NNReal × ℝ) Bool where
  pay1 a b t := (if b then a.2 else 0) - (a.1 : ℝ) / spTy L H t
  pay2 a b t := if b then spTy L H t - a.2 else 0

/-- **Definition** (Tirole, p. 449). The prior mean productivity `M = αL + (1 − α)H`. -/
def spMean (L H α : ℝ) : ℝ := α * L + (1 - α) * H

/-- **Definition** (Tirole, p. 449). The education level `s` with `L = H − s/L`. -/
def spS (L H : ℝ) : ℝ := L * (H - L)

/-- **Definition** (Tirole, p. 449). The education level `r` with `L = H − r/H`. -/
def spR (L H : ℝ) : ℝ := H * (H - L)

/-- **Definition** (Tirole, p. 450). The largest pooling education level `v` with
`M − v/L = L`. -/
def spV (L H α : ℝ) : ℝ := L * (spMean L H α - L)

/-- The firm's response to a belief `η(a₁) = p̃₁(L | a₁)`: accept iff `w ≤ E(t₁ | a₁)`. -/
noncomputable def spResp (L H : ℝ) (η : NNReal × ℝ → ℝ) (a : NNReal × ℝ) : Bool :=
  decide (a.2 ≤ η a * L + (1 - η a) * H)

theorem spence_pay1_true (L H : ℝ) (a : NNReal × ℝ) (t : Bool) :
    (spence L H).pay1 a true t = a.2 - (a.1 : ℝ) / spTy L H t := by
  simp [spence]

theorem spence_pay1_false (L H : ℝ) (a : NNReal × ℝ) (t : Bool) :
    (spence L H).pay1 a false t = -((a.1 : ℝ) / spTy L H t) := by
  simp [spence]

theorem spTy_pos {L H : ℝ} (hL : 0 < L) (hLH : L < H) (t : Bool) : 0 < spTy L H t := by
  cases t <;> simp [spTy] <;> linarith

/-- A refused worker earns at most `0`. -/
theorem spence_pay1_false_nonpos {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a : NNReal × ℝ)
    (t : Bool) : (spence L H).pay1 a false t ≤ 0 := by
  rw [spence_pay1_false, neg_nonpos]
  exact div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le

/-- The firm's expected payoff from accepting is `E(t₁ | a₁) − w`, from refusing `0`. -/
theorem spence_expPay2 (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (a : NNReal × ℝ)
    (b : Bool) :
    (spence L H).expPay2 μ a b = if b then μ false * L + μ true * H - a.2 else 0 := by
  cases b
  · simp [TSigGame.expPay2, spence]
  · simp only [TSigGame.expPay2, spence, Fintype.sum_bool, spTy, ite_true]
    simp only [Bool.false_eq_true, ite_false]
    linear_combination (-a.2) * hμ

/-- **Claim** (Tirole, p. 449): "the firm accepts the offer only if `w ≤ E(t₁ | a₁)`" (and
refuses only if `w ≥ E(t₁ | a₁)`). -/
theorem claim_11_6_k_BR (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1)
    (a : NNReal × ℝ) (b : Bool) :
    b ∈ (spence L H).BR μ a ↔
      (b = true → a.2 ≤ μ false * L + μ true * H) ∧
        (b = false → μ false * L + μ true * H ≤ a.2) := by
  simp only [TSigGame.BR, Set.mem_ofPred_eq, spence_expPay2 L H μ hμ]
  constructor
  · intro h
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := h false
      simp [hb] at this
      linarith
    · have := h true
      simp [hb] at this
      linarith
  · rintro ⟨h1, h2⟩ c
    cases b <;> cases c <;> simp at h1 h2 ⊢ <;> linarith

/-- A probability belief on `{L, H}` has mean in `[L, H]`. -/
theorem spence_mean_mem {L H : ℝ} (hLH : L < H) {μ : Bool → ℝ}
    (hμ : SignalingGame.IsBeliefOn Set.univ μ) :
    μ false + μ true = 1 ∧ L ≤ μ false * L + μ true * H ∧ μ false * L + μ true * H ≤ H := by
  obtain ⟨h0, h1, -⟩ := hμ
  rw [Fintype.sum_bool] at h1
  have h2 := mul_nonneg (h0 true) (sub_nonneg.2 hLH.le)
  have h3 := mul_nonneg (h0 false) (sub_nonneg.2 hLH.le)
  have e1 : μ false * L + μ true * H - L = μ true * (H - L) := by linear_combination L * h1
  have e2 : H - (μ false * L + μ true * H) = μ false * (H - L) := by
    linear_combination (-H) * h1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The belief concentrated on one type. -/
theorem spence_pointBelief (K : Set Bool) (t : Bool) (ht : t ∈ K) :
    SignalingGame.IsBeliefOn K (fun t' => if t' = t then 1 else 0) := by
  refine ⟨fun t' => by beta_reduce; split_ifs <;> norm_num, by cases t <;> simp, fun t' h => ?_⟩
  beta_reduce at h
  split_ifs at h with h'
  · exact h' ▸ ht
  · norm_num at h

/-- With the belief concentrated on `H` the firm accepts any `w ≤ H`. -/
theorem spence_true_mem_BRon_H {L H : ℝ} {K : Set Bool} (hK : true ∈ K) {a : NNReal × ℝ}
    (hw : a.2 ≤ H) : true ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K true hK, (claim_11_6_k_BR L H _ (by simp) a true).2
    ⟨fun _ => by simpa using hw, fun h => absurd h (by simp)⟩⟩

/-- With the belief concentrated on `L` the firm refuses any `w ≥ L`. -/
theorem spence_false_mem_BRon_L {L H : ℝ} {K : Set Bool} (hK : false ∈ K) {a : NNReal × ℝ}
    (hw : L ≤ a.2) : false ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K false hK, (claim_11_6_k_BR L H _ (by simp) a false).2
    ⟨fun h => absurd h (by simp), fun _ => by simpa using hw⟩⟩

/-- With the belief concentrated on `L` the firm accepts any `w ≤ L`. -/
theorem spence_true_mem_BRon_L {L H : ℝ} {K : Set Bool} (hK : false ∈ K) {a : NNReal × ℝ}
    (hw : a.2 ≤ L) : true ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K false hK, (claim_11_6_k_BR L H _ (by simp) a true).2
    ⟨fun _ => by simpa using hw, fun h => absurd h (by simp)⟩⟩

/-- **Claim** (Tirole, p. 449): "any `w ≤ L` is always accepted for any level of education (in
particular, `0`), and any `w > H` is always refused": for every probability belief, accepting is
a best response when `w ≤ L` (the only one when `w < L`), and refusing is the only best response
when `w > H`. -/
theorem claim_11_6_k {L H : ℝ} (hLH : L < H) {μ : Bool → ℝ}
    (hμ : SignalingGame.IsBeliefOn Set.univ μ) (a : NNReal × ℝ) :
    (a.2 ≤ L → true ∈ (spence L H).BR μ a) ∧ (a.2 < L → ∀ b ∈ (spence L H).BR μ a, b = true) ∧
      (H < a.2 → ∀ b ∈ (spence L H).BR μ a, b = false) := by
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH hμ
  refine ⟨fun hw => (claim_11_6_k_BR L H μ h1 a true).2 ⟨fun _ => by linarith,
    fun h => absurd h (by simp)⟩, fun hw b hb => ?_, fun hw b hb => ?_⟩
  · have := (claim_11_6_k_BR L H μ h1 a b).1 hb
    cases b
    · have := this.2 rfl
      linarith
    · rfl
  · have := (claim_11_6_k_BR L H μ h1 a b).1 hb
    cases b
    · rfl
    · have := this.1 rfl
      linarith

/-- In `BR(T₁, a₁)` acceptance requires `w ≤ H` and refusal `w ≥ L`. -/
theorem spence_BRon_bounds {L H : ℝ} (hLH : L < H) {K : Set Bool} {a : NNReal × ℝ}
    {b : Bool} (hb : b ∈ (spence L H).BRon K a) :
    (b = true → a.2 ≤ H) ∧ (b = false → L ≤ a.2) := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have hμ' : SignalingGame.IsBeliefOn Set.univ μ := ⟨hμ.1, hμ.2.1, fun _ _ => trivial⟩
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH hμ'
  have := (claim_11_6_k_BR L H μ h1 a b).1 hbr
  exact ⟨fun h => by linarith [this.1 h], fun h => by linarith [this.2 h]⟩

/-- With beliefs concentrated on `H` (`I = {H}`), a wage `w < H` is accepted. -/
theorem spence_BRon_H_eq {L H : ℝ} (hLH : L < H) {a : NNReal × ℝ} (hw : a.2 < H) {b : Bool}
    (hb : b ∈ (spence L H).BRon {false}ᶜ a) : b = true := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have h0 : μ false = 0 :=
    le_antisymm (not_lt.1 fun hp => hμ.2.2 false hp rfl) (hμ.1 false)
  have hμ' : SignalingGame.IsBeliefOn Set.univ μ := ⟨hμ.1, hμ.2.1, fun _ _ => trivial⟩
  obtain ⟨h1, -, -⟩ := spence_mean_mem hLH hμ'
  have h1' : μ true = 1 := by linarith
  have := (claim_11_6_k_BR L H μ h1 a b).1 hbr
  cases b
  · have := this.2 rfl
    rw [h0, h1'] at this
    linarith
  · rfl

/-- In every `BR(T₁, a₁')` there is a response giving type `t₁` strictly less than `L` (when
`w' < L` the firm accepts and `w' − e'/t₁ < L`; otherwise the firm may refuse). -/
theorem spence_exists_BRon_lt {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a : NNReal × ℝ)
    (t : Bool) : ∃ b ∈ (spence L H).BRon Set.univ a, (spence L H).pay1 a b t < L := by
  by_cases hw : a.2 < L
  · refine ⟨true, spence_true_mem_BRon_L (Set.mem_univ _) hw.le, ?_⟩
    rw [spence_pay1_true]
    have := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
    linarith
  · refine ⟨false, spence_false_mem_BRon_L (Set.mem_univ _) (not_lt.1 hw), ?_⟩
    linarith [spence_pay1_false_nonpos hL hLH a t]

/-! ### Perfect Bayesian equilibria: general facts -/

variable {L H α : ℝ}

/-- In a PBE every wage `w < L` is accepted. -/
theorem spence_pbe_accept {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hLH : L < H) (h : (spence L H).IsSigPBE (spPrior α) aS sS μ)
    {a : NNReal × ℝ} (hw : a.2 < L) : sS a = true :=
  (claim_11_6_k hLH (h.2.2.1 a) a).2.1 hw _ (h.1 a)

/-- In a PBE every type gets at least `L`: it can demand any `w < L` with no education. -/
theorem spence_pbe_eqPay_ge {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hLH : L < H) (h : (spence L H).IsSigPBE (spPrior α) aS sS μ)
    (t : Bool) : L ≤ (spence L H).eqPay aS sS t := by
  by_contra hlt
  rw [not_le] at hlt
  set u := (spence L H).eqPay aS sS t
  have hw : ((0 : NNReal), (u + L) / 2).2 < L := by simp only; linarith
  have hdev := h.2.1 t ((0 : NNReal), (u + L) / 2)
  rw [spence_pbe_accept hLH h hw, spence_pay1_true] at hdev
  simp only [NNReal.coe_zero, zero_div, sub_zero] at hdev
  change (u + L) / 2 ≤ u at hdev
  linarith

/-- In a PBE every type's equilibrium action is accepted (refusal gives at most `0 < L`). -/
theorem spence_pbe_onpath_accept {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hL : 0 < L) (hLH : L < H)
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (t : Bool) : sS (aS t) = true := by
  have hge := spence_pbe_eqPay_ge hLH h t
  by_contra hne
  rw [Bool.not_eq_true] at hne
  have := spence_pay1_false_nonpos hL hLH (aS t) t
  simp only [TSigGame.eqPay, hne] at hge
  linarith

/-- In a PBE the equilibrium payoff of type `t₁` is `w(t₁) − e(t₁)/t₁`. -/
theorem spence_pbe_eqPay {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hL : 0 < L) (hLH : L < H)
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (t : Bool) :
    (spence L H).eqPay aS sS t = (aS t).2 - ((aS t).1 : ℝ) / spTy L H t := by
  rw [TSigGame.eqPay, spence_pbe_onpath_accept hL hLH h t, spence_pay1_true]

/-- With the belief concentrated on `H` the firm refuses any `w ≥ H`. -/
theorem spence_false_mem_BRon_H {L H : ℝ} {K : Set Bool} (hK : true ∈ K) {a : NNReal × ℝ}
    (hw : H ≤ a.2) : false ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K true hK, (claim_11_6_k_BR L H _ (by simp) a false).2
    ⟨fun h => absurd h (by simp), fun _ => by simpa using hw⟩⟩

/-- The firm's response `spResp` to the belief `η` is a best response. -/
theorem spResp_mem_BR (L H : ℝ) (η : NNReal × ℝ → ℝ) (a : NNReal × ℝ) :
    spResp L H η a ∈ (spence L H).BR (spBelief (η a)) a := by
  rw [claim_11_6_k_BR L H _ (by simp [spBelief]) a]
  simp only [spBelief, Bool.false_eq_true, ite_false, ite_true]
  unfold spResp
  by_cases h : a.2 ≤ η a * L + (1 - η a) * H
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, false_implies, true_and]
    intro _
    linarith

/-- `spBelief η` is a probability belief when `η ∈ [0, 1]`. -/
theorem spBelief_isBelief {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    SignalingGame.IsBeliefOn Set.univ (spBelief η) :=
  ⟨fun t => by cases t <;> simp [spBelief] <;> linarith, by simp [spBelief],
    fun _ _ => trivial⟩

/-- Under the belief `η = 1` (type `L`) a type's payoff is at most `L`. -/
theorem spence_pay_resp_one {L H : ℝ} (hL : 0 < L) (hLH : L < H) {η : NNReal × ℝ → ℝ}
    {a : NNReal × ℝ} (hη : η a = 1) (t : Bool) :
    (spence L H).pay1 a (spResp L H η a) t ≤ L := by
  unfold spResp
  rw [hη]
  by_cases hw : a.2 ≤ 1 * L + (1 - 1) * H
  · simp only [hw, decide_true, spence_pay1_true]
    have := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
    linarith
  · simp only [hw, decide_false]
    linarith [spence_pay1_false_nonpos hL hLH a t]

/-- Under the belief `η = 0` (type `H`) the firm accepts iff `w ≤ H`. -/
theorem spResp_zero {L H : ℝ} {η : NNReal × ℝ → ℝ} {a : NNReal × ℝ} (hη : η a = 0) :
    spResp L H η a = decide (a.2 ≤ H) := by
  simp [spResp, hη]

/-- **Construction of a PBE** (Tirole, p. 447, (P₁), (P₂), (B)) of Example 1 from beliefs
`η(a₁) ∈ [0, 1]`, the firm accepting iff `w ≤ E(t₁ | a₁)`. -/
theorem spence_isSigPBE_of {L H α : ℝ} {aS : Bool → NNReal × ℝ} {η : NNReal × ℝ → ℝ}
    (hη : ∀ a, 0 ≤ η a ∧ η a ≤ 1)
    (hP2 : ∀ t a, (spence L H).pay1 a (spResp L H η a) t ≤
      (spence L H).pay1 (aS t) (spResp L H η (aS t)) t)
    (hB : ∀ a, sigBayesAt (spPrior α) aS a (spBelief (η a))) :
    (spence L H).IsSigPBE (spPrior α) aS (spResp L H η) (fun a => spBelief (η a)) :=
  ⟨fun a => spResp_mem_BR L H η a, hP2, fun a => spBelief_isBelief (hη a).1 (hη a).2, hB⟩

/-- Bayes' rule in a separating profile (any signalling game with types `{L, H}`):
belief `L` after `L`'s action, `H` after `H`'s. -/
theorem spence_bayes_sep {A : Type*} {α : ℝ} {aS : Bool → A} (hne : aS false ≠ aS true)
    {η : A → ℝ} (hL : η (aS false) = 1) (hH : η (aS true) = 0) (a : A) :
    sigBayesAt (spPrior α) aS a (spBelief (η a)) := by
  rintro ⟨t', rfl⟩ t
  rw [Finset.sum_filter, Fintype.sum_bool]
  cases t' <;> cases t
  · simp [hL, spBelief, spPrior, Ne.symm hne]
  · simp [hL, spBelief, spPrior, Ne.symm hne]
  · simp [hH, spBelief, spPrior, hne]
  · simp [hH, spBelief, spPrior, hne]

/-- Bayes' rule in a pooling profile: the posterior is the prior. -/
theorem spence_bayes_pool {A : Type*} {α : ℝ} {x : A} {η : A → ℝ} (hx : η x = α)
    (a : A) : sigBayesAt (spPrior α) (fun _ => x) a (spBelief (η a)) := by
  rintro ⟨t', rfl⟩ t
  rw [Finset.sum_filter, Fintype.sum_bool]
  cases t <;> simp [hx, spBelief, spPrior]

/-- In a PBE of a separating profile (any signalling game with types `{L, H}`,
`0 < α < 1`) the firm believes `L` after `L`'s
action and `H` after `H`'s. -/
theorem spence_pbe_sep_beliefs {A A₂ : Type*} {G : TSigGame Bool A A₂} {α : ℝ}
    {aS : Bool → A} {sS : A → A₂} {μ : A → Bool → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : G.IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    μ (aS false) false = 1 ∧ μ (aS false) true = 0 ∧ μ (aS true) true = 1 ∧
      μ (aS true) false = 0 := by
  have hBL := h.2.2.2 (aS false) ⟨false, rfl⟩
  have hBH := h.2.2.2 (aS true) ⟨true, rfl⟩
  have e1 := hBL false
  have e2 := hBL true
  have e3 := hBH true
  have e4 := hBH false
  simp only [Finset.sum_filter, Fintype.sum_bool, hne, hne.symm, ite_true, ite_false,
    spPrior, Bool.false_eq_true, add_zero, zero_add] at e1 e2 e3 e4
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_right₀ hα0.ne').1 e1
  · exact (mul_eq_zero.1 e2).resolve_right hα0.ne'
  · exact (mul_eq_right₀ h1).1 e3
  · exact (mul_eq_zero.1 e4).resolve_right h1

/-- In a PBE of a pooling profile the posterior after the pooling action is the prior. -/
theorem spence_pbe_pool_beliefs {A A₂ : Type*} {G : TSigGame Bool A A₂} {α : ℝ} {x : A}
    {sS : A → A₂} {μ : A → Bool → ℝ} (h : G.IsSigPBE (spPrior α) (fun _ => x) sS μ) :
    μ x false = α ∧ μ x true = 1 - α := by
  have hB := h.2.2.2 x ⟨false, rfl⟩
  have e1 := hB false
  have e2 := hB true
  simp only [Finset.sum_filter, Fintype.sum_bool, ite_true, spPrior, Bool.false_eq_true,
    ite_false] at e1 e2
  constructor <;> linarith

/-! ### Separating equilibria -/

/-- The separating profile: `L` chooses `(0, L)`, `H` chooses `(e, H)`. -/
noncomputable def spSep (L H : ℝ) (e : NNReal) (t : Bool) : NNReal × ℝ :=
  if t then (e, H) else (0, L)

/-- The separating beliefs (Tirole, p. 450): `η = 0` (type `H`) after `(e, H)`, `η = 1` (type
`L`) after every other action. -/
noncomputable def spSepη (H : ℝ) (e : NNReal) (a : NNReal × ℝ) : ℝ :=
  if a = (e, H) then 0 else 1

theorem spSep_ne {L H : ℝ} (hLH : L < H) (e : NNReal) : spSep L H e false ≠ spSep L H e true := by
  intro h
  have := congrArg Prod.snd h
  simp [spSep] at this
  linarith

/-- **Definition** (Tirole, p. 449). `L = H − s/L`, `L = H − r/H` and `0 < s < r`. -/
theorem spS_spR {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    L = H - spS L H / L ∧ L = H - spR L H / H ∧ 0 < spS L H ∧ spS L H < spR L H := by
  have hH : 0 < H := hL.trans hLH
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spS; field_simp; ring
  · unfold spR; field_simp; ring
  · unfold spS; nlinarith
  · unfold spS spR; nlinarith

/-- **Claim** (Tirole, p. 449). In a separating PBE (with `0 < α < 1`) the low-productivity type
chooses `e(L) = 0` and receives the wage `L`: `a₁*(L) = (0, L)`. -/
theorem claim_11_6_l {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS false = (0, L) := by
  obtain ⟨hb1, hb2, -, -⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  have hacc := spence_pbe_onpath_accept hL hLH h false
  have hbr := (claim_11_6_k_BR L H _ (by rw [hb1, hb2]; norm_num) _ _).1
    (hacc ▸ h.1 (aS false))
  rw [hb1, hb2] at hbr
  have hw := hbr.1 rfl
  have hge := spence_pbe_eqPay_ge hLH h false
  rw [spence_pbe_eqPay hL hLH h] at hge
  simp only [spTy, Bool.false_eq_true, ite_false] at hge
  have he0 : ((aS false).1 : ℝ) / L ≤ 0 := by linarith
  have he : ((aS false).1 : ℝ) = 0 :=
    le_antisymm ((div_nonpos_iff.1 he0).elim (fun h => by linarith [h.2])
      (fun h => h.1)) (aS false).1.coe_nonneg
  rw [he, zero_div] at hge
  refine Prod.ext (NNReal.coe_eq_zero.1 he) ?_
  simp only
  linarith

/-- **Claim** (Tirole, p. 449). In a separating PBE type `H` is accepted at a wage `w(H) ≤ H`
and the incentive constraints `L ≥ w(H) − e(H)/L` and `w(H) − e(H)/H ≥ L` hold:
`L(w(H) − L) ≤ e(H) ≤ H(w(H) − L)`. -/
theorem claim_11_6_m_IC {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    (aS true).2 ≤ H ∧ L * ((aS true).2 - L) ≤ (aS true).1 ∧
      ((aS true).1 : ℝ) ≤ H * ((aS true).2 - L) := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, -, hb3, hb4⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  have hl := claim_11_6_l hL hLH hα0 hα1 h hne
  have haccH := spence_pbe_onpath_accept hL hLH h true
  have haccL := spence_pbe_onpath_accept hL hLH h false
  have hbr := (claim_11_6_k_BR L H _ (by rw [hb3, hb4]; norm_num) _ _).1
    (haccH ▸ h.1 (aS true))
  rw [hb3, hb4] at hbr
  have hw : (aS true).2 ≤ H := by have := hbr.1 rfl; linarith
  -- L does not mimic H
  have hICL := h.2.1 false (aS true)
  rw [haccH, haccL, spence_pay1_true, spence_pay1_true, hl] at hICL
  simp only [spTy, Bool.false_eq_true, ite_false, NNReal.coe_zero, zero_div, sub_zero] at hICL
  -- H does not mimic L
  have hICH := h.2.1 true (aS false)
  rw [haccH, haccL, spence_pay1_true, spence_pay1_true, hl] at hICH
  simp only [spTy, ite_true, NNReal.coe_zero, zero_div, sub_zero] at hICH
  refine ⟨hw, ?_, ?_⟩
  · have : (aS true).2 - L ≤ ((aS true).1 : ℝ) / L := by linarith
    rw [le_div_iff₀ hL] at this
    linarith
  · have : ((aS true).1 : ℝ) / H ≤ (aS true).2 - L := by linarith
    rw [div_le_iff₀ hH] at this
    linarith

/-- **Claim** (Tirole, p. 449): "a separating PBE has education level `e` in the interval
`[s, r]`" (when type `H` receives the wage `H`, as Tirole stipulates). -/
theorem claim_11_6_m {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true)
    (hwH : (aS true).2 = H) : spS L H ≤ (aS true).1 ∧ ((aS true).1 : ℝ) ≤ spR L H := by
  obtain ⟨-, h1, h2⟩ := claim_11_6_m_IC hL hLH hα0 hα1 h hne
  rw [hwH] at h1 h2
  exact ⟨h1, h2⟩

/-- The separating profile with `s ≤ e ≤ r` and the separating beliefs is a PBE: the
incentive constraints hold on the path and every other action is believed to come from `L`. -/
theorem spSep_isSigPBE {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    (spence L H).IsSigPBE (spPrior α) (spSep L H e) (spResp L H (spSepη H e))
      (fun a => spBelief (spSepη H e a)) := by
  have hH : 0 < H := hL.trans hLH
  have hne := spSep_ne hLH e
  have hη0 : spSepη H e (spSep L H e true) = 0 := by simp [spSepη, spSep]
  have hη1 : spSepη H e (spSep L H e false) = 1 := by
    have hne' : ((0 : NNReal), L) ≠ (e, H) := by
      intro h
      have := congrArg Prod.snd h
      simp only at this
      linarith
    simp [spSepη, spSep, hne']
  have hUL : (spence L H).pay1 (spSep L H e false) (spResp L H (spSepη H e)
      (spSep L H e false)) false = L := by
    unfold spResp
    rw [hη1]
    simp [spSep, spence, spTy]
  have hUH : (spence L H).pay1 (spSep L H e true) (spResp L H (spSepη H e)
      (spSep L H e true)) true = H - e / H := by
    rw [spResp_zero hη0]
    simp [spSep, spence, spTy]
  have hUHL : L ≤ H - e / H := by
    have : (e : ℝ) / H ≤ H - L := by rw [div_le_iff₀ hH]; unfold spR at hr; linarith
    linarith
  refine spence_isSigPBE_of (fun a => ⟨by unfold spSepη; split_ifs <;> norm_num,
    by unfold spSepη; split_ifs <;> norm_num⟩) (fun t a => ?_) (spence_bayes_sep hne hη1 hη0)
  by_cases ha : a = (e, H)
  · subst ha
    have hη : spSepη H e (e, H) = 0 := by simp [spSepη]
    rw [spResp_zero hη]
    cases t
    · rw [hUL]
      simp only [le_refl, decide_true, spence_pay1_true, spTy, Bool.false_eq_true, ite_false]
      have : spS L H / L ≤ (e : ℝ) / L := div_le_div_of_nonneg_right hs hL.le
      have := (spS_spR hL hLH).1
      linarith
    · rw [hUH]
      simp [spence, spTy]
  · have hη : spSepη H e a = 1 := by simp [spSepη, ha]
    have := spence_pay_resp_one hL hLH hη t
    cases t
    · rw [hUL]; exact this
    · rw [hUH]; linarith

/-- **Claim** (Tirole, pp. 449-450): "conversely, any `e` in `[s, r]` is part of a PBE"; with
`η(e') = 1` for `e' ∉ {0, e}` "we have a continuum of separating equilibria". -/
theorem claim_11_6_m_converse {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    ∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spSep L H e) sS μ :=
  ⟨_, _, spSep_isSigPBE hL hLH hs hr⟩

/-! ### Elimination of weakly dominated strategies (Definition 1) -/

/-- **Definition 1** (Tirole, pp. 447-448), read with best responses: `a₁` is weakly dominated
for `t₁` in the stronger sense of p. 448 (`TSigGame.WeakDomByBR`) by some action. -/
def TSigGame.WeakDomBR {T A₁ A₂ : Type*} [Fintype T] (G : TSigGame T A₁ A₂) (a : A₁) (t : T) :
    Prop :=
  ∃ a', G.WeakDomByBR a a' t

/-- **The restriction on beliefs** (Tirole, p. 447): off the equilibrium path, when the action is
not dominated (in the sense `D`) for every type, the posterior puts no weight on the types for
which it is dominated. -/
def sigRespectsDom {T A₁ : Type*} (D : A₁ → T → Prop) (aS : T → A₁) (μ : A₁ → T → ℝ) : Prop :=
  ∀ a, (∀ t, aS t ≠ a) → (∃ t, ¬ D a t) → ∀ t, D a t → μ a t = 0

/-- A sender strategy survives the elimination of dominated strategies (in the sense `D`) if it
is part of a PBE whose beliefs respect `D`. -/
def TSigGame.SurvivesDom {T A₁ A₂ : Type*} [Fintype T] (G : TSigGame T A₁ A₂)
    (D : A₁ → T → Prop) (p : T → ℝ) (aS : T → A₁) : Prop :=
  ∃ sS μ, G.IsSigPBE p aS sS μ ∧ sigRespectsDom D aS μ

/-- **Definition 1, literally** (all `a₂, a₂' ∈ {yes, no}`), in Example 1: `(e, w)` is weakly
dominated for `t₁` iff `w ≤ e/t₁` (refusal of any other demand gives `−e'/t₁ ≤ 0`, so the
dominated demand must give at most `0` even when accepted). -/
theorem spence_weakDom_iff {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a : NNReal × ℝ) (t : Bool) :
    (spence L H).WeakDom a t ↔ a.2 ≤ (a.1 : ℝ) / spTy L H t := by
  have hty := spTy_pos hL hLH t
  constructor
  · rintro ⟨a', h1, -⟩
    have := h1 true false
    rw [spence_pay1_true, spence_pay1_false] at this
    have := div_nonneg a'.1.coe_nonneg hty.le
    linarith
  · intro hw
    refine ⟨((0 : NNReal), 1), fun b b' => ?_, false, true, ?_⟩
    · have h0 := div_nonneg a.1.coe_nonneg hty.le
      cases b <;> cases b' <;> simp [spence] <;> linarith
    · have h0 := div_nonneg a.1.coe_nonneg hty.le
      simp [spence]
      linarith

/-- **Definition 1 with best responses** (p. 448), in Example 1: if `(e, w)` with `w ≤ H` is
weakly dominated for `t₁`, then `w − e/t₁ < L` (every action has a best reaction giving `t₁` less
than `L`). -/
theorem spence_weakDomBR_bound {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ} {t : Bool}
    (h : (spence L H).WeakDomBR a t) (hw : a.2 ≤ H) :
    (spence L H).pay1 a true t < L := by
  obtain ⟨a', h1, -⟩ := h
  obtain ⟨b, hb, hlt⟩ := spence_exists_BRon_lt hL hLH a' t
  exact (h1 true (spence_true_mem_BRon_H (Set.mem_univ _) hw) b hb).trans_lt hlt

/-- **Definition 1 with best responses** (p. 448), in Example 1: if `w − e/t₁ < L`, then `(e, w)`
is weakly dominated for `t₁` by `(0, w')` for a suitable `w' < L` (always accepted). -/
theorem spence_weakDomBR_of {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ} {t : Bool}
    (h : (spence L H).pay1 a true t < L) : (spence L H).WeakDomBR a t := by
  set m := max ((spence L H).pay1 a true t) 0 with hm
  have hmL : m < L := max_lt h hL
  have hle : ∀ b, (spence L H).pay1 a b t ≤ m := fun b => by
    cases b
    · exact (spence_pay1_false_nonpos hL hLH a t).trans (le_max_right _ _)
    · exact le_max_left _ _
  set a' : NNReal × ℝ := ((0 : NNReal), (m + L) / 2) with ha'
  have hw' : a'.2 < L := by simp only [ha']; linarith
  have hpay' : ∀ b' ∈ (spence L H).BRon Set.univ a', (spence L H).pay1 a' b' t = (m + L) / 2 := by
    intro b' hb'
    cases b'
    · exact absurd ((spence_BRon_bounds hLH hb').2 rfl) (not_le.2 hw')
    · simp [spence, ha']
  obtain ⟨b, hb, -⟩ := spence_exists_BRon_lt hL hLH a t
  have hb' : true ∈ (spence L H).BRon Set.univ a' := spence_true_mem_BRon_L (Set.mem_univ _) hw'.le
  refine ⟨a', fun b₁ _ b₂ hb₂ => ?_, b, hb, true, hb', ?_⟩
  · rw [hpay' b₂ hb₂]
    linarith [hle b₁]
  · rw [hpay' true hb']
    linarith [hle b]

/-- Payoff algebra: if `w ≤ H` and `w − e/L ≤ L` then `w − e/H ≤ H − s/H`. -/
theorem spence_BR_bound_H {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ}
    (h : (spence L H).pay1 a true false ≤ L) (hw : a.2 ≤ H) :
    (spence L H).pay1 a true true ≤ H - spS L H / H := by
  have hH : 0 < H := hL.trans hLH
  rw [spence_pay1_true] at h ⊢
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  have h1 : L * (a.2 - L) ≤ a.1 := by
    have : a.2 - L ≤ (a.1 : ℝ) / L := by linarith
    rwa [le_div_iff₀ hL, mul_comm] at this
  have h2 : H * a.2 - a.1 ≤ H * H - spS L H := by unfold spS; nlinarith
  have : (H * a.2 - a.1) / H ≤ (H * H - spS L H) / H := div_le_div_of_nonneg_right h2 hH.le
  rw [sub_div, sub_div, mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hH.ne'] at this
  exact this

/-- Payoff algebra: if `w ≤ H` and `w ≤ e/L` then `w − e/H ≤ H − L`. -/
theorem spence_lit_bound_H {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ}
    (h : a.2 ≤ (a.1 : ℝ) / L) (hw : a.2 ≤ H) :
    (spence L H).pay1 a true true ≤ H - L := by
  have hH : 0 < H := hL.trans hLH
  rw [spence_pay1_true]
  simp only [spTy, ite_true]
  have h1 : L * a.2 ≤ a.1 := by rwa [le_div_iff₀ hL, mul_comm] at h
  have h2 : H * a.2 - a.1 ≤ H * (H - L) := by nlinarith
  have : (H * a.2 - a.1) / H ≤ H * (H - L) / H := div_le_div_of_nonneg_right h2 hH.le
  rw [sub_div, mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hH.ne'] at this
  exact this

open Classical in
/-- The beliefs supporting a strategy that survives elimination: Bayes' rule on the path (from
`ηon`); `H` after an off-path action dominated for `L` but not for `H`; `L` otherwise. -/
noncomputable def spSurvη (D : NNReal × ℝ → Bool → Prop) (aS : Bool → NNReal × ℝ)
    (ηon : NNReal × ℝ → ℝ) (a : NNReal × ℝ) : ℝ :=
  if ∃ t, aS t = a then ηon a else if D a false ∧ ¬ D a true then 0 else 1

/-- **Survival** in Example 1. A strategy survives the elimination of `D`-dominated strategies if
it is supported on the path by beliefs `ηon`, every type gets at least `L`, and no type gains
from an off-path action that is `D`-dominated for `L` but not for `H` when the firm believes `H`
and accepts. -/
theorem spence_survives_of {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {D : NNReal × ℝ → Bool → Prop} {aS : Bool → NNReal × ℝ} {ηon : NNReal × ℝ → ℝ}
    (hηon : ∀ a, 0 ≤ ηon a ∧ ηon a ≤ 1)
    (hB : ∀ t, sigBayesAt (spPrior α) aS (aS t) (spBelief (ηon (aS t))))
    (hon : ∀ t t', (spence L H).pay1 (aS t') (spResp L H ηon (aS t')) t ≤
      (spence L H).pay1 (aS t) (spResp L H ηon (aS t)) t)
    (hU : ∀ t, L ≤ (spence L H).pay1 (aS t) (spResp L H ηon (aS t)) t)
    (hoff : ∀ a, (∀ t, aS t ≠ a) → D a false → ¬ D a true → a.2 ≤ H → ∀ t,
      (spence L H).pay1 a true t ≤ (spence L H).pay1 (aS t) (spResp L H ηon (aS t)) t) :
    (spence L H).SurvivesDom D (spPrior α) aS := by
  classical
  set η := spSurvη D aS ηon with hηdef
  have hon_eq : ∀ t, η (aS t) = ηon (aS t) := fun t => by
    simp [hηdef, spSurvη, show ∃ t', aS t' = aS t from ⟨t, rfl⟩]
  have hresp : ∀ t, spResp L H η (aS t) = spResp L H ηon (aS t) := fun t => by
    simp only [spResp, hon_eq]
  have hη01 : ∀ a, 0 ≤ η a ∧ η a ≤ 1 := fun a => by
    simp only [hηdef, spSurvη]
    split_ifs
    · exact hηon a
    · norm_num
    · norm_num
  refine ⟨spResp L H η, fun a => spBelief (η a), spence_isSigPBE_of hη01 (fun t a => ?_)
    (fun a => ?_), fun a hoffa hnd t hDt => ?_⟩
  · rw [hresp]
    by_cases ha : ∃ t', aS t' = a
    · obtain ⟨t', rfl⟩ := ha
      rw [hresp]
      exact hon t t'
    · push Not at ha
      by_cases hD : D a false ∧ ¬ D a true
      · have hη0 : η a = 0 := by
          simp [hηdef, spSurvη, ha, hD]
        rw [spResp_zero hη0]
        by_cases hw : a.2 ≤ H
        · simp only [hw, decide_true]
          exact hoff a ha hD.1 hD.2 hw t
        · simp only [hw, decide_false]
          linarith [spence_pay1_false_nonpos hL hLH a t, hU t]
      · have hη1 : η a = 1 := by
          simp [hηdef, spSurvη, ha, hD]
        linarith [spence_pay_resp_one hL hLH hη1 t, hU t]
  · by_cases ha : ∃ t', aS t' = a
    · obtain ⟨t', rfl⟩ := ha
      rw [hon_eq]
      exact hB t'
    · push Not at ha
      exact claim_11_6_offpath _ _ ha _
  · have hnot : ∀ t', aS t' ≠ a := hoffa
    have hex : ¬ ∃ t', aS t' = a := fun ⟨t', ht'⟩ => hnot t' ht'
    by_cases hD : D a false ∧ ¬ D a true
    · have hη0 : η a = 0 := by simp [hηdef, spSurvη, hex, hD]
      cases t
      · simp [spBelief, hη0]
      · exact absurd hDt hD.2
    · have hη1 : η a = 1 := by simp [hηdef, spSurvη, hex, hD]
      cases t
      · obtain ⟨t', ht'⟩ := hnd
        cases t'
        · exact absurd hDt ht'
        · exact absurd ⟨hDt, ht'⟩ hD
      · simp [spBelief, hη1]

/-- **Non-survival** in Example 1. If an off-path action `a` with `w < H` is `D`-dominated for `L`
but not for `H`, and `H` prefers `a` (accepted) to its equilibrium action, the strategy does not
survive: beliefs must put all weight on `H` after `a`, the firm accepts, and `H` deviates. -/
theorem spence_not_survives_of {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {D : NNReal × ℝ → Bool → Prop} {aS : Bool → NNReal × ℝ} (a : NNReal × ℝ)
    (hoff : ∀ t, aS t ≠ a) (hDL : D a false) (hDH : ¬ D a true) (hw : a.2 < H)
    (hgain : (spence L H).pay1 (aS true) true true < (spence L H).pay1 a true true) :
    ¬ (spence L H).SurvivesDom D (spPrior α) aS := by
  rintro ⟨sS, μ, h, hR⟩
  have h0 : μ a false = 0 := hR a hoff ⟨true, hDH⟩ false hDL
  have hb := h.2.2.1 a
  obtain ⟨h1, -, -⟩ := spence_mean_mem hLH hb
  have h1' : μ a true = 1 := by linarith
  have hacc : sS a = true := by
    have := (claim_11_6_k_BR L H _ h1 a (sS a)).1 (h.1 a)
    cases hs : sS a
    · have := this.2 hs
      rw [h0, h1'] at this
      linarith
    · rfl
  have hdev := h.2.1 true a
  rw [hacc, spence_pbe_onpath_accept hL hLH h true] at hdev
  linarith

/-- The payoff of an accepted demand `(x⁺, w)` built from a real `x ≥ 0`. -/
theorem spence_pay1_mk {L H x : ℝ} (hx : 0 ≤ x) (w : ℝ) (t : Bool) :
    (spence L H).pay1 (Real.toNNReal x, w) true t = w - x / spTy L H t := by
  rw [spence_pay1_true, Real.coe_toNNReal _ hx]

theorem spSepη_mem (H : ℝ) (e : NNReal) (a : NNReal × ℝ) :
    0 ≤ spSepη H e a ∧ spSepη H e a ≤ 1 := by
  unfold spSepη
  split_ifs <;> norm_num

/-- On the path of the separating profile `L` earns `L` and `H` earns `H − e/H`. -/
theorem spSep_payoffs {L H : ℝ} (hLH : L < H) (e : NNReal) :
    (spence L H).pay1 (spSep L H e false) (spResp L H (spSepη H e) (spSep L H e false)) false = L ∧
      (spence L H).pay1 (spSep L H e true) (spResp L H (spSepη H e) (spSep L H e true)) true =
        H - e / H := by
  have hne' : ((0 : NNReal), L) ≠ (e, H) := by
    intro h
    have := congrArg Prod.snd h
    simp only at this
    linarith
  constructor
  · simp [spResp, spSepη, spSep, hne', spence, spTy]
  · simp [spResp, spSepη, spSep, spence, spTy]

/-- **Claim** (Tirole, p. 450), with Definition 1 read with best responses (the stronger
restriction of p. 448): "only one separating equilibrium survives once we eliminate weakly
dominated strategies when forming out-of-equilibrium beliefs": among the separating outcomes
`e ∈ [s, r]`, exactly the least-cost one `e = s` survives. (Any `(e', w)` with `w ≤ H` and
`e' > s` is dominated for `L` by `(0, w')`, `w' < L`, so `H` can demand nearly `H` with
education just above `s`.) -/
theorem claim_11_6_n {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α) (spSep L H e) ↔
      (e : ℝ) = spS L H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, hrH, hs0, -⟩ := spS_spR hL hLH
  have hpbe := spSep_isSigPBE (α := α) hL hLH hs hr
  obtain ⟨hUL, hUH⟩ := spSep_payoffs hLH e
  constructor
  · intro hsurv
    by_contra hne
    have hgt : spS L H < e := lt_of_le_of_ne hs (Ne.symm hne)
    set d : ℝ := ((e : ℝ) - spS L H) / (2 * H) with hd
    have hd0 : 0 < d := div_pos (by linarith) (by positivity)
    have hdH : d * H = ((e : ℝ) - spS L H) / 2 := by rw [hd]; field_simp
    have hsH : spS L H / H * H = spS L H := div_mul_cancel₀ _ hH.ne'
    have heH : (e : ℝ) / H * H = e := div_mul_cancel₀ _ hH.ne'
    set a : NNReal × ℝ := (Real.toNNReal (spS L H), H - d) with ha
    refine spence_not_survives_of hL hLH a (fun t => ?_) ?_ ?_ (by simp only [ha]; linarith) ?_
      hsurv
    · intro hta
      cases t
      · have := congrArg (fun x => (x.1 : ℝ)) hta
        simp only [spSep, Bool.false_eq_true, ite_false, NNReal.coe_zero, ha,
          Real.coe_toNNReal _ hs0.le] at this
        linarith
      · have := congrArg Prod.snd hta
        simp only [spSep, ite_true, ha] at this
        linarith
    · refine spence_weakDomBR_of hL hLH ?_
      rw [ha, spence_pay1_mk hs0.le]
      simp only [spTy, Bool.false_eq_true, ite_false]
      linarith
    · intro hdom
      have hb := spence_weakDomBR_bound hL hLH hdom (by simp only [ha]; linarith)
      rw [ha, spence_pay1_mk hs0.le] at hb
      simp only [spTy, ite_true] at hb
      have hr' : (e : ℝ) - spS L H ≤ (H - L) * (H - L) := by unfold spR at hr; unfold spS; nlinarith
      have hb' : (H - d - spS L H / H) * H < L * H := mul_lt_mul_of_pos_right hb hH
      have h3 : (H - d - spS L H / H) * H = H * H - ((e : ℝ) - spS L H) / 2 - spS L H := by
        rw [sub_mul, sub_mul, hdH, hsH]
      rw [h3] at hb'
      unfold spS at hb' hr'
      nlinarith
    · rw [show (spence L H).pay1 (spSep L H e true) true true = H - e / H by
        simp [spSep, spence, spTy], ha, spence_pay1_mk hs0.le]
      simp only [spTy, ite_true]
      nlinarith
  · intro he
    refine spence_survives_of hL hLH (ηon := spSepη H e) (spSepη_mem H e)
      (fun t => hpbe.2.2.2 _) (fun t t' => hpbe.2.1 t _) (fun t => ?_) (fun a _ hDL _ hw t => ?_)
    · cases t
      · rw [hUL]
      · rw [hUH]
        have : (e : ℝ) / H ≤ H - L := by
          rw [div_le_iff₀ hH]; unfold spR at hr; linarith
        linarith
    · have hb := spence_weakDomBR_bound hL hLH hDL hw
      cases t
      · rw [hUL]; exact hb.le
      · rw [hUH, he]
        exact spence_BR_bound_H hL hLH hb.le hw

/-- Under the literal Definition 1, if `H`'s equilibrium payoff `U` is below `H − L` there is a
demand `w' ∈ (0, H)` with `U < w' − Lw'/H` (education `e' = Lw'`, dominated for `L` only). -/
theorem spence_lit_dev {L H U : ℝ} (hL : 0 < L) (hLH : L < H) (hU0 : 0 ≤ U) (hU : U < H - L) :
    ∃ w', 0 < w' ∧ w' < H ∧ U < w' - L * w' / H := by
  have hH : 0 < H := hL.trans hLH
  set dd := H - L - U with hdd
  refine ⟨H - H * dd / (2 * (H - L)), ?_, ?_, ?_⟩
  · have : H * dd / (2 * (H - L)) < H := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · have : 0 < H * dd / (2 * (H - L)) := div_pos (by nlinarith) (by linarith)
    linarith
  · have e1 : (H - H * dd / (2 * (H - L))) - L * (H - H * dd / (2 * (H - L))) / H =
        (H - L) - dd / 2 := by
      have hHL : H - L ≠ 0 := by linarith
      field_simp
    rw [e1]
    linarith

/-- **Claim** (Tirole, p. 450) under Definition 1 read literally (all `a₂, a₂' ∈ {yes, no}`): a
separating outcome `e ∈ [s, r]` survives iff `e ≤ LH`. A demand is then dominated for `L` only
when `w' ≤ e'/L`, and the best such deviation gives `H` (nearly) `H − L`. -/
theorem claim_11_6_n_literal {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    (spence L H).SurvivesDom (spence L H).WeakDom (spPrior α) (spSep L H e) ↔
      (e : ℝ) ≤ L * H := by
  have hH : 0 < H := hL.trans hLH
  have hpbe := spSep_isSigPBE (α := α) hL hLH hs hr
  obtain ⟨hUL, hUH⟩ := spSep_payoffs hLH e
  have hUHL : L ≤ H - e / H := by
    have : (e : ℝ) / H ≤ H - L := by
      rw [div_le_iff₀ hH]; unfold spR at hr; linarith
    linarith
  have hpayH : (spence L H).pay1 (spSep L H e true) true true = H - e / H := by
    simp [spSep, spence, spTy]
  constructor
  · intro hsurv
    by_contra hgt
    rw [not_le] at hgt
    have hU : H - e / H < H - L := by
      have : L < (e : ℝ) / H := by rw [lt_div_iff₀ hH]; linarith
      linarith
    obtain ⟨w', hw0, hwH, hgain⟩ := spence_lit_dev hL hLH (by linarith) hU
    have hLw : 0 ≤ L * w' := by positivity
    set a : NNReal × ℝ := (Real.toNNReal (L * w'), w') with ha
    refine spence_not_survives_of hL hLH a (fun t hta => ?_) ?_ ?_ hwH ?_ hsurv
    · cases t
      · have := congrArg (fun x => (x.1 : ℝ)) hta
        simp only [spSep, Bool.false_eq_true, ite_false, NNReal.coe_zero, ha,
          Real.coe_toNNReal _ hLw] at this
        nlinarith
      · have := congrArg Prod.snd hta
        simp only [spSep, ite_true, ha] at this
        linarith
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw, spTy, Bool.false_eq_true, ite_false]
      rw [mul_div_cancel_left₀ _ hL.ne']
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw, spTy, ite_true, not_le]
      rw [div_lt_iff₀ hH]
      nlinarith
    · rw [hpayH, ha, spence_pay1_mk hLw]
      simpa [spTy] using hgain
  · intro hle
    refine spence_survives_of hL hLH (ηon := spSepη H e) (spSepη_mem H e)
      (fun t => hpbe.2.2.2 _) (fun t t' => hpbe.2.1 t _) (fun t => ?_) (fun a _ hDL _ hw t => ?_)
    · cases t
      · rw [hUL]
      · rw [hUH]; exact hUHL
    · rw [spence_weakDom_iff hL hLH] at hDL
      simp only [spTy, Bool.false_eq_true, ite_false] at hDL
      cases t
      · rw [hUL, spence_pay1_true]
        simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · rw [hUH]
        have := spence_lit_bound_H hL hLH hDL hw
        have : (e : ℝ) / H ≤ L := by rw [div_le_iff₀ hH]; linarith
        linarith

/-- **Correction** (Tirole, p. 450). Read literally, Definition 1 does not single out the
least-cost separating equilibrium: with `L = 3`, `H = 4` (so `s = 3`, `r = 4`) both `e = s` and
`e = r` survive. -/
theorem claim_11_6_n_printed_false (α : ℝ) :
    spS 3 4 = 3 ∧ spR 3 4 = 4 ∧
      (spence 3 4).SurvivesDom (spence 3 4).WeakDom (spPrior α) (spSep 3 4 3) ∧
      (spence 3 4).SurvivesDom (spence 3 4).WeakDom (spPrior α) (spSep 3 4 4) := by
  have hs : spS (3 : ℝ) 4 = 3 := by norm_num [spS]
  have hr : spR (3 : ℝ) 4 = 4 := by norm_num [spR]
  refine ⟨hs, hr, (claim_11_6_n_literal (by norm_num) (by norm_num) ?_ ?_).2 ?_,
    (claim_11_6_n_literal (by norm_num) (by norm_num) ?_ ?_).2 ?_⟩ <;> simp [hs, hr] <;> norm_num

/-! ### Pooling equilibria -/

/-- The pooling profile: both types choose `(e, w)`. -/
def spPool (e : NNReal) (w : ℝ) (_t : Bool) : NNReal × ℝ := (e, w)

/-- The pooling beliefs (Tirole, p. 450): the prior after `(e, w)`, `η(a₁) = 1` (type `L`) after
every other action. -/
noncomputable def spPoolη (α : ℝ) (e : NNReal) (w : ℝ) (a : NNReal × ℝ) : ℝ :=
  if a = (e, w) then α else 1

theorem spPoolη_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (e : NNReal) (w : ℝ)
    (a : NNReal × ℝ) : 0 ≤ spPoolη α e w a ∧ spPoolη α e w a ≤ 1 := by
  unfold spPoolη
  split_ifs <;> constructor <;> linarith

/-- On the pooling path the firm accepts iff `w ≤ M`, and then type `t₁` earns `w − e/t₁`. -/
theorem spPool_payoff {L H α : ℝ} {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (t : Bool) :
    (spence L H).pay1 (spPool e w t) (spResp L H (spPoolη α e w) (spPool e w t)) t =
      w - e / spTy L H t := by
  have : spResp L H (spPoolη α e w) (e, w) = true := by
    simp only [spResp, spPoolη, ite_true, decide_eq_true_eq]
    exact hw
  simp only [spPool, this, spence_pay1_true]

/-- **Claim** (Tirole, p. 450), for any pooling demand: both types choosing `(e, w)` is a PBE
outcome iff `w ≤ M` (the firm accepts at the prior) and `L ≤ w − e/L` (the most profitable
deviation is `e' = 0`, which with beliefs `η(e') = 1` yields `L`). -/
theorem claim_11_6_o_iff {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (e : NNReal) (w : ℝ) :
    (∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool e w) sS μ) ↔
      w ≤ spMean L H α ∧ L ≤ w - e / L := by
  have hH : 0 < H := hL.trans hLH
  constructor
  · rintro ⟨sS, μ, h⟩
    have h' : (spence L H).IsSigPBE (spPrior α) (fun _ => ((e, w) : NNReal × ℝ)) sS μ := h
    obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
    have hacc : sS (e, w) = true := spence_pbe_onpath_accept hL hLH h false
    have hbr := (claim_11_6_k_BR L H _ (by rw [hb1, hb2]; ring) _ _).1
      (hacc ▸ h.1 (e, w))
    rw [hb1, hb2] at hbr
    have hge := spence_pbe_eqPay_ge hLH h false
    rw [spence_pbe_eqPay hL hLH h] at hge
    refine ⟨hbr.1 rfl, ?_⟩
    simpa [spPool, spTy] using hge
  · rintro ⟨hw, hLw⟩
    refine ⟨_, _, spence_isSigPBE_of (spPoolη_mem hα0 hα1 e w) (fun t a => ?_)
      (spence_bayes_pool (by simp [spPoolη]))⟩
    rw [spPool_payoff hw]
    have hUt : L ≤ w - e / spTy L H t := by
      cases t
      · simpa [spTy] using hLw
      · have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
        simp only [spTy, ite_true]
        linarith
    by_cases ha : a = (e, w)
    · subst ha
      rw [← spPool_payoff hw t]
      rfl
    · have hη : spPoolη α e w a = 1 := by simp [spPoolη, ha]
      linarith [spence_pay_resp_one hL hLH hη t]

/-- **Claim** (Tirole, p. 450). With the wage `M`, any education `e` with `M − e/L ≥ L` defines a
pooling equilibrium, and only those: a continuum `e ∈ [0, v]` with `0 < v < s` (for
`0 < α < 1`). -/
theorem claim_11_6_o {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (e : NNReal) :
    ((∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool e (spMean L H α)) sS μ) ↔
      L ≤ spMean L H α - e / L) ∧
      ((∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool e (spMean L H α)) sS μ) ↔
        (e : ℝ) ≤ spV L H α) ∧ 0 < spV L H α ∧ spV L H α < spS L H := by
  have h1 := claim_11_6_o_iff hL hLH hα0.le hα1.le e (spMean L H α)
  have hiff : L ≤ spMean L H α - e / L ↔ (e : ℝ) ≤ spV L H α := by
    unfold spV
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hL]
    constructor <;> intro h <;> linarith
  refine ⟨h1.trans ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩, ?_, ?_, ?_⟩
  · exact (h1.trans ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩).trans hiff
  · unfold spV spMean
    rw [show α * L + (1 - α) * H - L = (1 - α) * (H - L) by ring]
    exact mul_pos hL (mul_pos (by linarith) (by linarith))
  · unfold spV spMean spS
    rw [show α * L + (1 - α) * H - L = (1 - α) * (H - L) by ring]
    nlinarith [mul_pos hL (mul_pos hα0 (sub_pos.2 hLH))]

/-- The pooling profile with `w ≤ M` and `L ≤ w − e/L` and the pooling beliefs is a PBE. -/
theorem spPool_isSigPBE {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).IsSigPBE (spPrior α) (spPool e w) (spResp L H (spPoolη α e w))
      (fun a => spBelief (spPoolη α e w a)) := by
  refine spence_isSigPBE_of (spPoolη_mem hα0 hα1 e w) (fun t a => ?_)
    (spence_bayes_pool (by simp [spPoolη]))
  rw [spPool_payoff hw]
  have hUt : L ≤ w - e / spTy L H t := by
    cases t
    · simpa [spTy] using hLw
    · have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
      simp only [spTy, ite_true]
      linarith
  by_cases ha : a = (e, w)
  · subst ha
    rw [← spPool_payoff hw t]
    rfl
  · have hη : spPoolη α e w a = 1 := by simp [spPoolη, ha]
    linarith [spence_pay_resp_one hL hLH hη t]

/-- **Claim** (Tirole, p. 450), with Definition 1 read with best responses: a pooling PBE outcome
`(e, w)` survives the elimination of weakly dominated strategies iff `H` does not prefer demanding
(nearly) `H` with education (just above) `s`: `H − s/H ≤ w − e/H`. -/
theorem claim_11_6_p_BR {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α) (spPool e w) ↔
      H - spS L H / H ≤ w - e / H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, -, hs0, -⟩ := spS_spR hL hLH
  have hpbe := spPool_isSigPBE hL hLH hα0 hα1 hw hLw
  have hUH : L ≤ w - e / H := by
    have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
    linarith
  have hpayH : (spence L H).pay1 (spPool e w true) true true = w - e / H := by
    simp [spPool, spence, spTy]
  constructor
  · intro hsurv
    by_contra hlt
    rw [not_le] at hlt
    set g := H - spS L H / H - (w - e / H) with hg
    have hg0 : 0 < g := by linarith
    set a : NNReal × ℝ := (Real.toNNReal (spS L H), H - g / 2) with ha
    have hpa : ∀ t, (spence L H).pay1 a true t = H - g / 2 - spS L H / spTy L H t := fun t => by
      rw [ha, spence_pay1_mk hs0.le]
    refine spence_not_survives_of hL hLH a (fun t hta => ?_) ?_ ?_ (by simp only [ha]; linarith)
      ?_ hsurv
    · have h1 := congrArg (fun x => (spence L H).pay1 x true true) hta
      simp only [spPool] at h1
      rw [hpa] at h1
      have h2 : (spence L H).pay1 ((e, w) : NNReal × ℝ) true true = w - e / H := by
        simp [spence, spTy]
      simp only [spTy, ite_true] at h1
      linarith
    · refine spence_weakDomBR_of hL hLH ?_
      rw [hpa]
      simp only [spTy, Bool.false_eq_true, ite_false]
      linarith
    · intro hdom
      have hb := spence_weakDomBR_bound hL hLH hdom (by simp only [ha]; linarith)
      rw [hpa] at hb
      simp only [spTy, ite_true] at hb
      linarith
    · rw [hpayH, hpa]
      simp only [spTy, ite_true]
      linarith
  · intro hle
    refine spence_survives_of hL hLH (ηon := spPoolη α e w) (spPoolη_mem hα0 hα1 e w)
      (fun t => spence_bayes_pool (by simp [spPoolη]) _) (fun t t' => le_rfl) (fun t => ?_)
      (fun a _ hDL _ hwa t => ?_)
    · rw [spPool_payoff hw]
      cases t
      · simpa [spTy] using hLw
      · simpa [spTy] using hUH
    · have hb := spence_weakDomBR_bound hL hLH hDL hwa
      rw [spPool_payoff hw]
      cases t
      · simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · simp only [spTy, ite_true]
        exact (spence_BR_bound_H hL hLH hb.le hwa).trans hle

/-- **Claim** (Tirole, p. 450), with Definition 1 read literally: a pooling PBE outcome `(e, w)`
survives iff `H − L ≤ w − e/H`. -/
theorem claim_11_6_p_literal {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).SurvivesDom (spence L H).WeakDom (spPrior α) (spPool e w) ↔
      H - L ≤ w - e / H := by
  have hH : 0 < H := hL.trans hLH
  have hUH : L ≤ w - e / H := by
    have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
    linarith
  have hpayH : (spence L H).pay1 (spPool e w true) true true = w - e / H := by
    simp [spPool, spence, spTy]
  constructor
  · intro hsurv
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨w', hw0, hwH, hgain⟩ := spence_lit_dev hL hLH (by linarith) hlt
    have hLw' : 0 ≤ L * w' := by positivity
    set a : NNReal × ℝ := (Real.toNNReal (L * w'), w') with ha
    have hpa : (spence L H).pay1 a true true = w' - L * w' / H := by
      rw [ha, spence_pay1_mk hLw']
      simp [spTy]
    refine spence_not_survives_of hL hLH a (fun t hta => ?_) ?_ ?_ hwH ?_ hsurv
    · have h1 := congrArg (fun x => (spence L H).pay1 x true true) hta
      simp only [spPool] at h1
      rw [hpa] at h1
      have h2 : (spence L H).pay1 ((e, w) : NNReal × ℝ) true true = w - e / H := by
        simp [spence, spTy]
      linarith
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw', spTy, Bool.false_eq_true, ite_false]
      rw [mul_div_cancel_left₀ _ hL.ne']
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw', spTy, ite_true, not_le]
      rw [div_lt_iff₀ hH]
      nlinarith
    · rw [hpayH, hpa]
      exact hgain
  · intro hle
    refine spence_survives_of hL hLH (ηon := spPoolη α e w) (spPoolη_mem hα0 hα1 e w)
      (fun t => spence_bayes_pool (by simp [spPoolη]) _) (fun t t' => le_rfl) (fun t => ?_)
      (fun a _ hDL _ hwa t => ?_)
    · rw [spPool_payoff hw]
      cases t
      · simpa [spTy] using hLw
      · simpa [spTy] using hUH
    · rw [spence_weakDom_iff hL hLH] at hDL
      simp only [spTy, Bool.false_eq_true, ite_false] at hDL
      rw [spPool_payoff hw]
      cases t
      · rw [spence_pay1_true]
        simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · simp only [spTy, ite_true]
        exact (spence_lit_bound_H hL hLH hDL hwa).trans hle

/-- **Claim** (Tirole, p. 450), with best responses and Tirole's pooling wage `M`: the pooling
education levels that survive are exactly `e ≤ (H − L)(L − αH)`, a strict subset of `[0, v]`
for `0 < α < 1`. -/
theorem claim_11_6_p_BR_M {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {e : NNReal} (he : (e : ℝ) ≤ spV L H α) :
    (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α) (spPool e (spMean L H α)) ↔
      (e : ℝ) ≤ (H - L) * (L - α * H) := by
  have hH : 0 < H := hL.trans hLH
  have hLw : L ≤ spMean L H α - e / L := by
    have : (e : ℝ) / L ≤ spMean L H α - L := by
      rw [div_le_iff₀ hL]; unfold spV at he; linarith
    linarith
  rw [claim_11_6_p_BR hL hLH hα0 hα1 le_rfl hLw]
  have key : H - spS L H / H ≤ spMean L H α - e / H ↔
      spS L H / H - e / H ≥ H - spMean L H α := by constructor <;> intro h <;> linarith
  rw [key, ← sub_div, ge_iff_le, le_div_iff₀ hH]
  unfold spS spMean
  constructor <;> intro h <;> nlinarith

/-- **Correction** (Tirole, p. 450): "the simple elimination of weakly dominated strategies does
not reduce the set of pooling equilibria" is false when Definition 1 is read with best responses
(the reading needed for the separating selection, `claim_11_6_n`): for every `0 < α < 1` the
pooling PBE at `(v, M)` does not survive. -/
theorem claim_11_6_p_printed_false {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α)
    (hα1 : α < 1) :
    (∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool (Real.toNNReal (spV L H α))
      (spMean L H α)) sS μ) ∧
      ¬ (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α)
        (spPool (Real.toNNReal (spV L H α)) (spMean L H α)) := by
  obtain ⟨-, -, hv0, -⟩ := claim_11_6_o hL hLH hα0 hα1 0
  have hv : ((Real.toNNReal (spV L H α) : NNReal) : ℝ) = spV L H α :=
    Real.coe_toNNReal _ hv0.le
  refine ⟨(claim_11_6_o hL hLH hα0 hα1 _).2.1.2 hv.le, ?_⟩
  rw [claim_11_6_p_BR_M hL hLH hα0.le hα1.le hv.le, hv, not_le]
  unfold spV spMean
  nlinarith [mul_pos hα0 (mul_pos (sub_pos.2 hLH) (sub_pos.2 hLH))]

/-- **Claim** (Tirole, p. 450), with Definition 1 read literally: when `H ≤ 2L` the elimination
does not reduce the set of pooling equilibria (every pooling PBE outcome survives). -/
theorem claim_11_6_p {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h2 : H ≤ 2 * L) {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).SurvivesDom (spence L H).WeakDom (spPrior α) (spPool e w) := by
  have hH : 0 < H := hL.trans hLH
  refine (claim_11_6_p_literal hL hLH hα0 hα1 hw hLw).2 ?_
  have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
  linarith

/-- **Correction** (Tirole, p. 450): even read literally, the elimination can reduce the set of
pooling equilibria: with `L = 1`, `H = 10`, `α = 1/2` (`M = 11/2`) pooling at `(0, M)` is a PBE
but does not survive (type `H` can demand `w' < 10` with education `w'`, which is dominated for
`L` only). -/
theorem claim_11_6_p_literal_false :
    (∃ sS μ, (spence 1 10).IsSigPBE (spPrior (1 / 2)) (spPool 0 (spMean 1 10 (1 / 2))) sS μ) ∧
      ¬ (spence 1 10).SurvivesDom (spence 1 10).WeakDom (spPrior (1 / 2))
        (spPool 0 (spMean 1 10 (1 / 2))) := by
  have hM : spMean (1 : ℝ) 10 (1 / 2) = 11 / 2 := by norm_num [spMean]
  refine ⟨(claim_11_6_o_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).2
    ⟨le_rfl, by rw [hM]; norm_num⟩, ?_⟩
  rw [claim_11_6_p_literal (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [hM]; norm_num), hM]
  norm_num

/-! ### The intuitive criterion -/

/-- **The intuitive criterion in Example 1.** A PBE fails the (corrected) intuitive criterion if
there is an off-path action `a₁` with `w < H` that `L` (accepted) likes less than its equilibrium
payoff, while `H` (accepted) likes it more: take `J = {L}`; then `BR(T₁ − J, a₁) = {yes}`. -/
theorem spence_failsIC_of_dev {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (a : NNReal × ℝ) (hoff : ∀ t, aS t ≠ a)
    (hw : a.2 < H) (hLd : (spence L H).pay1 a true false < (spence L H).eqPay aS sS false)
    (hHd : (spence L H).eqPay aS sS true < (spence L H).pay1 a true true) :
    (spence L H).FailsIC ((spence L H).eqPay aS sS) aS := by
  have hUL := spence_pbe_eqPay_ge hLH h false
  have hT : true ∈ (spence L H).BRon Set.univ a := spence_true_mem_BRon_H (Set.mem_univ _) hw.le
  refine ⟨a, hoff, {false}, ⟨true, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun b _ => ?_, true, hT, hLd⟩
    cases b
    · linarith [spence_pay1_false_nonpos hL hLH a false]
    · exact hLd.le
  · rw [spence_BRon_H_eq hLH hw hb]
    exact ⟨true, by simp, hHd⟩

/-- **Claim** (Tirole, p. 450): "the intuitive criterion eliminates [all pooling equilibria]".
In every PBE in which both types choose the same `A = (e, w)` (`α > 0`), the deviation
`B = (e + δe, w + δw)` with `δe/H < δw < δe/L` (here `δw = (H − w)/4`,
`δe = (H − w)(L + H)/8`) is equilibrium dominated for `L` but not for `H`; believed to come from
`H` it is accepted (`w + δw < H` since `w ≤ M < H`), and `H` prefers it. -/
theorem claim_11_6_q {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hpool : aS false = aS true) :
    (spence L H).FailsIC ((spence L H).eqPay aS sS) aS := by
  have hH : 0 < H := hL.trans hLH
  rcases hx : aS true with ⟨e, w⟩
  have haS : aS = fun _ => ((e, w) : NNReal × ℝ) := by
    funext t; cases t
    · rw [hpool, hx]
    · exact hx
  have h' : (spence L H).IsSigPBE (spPrior α) (fun _ => ((e, w) : NNReal × ℝ)) sS μ :=
    haS ▸ h
  obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
  have hacc : sS (e, w) = true := spence_pbe_onpath_accept hL hLH h' false
  have hbr := (claim_11_6_k_BR L H _ (by rw [hb1, hb2]; ring) _ _).1 (hacc ▸ h'.1 (e, w))
  rw [hb1, hb2] at hbr
  have hwM : w ≤ α * L + (1 - α) * H := hbr.1 rfl
  have hwH : w < H := by nlinarith
  set D := H - w with hD
  have hD0 : 0 < D := by linarith
  have hde0 : 0 ≤ (e : ℝ) + D * (L + H) / 8 := by
    have := e.coe_nonneg
    positivity
  set a : NNReal × ℝ := (Real.toNNReal ((e : ℝ) + D * (L + H) / 8), w + D / 4) with ha
  have hpa : ∀ t, (spence L H).pay1 a true t =
      w - e / spTy L H t + (D / 4 - D * (L + H) / 8 / spTy L H t) := fun t => by
    rw [ha, spence_pay1_mk hde0, add_div]
    ring
  have hU : ∀ t, (spence L H).eqPay aS sS t = w - e / spTy L H t := fun t => by
    rw [spence_pbe_eqPay hL hLH h, congrFun haS t]
  refine spence_failsIC_of_dev hL hLH h a (fun t hta => ?_) (by simp only [ha]; linarith) ?_ ?_
  · have := congrArg (fun x => (x.1 : ℝ)) hta
    rw [congrFun haS t] at this
    simp only [ha, Real.coe_toNNReal _ hde0] at this
    nlinarith
  · rw [hpa, hU]
    simp only [spTy, Bool.false_eq_true, ite_false]
    have : D / 4 < D * (L + H) / 8 / L := by
      rw [lt_div_iff₀ hL]; nlinarith
    linarith
  · rw [hpa, hU]
    simp only [spTy, ite_true]
    have : D * (L + H) / 8 / H < D / 4 := by
      rw [div_lt_iff₀ hH]; nlinarith
    linarith

/-- **The hybrid intuitive criterion in Example 1.** A hybrid PBE fails it if there is an
action `a₁` with `w < H` that `L` (accepted) likes less than his equilibrium payoff `≥ L`
while `H` (accepted) likes it more; such an action is never sent (`J = {L}`). -/
theorem spence_failsICHybrid_of_dev {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {σ : Bool → NNReal × ℝ → ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigHybridPBE (spPrior α) σ sS μ) {uS : Bool → ℝ}
    (hu : ∀ t a, 0 < σ t a → uS t = (spence L H).pay1 a (sS a) t) (hUL : ∀ t, L ≤ uS t)
    (a : NNReal × ℝ) (hw : a.2 < H) (hLd : (spence L H).pay1 a true false < uS false)
    (hHd : uS true < (spence L H).pay1 a true true) :
    (spence L H).FailsICHybrid uS σ := by
  obtain ⟨h0, -, -, hopt, -, -⟩ := h
  have hT : true ∈ (spence L H).BRon Set.univ a := spence_true_mem_BRon_H (Set.mem_univ _) hw.le
  -- `a` is sent by no type
  have hoff : ∀ t, σ t a = 0 := by
    intro t
    by_contra hne
    have hpos : 0 < σ t a := lt_of_le_of_ne (h0 t a) (Ne.symm hne)
    have hut := hu t a hpos
    cases hs : sS a
    · rw [hs] at hut
      linarith [spence_pay1_false_nonpos hL hLH a t, hUL t]
    · rw [hs] at hut
      cases t
      · linarith
      · linarith
  refine ⟨a, hoff, {false}, ⟨true, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun b _ => ?_, true, hT, hLd⟩
    cases b
    · linarith [spence_pay1_false_nonpos hL hLH a false, hUL false]
    · exact hLd.le
  · rw [spence_BRon_H_eq hLH hw hb]
    exact ⟨true, by simp, hHd⟩

/-- **Claim** (Tirole, p. 450, and footnote 35): "the intuitive criterion also disposes of the
mixed-strategy (or hybrid or semi-separating) equilibria". In every hybrid PBE of Example 1
(`0 < α < 1`) in which some action `A = (e, w)` is sent with positive probability by both
types, the deviation `B = (e + δe, w + δw)` of `claim_11_6_q` is never sent, is equilibrium
dominated for `L` but not for `H`, and is accepted when believed to come from `H`; so the PBE
fails the (hybrid) intuitive criterion. -/
theorem footnote_11_35 {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {σ : Bool → NNReal × ℝ → ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigHybridPBE (spPrior α) σ sS μ) {e : NNReal} {w : ℝ}
    (hLa : 0 < σ false (e, w)) (hHa : 0 < σ true (e, w)) {uS : Bool → ℝ}
    (hu : ∀ t a, 0 < σ t a → uS t = (spence L H).pay1 a (sS a) t) :
    (spence L H).FailsICHybrid uS σ := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, -, hBR, hopt, hbel, hbay⟩ := id h
  -- every type gets at least `L`
  have hUL : ∀ t, L ≤ uS t := by
    intro t
    obtain ⟨a, ha⟩ : ∃ a, 0 < σ t a := by
      cases t
      · exact ⟨_, hLa⟩
      · exact ⟨_, hHa⟩
    by_contra hlt
    rw [not_le] at hlt
    set u := uS t
    have hw : ((0 : NNReal), (u + L) / 2).2 < L := by simp only; linarith
    have hacc := (claim_11_6_k hLH (hbel _) _).2.1 hw _ (hBR _)
    have hdev := hopt t a ha ((0 : NNReal), (u + L) / 2)
    rw [hacc, spence_pay1_true, ← hu t a ha] at hdev
    simp only [NNReal.coe_zero, zero_div, sub_zero] at hdev
    linarith
  -- `A` is accepted
  have hacc : sS (e, w) = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    have := hu false _ hLa
    rw [hne] at this
    linarith [spence_pay1_false_nonpos hL hLH (e, w) false, hUL false]
  -- the posterior at `A` puts positive weight on `L`, so `w < H`
  obtain ⟨hs1, hlo, hhi⟩ := spence_mean_mem hLH (hbel (e, w))
  have hbF := hbay (e, w) false
  have hsum : ∑ t', spPrior α t' * σ t' (e, w) =
      α * σ false (e, w) + (1 - α) * σ true (e, w) := by
    simp [spPrior]
    ring
  rw [hsum] at hbF
  simp only [spPrior, Bool.false_eq_true, ite_false] at hbF
  have hμF : 0 < μ (e, w) false := by
    by_contra hle
    rw [not_lt] at hle
    have : 0 < α * σ false (e, w) := mul_pos hα0 hLa
    have : 0 ≤ α * σ false (e, w) + (1 - α) * σ true (e, w) := by
      have := mul_pos (sub_pos.2 hα1) hHa
      positivity
    nlinarith
  have hwE := ((claim_11_6_k_BR L H _ hs1 _ _).1 (hacc ▸ hBR (e, w))).1 rfl
  have hwH : w < H := by nlinarith
  -- the deviation `B`
  set D := H - w with hD
  have hD0 : 0 < D := by linarith
  have hde0 : 0 ≤ (e : ℝ) + D * (L + H) / 8 := by
    have := e.coe_nonneg
    positivity
  set a : NNReal × ℝ := (Real.toNNReal ((e : ℝ) + D * (L + H) / 8), w + D / 4) with ha
  have hpa : ∀ t, (spence L H).pay1 a true t =
      w - e / spTy L H t + (D / 4 - D * (L + H) / 8 / spTy L H t) := fun t => by
    rw [ha, spence_pay1_mk hde0, add_div]
    ring
  have hU : ∀ t, uS t = w - e / spTy L H t := fun t => by
    have : 0 < σ t (e, w) := by cases t <;> assumption
    rw [hu t _ this, hacc, spence_pay1_true]
  refine spence_failsICHybrid_of_dev hL hLH h hu hUL a (by simp only [ha]; linarith) ?_ ?_
  · rw [hpa, hU]
    simp only [spTy, Bool.false_eq_true, ite_false]
    have : D / 4 < D * (L + H) / 8 / L := by
      rw [lt_div_iff₀ hL]; nlinarith
    linarith
  · rw [hpa, hU]
    simp only [spTy, ite_true]
    have : D * (L + H) / 8 / H < D / 4 := by
      rw [div_lt_iff₀ hH]; nlinarith
    linarith

/-- In a separating PBE the high type's equilibrium payoff is at most `H − s/H`, with equality
only at `(s, H)`. -/
theorem spence_sep_eqPayH_le {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α)
    (hα1 : α < 1) {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    (spence L H).eqPay aS sS true ≤ H - spS L H / H ∧
      ((spence L H).eqPay aS sS true = H - spS L H / H →
        aS true = (Real.toNNReal (spS L H), H)) := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hw, h1, h2⟩ := claim_11_6_m_IC hL hLH hα0 hα1 h hne
  rw [spence_pbe_eqPay hL hLH h]
  simp only [spTy, ite_true]
  have hmul : ∀ x : ℝ, x / H * H = x := fun x => div_mul_cancel₀ x hH.ne'
  refine ⟨?_, fun heq => ?_⟩
  · have : ((aS true).1 : ℝ) / H ≥ spS L H / H - (H - (aS true).2) := by
      rw [ge_iff_le, ← sub_nonneg]
      have e1 : ((aS true).1 : ℝ) / H - (spS L H / H - (H - (aS true).2)) =
          (((aS true).1 : ℝ) - spS L H + H * (H - (aS true).2)) / H := by
        field_simp
        ring
      rw [e1]
      apply div_nonneg _ hH.le
      unfold spS
      nlinarith
    linarith
  · have e2 : ((aS true).1 : ℝ) = spS L H - H * (H - (aS true).2) := by
      have := congrArg (· * H) heq
      simp only [sub_mul, hmul] at this
      linarith
    have hwH : (aS true).2 = H := by
      unfold spS at e2
      nlinarith
    rw [hwH, sub_self, mul_zero, sub_zero] at e2
    refine Prod.ext ?_ hwH
    rw [← NNReal.coe_inj, e2, Real.coe_toNNReal _ (spS_spR hL hLH).2.2.1.le]

/-- **Claim** (Tirole, p. 450): "in this game the intuitive criterion selects a unique
pure-strategy equilibrium" — the least-cost separating one. (i) The separating PBE in which `L`
chooses `(0, L)` and `H` chooses `(s, H)` satisfies the intuitive criterion; (ii) every PBE
satisfying it (`0 < α < 1`) has this sender strategy. -/
theorem claim_11_6_s {L H α : ℝ} (hL : 0 < L) (hLH : L < H) :
    ((spence L H).IsSigPBE (spPrior α) (spSep L H (Real.toNNReal (spS L H)))
        (spResp L H (spSepη H (Real.toNNReal (spS L H))))
        (fun a => spBelief (spSepη H (Real.toNNReal (spS L H)) a)) ∧
      ¬ (spence L H).FailsIC ((spence L H).eqPay (spSep L H (Real.toNNReal (spS L H)))
        (spResp L H (spSepη H (Real.toNNReal (spS L H))))) (spSep L H (Real.toNNReal (spS L H))))
      ∧ (0 < α → α < 1 → ∀ (aS : Bool → NNReal × ℝ) (sS : NNReal × ℝ → Bool)
        (μ : NNReal × ℝ → Bool → ℝ), (spence L H).IsSigPBE (spPrior α) aS sS μ →
          ¬ (spence L H).FailsIC ((spence L H).eqPay aS sS) aS →
            aS = spSep L H (Real.toNNReal (spS L H))) := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, hrH, hs0, hsr⟩ := spS_spR hL hLH
  set e := Real.toNNReal (spS L H) with he
  have hec : (e : ℝ) = spS L H := Real.coe_toNNReal _ hs0.le
  refine ⟨⟨spSep_isSigPBE hL hLH hec.ge (hec ▸ hsr.le), ?_⟩, ?_⟩
  · obtain ⟨hUL, hUH⟩ := spSep_payoffs hLH e
    set uS := (spence L H).eqPay (spSep L H e) (spResp L H (spSepη H e)) with huS
    have hu0 : uS false = L := hUL
    have hu1 : uS true = H - spS L H / H := by rw [← hec]; exact hUH
    have hsH : spS L H / H ≤ H - L := by
      rw [div_le_iff₀ hH]; unfold spS; nlinarith
    have hge : ∀ t, L ≤ uS t := fun t => by
      cases t
      · rw [hu0]
      · rw [hu1]; linarith
    rintro ⟨a, -, J, ⟨t0, ht0⟩, hJ, hck⟩
    by_cases hLJ : false ∈ J
    · have hHJ : true ∉ J := by
        cases t0
        · exact absurd hLJ ht0
        · exact ht0
      have hHc : true ∈ Jᶜ := hHJ
      by_cases hw : a.2 ≤ H
      · have hdom := (hJ false hLJ).1 true (spence_true_mem_BRon_H (Set.mem_univ _) hw)
        rw [hu0] at hdom
        obtain ⟨t, htJ, hlt⟩ := hck true (spence_true_mem_BRon_H hHc hw)
        cases t
        · exact htJ hLJ
        · rw [hu1] at hlt
          linarith [spence_BR_bound_H hL hLH hdom hw]
      · obtain ⟨t, -, hlt⟩ := hck false (spence_false_mem_BRon_H hHc (le_of_not_ge hw))
        linarith [spence_pay1_false_nonpos hL hLH a t, hge t]
    · have hLc : false ∈ Jᶜ := hLJ
      by_cases hw : a.2 ≤ L
      · obtain ⟨t, -, hlt⟩ := hck true (spence_true_mem_BRon_L hLc hw)
        rw [spence_pay1_true] at hlt
        have := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
        linarith [hge t]
      · obtain ⟨t, -, hlt⟩ := hck false (spence_false_mem_BRon_L hLc (le_of_not_ge hw))
        linarith [spence_pay1_false_nonpos hL hLH a t, hge t]
  · intro hα0 hα1 aS sS μ h hIC
    by_cases hpool : aS false = aS true
    · exact absurd (claim_11_6_q hL hLH hα0 h hpool) hIC
    have hl := claim_11_6_l hL hLH hα0 hα1 h hpool
    obtain ⟨hle, heq⟩ := spence_sep_eqPayH_le hL hLH hα0 hα1 h hpool
    have hUL : (spence L H).eqPay aS sS false = L := by
      rw [spence_pbe_eqPay hL hLH h, hl]
      simp [spTy]
    by_cases hlt : (spence L H).eqPay aS sS true < H - spS L H / H
    · exfalso
      apply hIC
      set g := H - spS L H / H - (spence L H).eqPay aS sS true with hg
      have hg0 : 0 < g := by linarith
      set a : NNReal × ℝ := (e, H - g / 2) with ha
      have hpa : ∀ t, (spence L H).pay1 a true t = H - g / 2 - spS L H / spTy L H t :=
        fun t => by rw [ha, spence_pay1_true, hec]
      refine spence_failsIC_of_dev hL hLH h a (fun t hta => ?_) (by simp only [ha]; linarith)
        ?_ ?_
      · cases t
        · have := congrArg (fun x => (x.1 : ℝ)) hta
          rw [hl] at this
          simp only [NNReal.coe_zero, ha, hec] at this
          linarith
        · have h1 := congrArg (fun x => (spence L H).pay1 x true true) hta
          have h2 : (spence L H).eqPay aS sS true = (spence L H).pay1 (aS true) true true := by
            rw [spence_pbe_eqPay hL hLH h, spence_pay1_true]
          have h3 := hpa true
          simp only [spTy, ite_true] at h3
          linarith
      · rw [hpa, hUL]
        simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · rw [hpa]
        simp only [spTy, ite_true]
        linarith
    · have hHt := heq (le_antisymm hle (not_lt.1 hlt))
      funext t
      cases t
      · rw [hl]; rfl
      · rw [hHt]; rfl

/-- **Footnote 31** (Tirole, p. 449): "one could also think of equilibria in which
`E(t₁ | a₁) > w(a₁)`; however, such equilibria actually do not satisfy the refinement
criteria". Pooling at `(0, L)` is a PBE with `E(t₁ | a₁) = M > L = w` (`0 < α < 1`), it fails the
intuitive criterion, and in every PBE satisfying the criterion each type is paid its
productivity. -/
theorem footnote_11_31 {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool 0 L) sS μ) ∧ L < spMean L H α ∧
      (∀ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool 0 L) sS μ →
        (spence L H).FailsIC ((spence L H).eqPay (spPool 0 L) sS) (spPool 0 L)) ∧
      ∀ aS sS μ, (spence L H).IsSigPBE (spPrior α) aS sS μ →
        ¬ (spence L H).FailsIC ((spence L H).eqPay aS sS) aS →
          (aS false).2 = L ∧ (aS true).2 = H := by
  have hM : L < spMean L H α := by unfold spMean; nlinarith
  refine ⟨(claim_11_6_o_iff hL hLH hα0.le hα1.le 0 L).2 ⟨hM.le, by simp⟩, hM,
    fun sS μ h => claim_11_6_q hL hLH hα0 h rfl, fun aS sS μ h hIC => ?_⟩
  rw [(claim_11_6_s (α := α) hL hLH).2 hα0 hα1 aS sS μ h hIC]
  simp [spSep]

/-- **Footnote 34** (Tirole, p. 450): the selected equilibrium is discontinuous in the firm's
beliefs. When it is common knowledge that the worker is of type `H` (`α = 0`, the firm always
believes `H`) the worker invests nothing and obtains `H`: pooling at `(0, H)` is then a PBE, and
`(0, H)` is `H`'s unique best action. For every `0 < α < 1` the intuitive criterion selects
`e(H) = s = L(H − L) > 0`, which does not depend on `α` and so does not converge to `0` as
`α → 0`. -/
theorem footnote_11_34 {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    (spence L H).IsSigPBE (spPrior 0) (spPool 0 H) (spResp L H fun _ => 0)
        (fun _ => spBelief 0) ∧
      (∀ a : NNReal × ℝ, (spence L H).pay1 a (spResp L H (fun _ => 0) a) true ≤ H ∧
        ((spence L H).pay1 a (spResp L H (fun _ => 0) a) true = H → a = (0, H))) ∧
      0 < spS L H ∧
      ∀ α, 0 < α → α < 1 → ∀ (aS : Bool → NNReal × ℝ) (sS : NNReal × ℝ → Bool)
        (μ : NNReal × ℝ → Bool → ℝ), (spence L H).IsSigPBE (spPrior α) aS sS μ →
          ¬ (spence L H).FailsIC ((spence L H).eqPay aS sS) aS → ((aS true).1 : ℝ) = spS L H := by
  have hH : 0 < H := hL.trans hLH
  have hs0 := (spS_spR hL hLH).2.2.1
  have hbest : ∀ a : NNReal × ℝ, (spence L H).pay1 a (spResp L H (fun _ => 0) a) true ≤ H ∧
      ((spence L H).pay1 a (spResp L H (fun _ => 0) a) true = H → a = (0, H)) := by
    intro a
    rw [spResp_zero (η := fun _ => (0 : ℝ)) rfl]
    have hx := div_nonneg a.1.coe_nonneg hH.le
    by_cases hw : a.2 ≤ H
    · simp only [hw, decide_true, spence_pay1_true, spTy, ite_true]
      refine ⟨by linarith, fun heq => ?_⟩
      have h2 : a.2 = H := by linarith
      have h1 : (a.1 : ℝ) / H = 0 := by linarith
      rw [div_eq_zero_iff] at h1
      exact Prod.ext (NNReal.coe_eq_zero.1 (h1.resolve_right hH.ne')) h2
    · simp only [hw, decide_false, spence_pay1_false, spTy, ite_true]
      exact ⟨by linarith, fun heq => by linarith⟩
  refine ⟨spence_isSigPBE_of (fun _ => ⟨le_rfl, zero_le_one⟩) (fun t a => ?_)
    (spence_bayes_pool rfl), hbest, hs0, fun α hα0 hα1 aS sS μ h hIC => ?_⟩
  · have hon : (spence L H).pay1 (spPool 0 H t) (spResp L H (fun _ => 0) (spPool 0 H t)) t =
        H := by simp [spPool, spResp, spence]
    rw [hon]
    rw [spResp_zero (η := fun _ => (0 : ℝ)) rfl]
    have hx := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
    by_cases hw : a.2 ≤ H
    · simp only [hw, decide_true, spence_pay1_true]
      linarith
    · simp only [hw, decide_false]
      linarith [spence_pay1_false_nonpos hL hLH a t]
  · rw [(claim_11_6_s (α := α) hL hLH).2 hα0 hα1 aS sS μ h hIC]
    simp [spSep, Real.coe_toNNReal _ hs0.le]

/-! ### Figure 11.13 -/

/-- **Claim** (Tirole, p. 449, Figure 11.13). Type `t₁`'s indifference curves in the `(e, w)`
plane are the lines `w = const + e/t₁`, of slope `1/t₁`: `L`'s are steeper than `H`'s. -/
theorem claim_11_6_j {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a a' : NNReal × ℝ) (t : Bool) :
    ((spence L H).pay1 a' true t = (spence L H).pay1 a true t ↔
      a'.2 - a.2 = ((a'.1 : ℝ) - a.1) * (1 / spTy L H t)) ∧ 1 / H < 1 / L := by
  refine ⟨?_, one_div_lt_one_div_of_lt hL hLH⟩
  rw [spence_pay1_true, spence_pay1_true, mul_one_div, sub_div]
  constructor <;> intro h <;> linarith

/-- **Figure 11.13** (Tirole, p. 449). From the pooling point `A = (e, w)`, a point
`B = (e + δe, w + δw)` with `δe > 0` and `δe/H < δw < δe/L` lies above `H`'s indifference curve
and below `L`'s: `H` strictly prefers `B`, `L` strictly prefers `A` (both accepted). -/
theorem figure_11_13 {L H : ℝ} (e : NNReal) (w δe δw : ℝ)
    (hδe : 0 < δe) (h1 : δe / H < δw) (h2 : δw < δe / L) :
    (spence L H).pay1 (Real.toNNReal ((e : ℝ) + δe), w + δw) true false <
        (spence L H).pay1 (e, w) true false ∧
      (spence L H).pay1 (e, w) true true <
        (spence L H).pay1 (Real.toNNReal ((e : ℝ) + δe), w + δw) true true := by
  have h0 : 0 ≤ (e : ℝ) + δe := by have := e.coe_nonneg; linarith
  rw [spence_pay1_mk h0, spence_pay1_mk h0, spence_pay1_true, spence_pay1_true]
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true, add_div]
  constructor <;> linarith

/-! ### Bridge to MWG's education signalling model (Section 13.C) -/

/-- Example 1 in MWG's parameterisation: `θ_L = L`, `θ_H = H`, `λ = p₁(H) = 1 − α`, no home
production (`r = 0`) and cost `c(e, θ) = e/θ`. (MWG's firms bid wages; Tirole's worker demands
a wage from a passive firm: the reduced-form outcomes coincide.) -/
noncomputable def spenceMWG (L H α : ℝ) : SigModel where
  θL := L
  θH := H
  lam := 1 - α
  r := 0
  c := fun e θ => e / θ

/-- `spenceMWG` satisfies MWG's assumptions (single crossing: `(e' − e)/H < (e' − e)/L`). -/
theorem spenceMWG_valid {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1) :
    (spenceMWG L H α).Valid := by
  have hH : 0 < H := hL.trans hLH
  have hθ : ∀ b, 0 < (spenceMWG L H α).θ b := fun b => by
    cases b <;> simp [SigModel.θ, spenceMWG, hL, hH]
  refine ⟨hL, hLH, by simp [spenceMWG]; linarith, by simp [spenceMWG]; linarith, le_rfl, hH,
    fun θ => by simp [spenceMWG], fun b x _ y _ hxy => ?_, fun b => ?_, fun e e' _ hee' => ?_⟩
  · exact div_lt_div_of_pos_right hxy (hθ b)
  · exact (continuous_id.div_const _).continuousOn
  · simp only [spenceMWG]
    rw [← sub_div, ← sub_div]
    exact div_lt_div_of_pos_left (by linarith) hL hLH

/-- **Bridge** (Tirole, p. 449; MWG Section 13.C, `separating_interval`): in MWG's model the
separating outcomes `(0, e)` are exactly `e ∈ [s, r]`. -/
theorem claim_11_6_m_mwg {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {e : ℝ} (he : 0 ≤ e) :
    (∃ μ, (spenceMWG L H α).IsPBERed (fun b => if b then e else 0) μ ∧
      SigModel.Separating fun b => if b then e else 0) ↔ spS L H ≤ e ∧ e ≤ spR L H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, hrH, hs0, hsr⟩ := spS_spR hL hLH
  refine SigModel.separating_interval (spenceMWG_valid hL hLH hα0 hα1) rfl hs0.le
    (hs0.trans hsr).le he ?_ ?_
  · simp only [spenceMWG]; linarith
  · simp only [spenceMWG]; linarith

/-- **Bridge** (Tirole, p. 450; MWG Section 13.C, `pooling_interval`): in MWG's model pooling at
`e` is an equilibrium outcome iff `e ≤ v`. -/
theorem claim_11_6_o_mwg {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {e : ℝ} (he : 0 ≤ e) :
    (∃ μ, (spenceMWG L H α).IsPBERed (fun _ => e) μ) ↔ e ≤ spV L H α := by
  obtain ⟨-, -, hv0, -⟩ := claim_11_6_o hL hLH hα0 hα1 0
  refine SigModel.pooling_interval (spenceMWG_valid hL hLH hα0 hα1) rfl hv0.le he ?_
  simp only [spenceMWG, spV, SigModel.Eθ, spMean]
  field_simp
  ring

/-- **Bridge** (Tirole, p. 450; MWG Section 13.C, `refined_separating`): in MWG's model,
reasonable beliefs (`μ(e) = 1` above `s`) leave only the separating outcome `e(H) = s`. -/
theorem claim_11_6_n_mwg {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {eS : Bool → ℝ} {μ : ℝ → ℝ} (h : (spenceMWG L H α).IsPBERed eS μ)
    (hsep : SigModel.Separating eS) (hμ : ∀ x, spS L H < x → μ x = 1) : eS true = spS L H := by
  obtain ⟨hsL, -, hs0, -⟩ := spS_spR hL hLH
  refine SigModel.refined_separating (spenceMWG_valid hL hLH hα0 hα1) hs0.le ?_ h hsep hμ
  simp only [spenceMWG, max_eq_left hL.le]
  linarith

end TIO.GameTheoryManual
