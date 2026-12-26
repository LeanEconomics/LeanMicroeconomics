/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeSecondBest

/-!
# The profit-maximising intermediary in bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.4.4 (pp. 71-72). The book
states Proposition 3.14 without a proof.

* The profit of the designer is the difference between the buyer's payment and the seller's receipt,
  `TradeMechanism.surplus`. `IsProfitMax`: the mechanism maximises expected profit among all
  incentive compatible and individually rational mechanisms.
* `profitTrade`: trade iff `ψ_B(θ_B) > ψ_S(θ_S)`; `equation_3_72`, `equation_3_73`.
* `proposition_3_14_if` (as printed), `proposition_3_14_exists`, `proposition_3_14` (all optimal
  mechanisms under Assumption 3.3: the rule is determined almost everywhere where
  `ψ_B(θ_B) ≠ ψ_S(θ_S)`), `proposition_3_14_strict` (if one of the two functions is strictly
  increasing, the rule is determined almost everywhere).
* `proposition_3_14_printed_false`: "necessary", with the rule for all `θ`, is false for all regular
  distributions. The module `TradeTies` has an example in which two optimal rules differ with
  positive probability.
* `claim_3_4_less_trade_than_second_best`: the last remark of the section.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {D : Fin 2 → TypeDensity}

/-- The rule (i) of Proposition 3.14 (Börgers, p. 72): trade iff
`θ_B - (1 - F_B(θ_B)) / f_B(θ_B) > θ_S + F_S(θ_S) / f_S(θ_S)`. -/
noncomputable def profitTrade (D : Fin 2 → TypeDensity) : (Fin 2 → ℝ) → ℝ :=
  {θ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)}.indicator 1

theorem profitTrade_measurableSet (D : Fin 2 → TypeDensity) :
    MeasurableSet {θ : Fin 2 → ℝ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)} :=
  measurableSet_lt
    ((MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).comp (measurable_pi_apply 0))
    ((MWG.MechanismDesign.mss_measurable_virtualValue (D 1)).comp (measurable_pi_apply 1))

theorem profitTrade_isTradeRule (D : Fin 2 → TypeDensity) :
    IsTradeRule D (profitTrade D) ∧ IsYesNo D (profitTrade D) :=
  isTradeRule_indicator (profitTrade_measurableSet D)

theorem profitTrade_of_pos {θ : Fin 2 → ℝ} (h : 0 < virtualGain D θ) : profitTrade D θ = 1 :=
  Set.indicator_of_mem
    (s := {θ : Fin 2 → ℝ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)}) (sub_pos.1 h) 1

theorem profitTrade_of_nonpos {θ : Fin 2 → ℝ} (h : virtualGain D θ ≤ 0) : profitTrade D θ = 0 :=
  Set.indicator_of_notMem
    (s := {θ : Fin 2 → ℝ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)})
    (not_lt.2 (sub_nonpos.1 h)) 1

theorem Assumption33.profitTrade_monotone (h : Assumption33 D) :
    AntitoneOn (interimMean D 0 (profitTrade D)) (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (interimMean D 1 (profitTrade D)) (Set.Icc (D 1).lo (D 1).hi) :=
  monotone_trade_set (profitTrade_measurableSet D) fun _ hs _ hs' _ hb _ hb' h1 h2 h3 =>
    ((h.seller hs' hs h1).trans_lt (show _ < _ from h3)).trans_le (h.buyer hb hb' h2)

/-- `profitTrade` maximises `E[q (ψ_B(θ_B) - ψ_S(θ_S))]` among all rules, and the maximisers are the
rules that agree with it almost everywhere where `ψ_B(θ_B) ≠ ψ_S(θ_S)`. -/
theorem profitTrade_max {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    ∫ θ, g θ * virtualGain D θ ∂prior D ≤ ∫ θ, profitTrade D θ * virtualGain D θ ∂prior D ∧
      (∫ θ, g θ * virtualGain D θ ∂prior D = ∫ θ, profitTrade D θ * virtualGain D θ ∂prior D ↔
        ∀ᵐ θ ∂prior D, virtualGain D θ ≠ 0 → g θ = profitTrade D θ) := by
  have i1 := hg.integrable_mul (integrable_virtualGain D)
  have i2 := (profitTrade_isTradeRule D).1.integrable_mul (integrable_virtualGain D)
  have h3 : ∀ᵐ θ ∂prior D, g θ * virtualGain D θ ≤ profitTrade D θ * virtualGain D θ := by
    filter_upwards [ae_isProfile D] with θ hθ
    have hx := hg.mem_Icc θ hθ
    rcases lt_or_ge 0 (virtualGain D θ) with h | h
    · rw [profitTrade_of_pos h]
      exact mul_le_mul_of_nonneg_right hx.2 h.le
    · rw [profitTrade_of_nonpos h]
      exact mul_le_mul_of_nonpos_right hx.1 h
  refine ⟨integral_mono_ae i1 i2 h3, ?_⟩
  rw [integral_eq_iff_of_ae_le i1 i2 h3]
  constructor <;> intro h
  · filter_upwards [h] with θ h4 h5 using mul_right_cancel₀ h5 h4
  · filter_upwards [h] with θ h4
    by_cases h5 : virtualGain D θ = 0
    · simp only [h5, mul_zero]
    · simp only [h4 h5]

namespace TradeMechanism

variable {M M' : TradeMechanism}

/-- The mechanism maximises expected profit among all incentive compatible and individually rational
mechanisms (Börgers, p. 72). -/
def IsProfitMax (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  (M.IsAdmissible D ∧ M.IsIC D ∧ M.IsIR D) ∧ ∀ M' : TradeMechanism,
    M'.IsAdmissible D → M'.IsIC D → M'.IsIR D → M'.surplus D ≤ M.surplus D

/-- **(3.72)** (Börgers, p. 72): expected profit when the constraints of the highest type of the
seller and the lowest type of the buyer bind. -/
theorem equation_3_72 (hM : M.IsAdmissible D) (hIC : M.IsIC D) (hT : M.HasTightPayments D) :
    M.surplus D = ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D -
      ((D 0).hi - ∫ θ, (1 - M.q θ) * (D 0).virtualCost (θ 0) ∂prior D) := by
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
  rw [surplus_eq_sub hM, (equation_3_58 hM hIC).1, equation_3_59 hM hIC, h1, h2]
  ring

/-- **(3.73)** (Börgers, p. 72): the constants in (3.72) add up to zero, so that expected profit is
`E[q (ψ_B(θ_B) - ψ_S(θ_S))]`. -/
theorem equation_3_73 (hM : M.IsAdmissible D) (hIC : M.IsIC D) (hT : M.HasTightPayments D) :
    M.surplus D = ∫ θ, M.q θ * virtualGain D θ ∂prior D := by
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
  rw [surplus_eq hM hIC, h1, h2]
  ring

/-- Börgers, p. 72: a mechanism that maximises expected profit makes the individual rationality
constraints of the highest type of the seller and the lowest type of the buyer bind. -/
theorem claim_3_4_profit_binds (h : M.IsProfitMax D) :
    M.US D (D 0).hi = (D 0).hi ∧ M.UB D (D 1).lo = 0 := by
  obtain ⟨⟨hM, hIC, hIR⟩, hmax⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec hM.rule (claim_3_4_seller_isIC.1 hIC.1).1
    (claim_3_4_buyer_isIC.1 hIC.2).1
  obtain ⟨h1, h2⟩ := surplus_le hM hIC hIR
  have h3 := hmax _ a1 a2 a3
  rw [(surplus_le a1 a2 a3).2.2 ⟨a4, a5⟩] at h3
  exact h2.1 (le_antisymm h1 h3)

/-- **Proposition 3.14, sufficiency** as printed (Börgers, p. 72). Let the distributions be regular.
A mechanism with the rule (i) at every type vector and the payments (ii) is incentive compatible and
individually rational, and it maximises expected profit among all such mechanisms. -/
theorem proposition_3_14_if (hD : Assumption33 D) (hM : M.IsAdmissible D)
    (hq : ∀ θ, IsProfile D θ → M.q θ = profitTrade D θ) (hT : M.HasTightPayments D) :
    M.IsProfitMax D := by
  obtain ⟨m1, m2⟩ := hD.profitTrade_monotone
  have hIC : M.IsIC D := by
    refine hT.isIC (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · rw [QS, interimMean_congr hq 0 hx, interimMean_congr hq 0 hy]
      exact m1 hx hy hxy
    · rw [QB, interimMean_congr hq 1 hx, interimMean_congr hq 1 hy]
      exact m2 hx hy hxy
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
  refine ⟨⟨hM, hIC, (claim_3_4_isIR hM.rule hIC).2 ⟨h1.ge, h2.ge⟩⟩, fun M' a1 a2 a3 => ?_⟩
  rw [equation_3_73 hM hIC hT]
  refine (surplus_le a1 a2 a3).1.trans ((profitTrade_max a1.rule).1.trans (le_of_eq ?_))
  exact integral_congr_ae ((ae_isProfile D).mono fun θ hθ => by simp only [hq θ hθ])

/-- **Proposition 3.14, existence**: with regular distributions a mechanism with the rule
`profitTrade` at every type vector maximises expected profit. -/
theorem proposition_3_14_exists (hD : Assumption33 D) : ∃ M : TradeMechanism, M.IsProfitMax D ∧
    M.q = profitTrade D ∧ M.HasTightPayments D := by
  obtain ⟨m1, m2⟩ := hD.profitTrade_monotone
  obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec (profitTrade_isTradeRule D).1 m1 m2
  have hT := (hasTightPayments_iff a2).2 ⟨a4, a5⟩
  exact ⟨_, proposition_3_14_if hD a1 (fun _ _ => rfl) hT, rfl, hT⟩

/-- **Proposition 3.14** (Börgers, p. 72), in exact form. Let the distributions be regular, in the
weak sense. An incentive compatible mechanism is individually rational and maximises expected profit
among all incentive compatible and individually rational mechanisms iff (i) its rule agrees with
`profitTrade` almost everywhere where `ψ_B(θ_B) ≠ ψ_S(θ_S)`, and (ii) the payment formulas hold. -/
theorem proposition_3_14 (hD : Assumption33 D) (hM : M.IsAdmissible D) (hIC : M.IsIC D) :
    M.IsProfitMax D ↔ (∀ᵐ θ ∂prior D,
      (D 1).virtualValue (θ 1) ≠ (D 0).virtualCost (θ 0) → M.q θ = profitTrade D θ) ∧
      M.HasTightPayments D := by
  have hne : ∀ θ, (D 1).virtualValue (θ 1) ≠ (D 0).virtualCost (θ 0) ↔ virtualGain D θ ≠ 0 :=
    fun θ => sub_ne_zero.symm
  simp only [hne]
  constructor
  · intro h
    have hT := (hasTightPayments_iff hIC).2 (claim_3_4_profit_binds h)
    refine ⟨?_, hT⟩
    obtain ⟨M₀, ⟨⟨b1, b2, b3⟩, -⟩, hq₀, hT₀⟩ := proposition_3_14_exists hD
    have h1 := h.2 M₀ b1 b2 b3
    rw [equation_3_73 b1 b2 hT₀, equation_3_73 hM hIC hT, hq₀] at h1
    obtain ⟨h2, h3⟩ := profitTrade_max hM.rule
    exact h3.1 (le_antisymm h2 h1)
  · rintro ⟨hq, hT⟩
    obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
    refine ⟨⟨hM, hIC, (claim_3_4_isIR hM.rule hIC).2 ⟨h1.ge, h2.ge⟩⟩, fun M' a1 a2 a3 => ?_⟩
    rw [equation_3_73 hM hIC hT, (profitTrade_max hM.rule).2.2 hq]
    exact (surplus_le a1 a2 a3).1.trans (profitTrade_max a1.rule).1

end TradeMechanism

/-- If `f` is strictly increasing in the seller's type, `f(θ_S)` almost surely differs from every
function of the buyer's type. -/
theorem ae_ne_of_strictMonoOn_seller {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hs : StrictMonoOn f (Set.Icc (D 0).lo (D 0).hi)) : ∀ᵐ θ ∂prior D, f (θ 0) ≠ g (θ 1) := by
  refine ae_notMem_of_sections D 0 (S := {θ | f (θ 0) = g (θ 1)})
    (measurableSet_eq_fun (hf.comp (measurable_pi_apply 0)) (hg.comp (measurable_pi_apply 1)))
    (Eventually.of_forall fun y => ?_)
  have h1 : {z | Function.update y 0 z ∈ {θ : Fin 2 → ℝ | f (θ 0) = g (θ 1)}} ⊆
      (Set.Icc (D 0).lo (D 0).hi)ᶜ ∪ {z ∈ Set.Icc (D 0).lo (D 0).hi | f z = g (y 1)} := by
    intro z hz
    by_cases h : z ∈ Set.Icc (D 0).lo (D 0).hi
    · exact Or.inr ⟨h, by simpa [update_zero] using hz⟩
    · exact Or.inl h
  refine measure_mono_null h1 (measure_union_null (D 0).measure_compl_Icc ?_)
  have h2 : {z ∈ Set.Icc (D 0).lo (D 0).hi | f z = g (y 1)}.Subsingleton :=
    fun a ha b hb => hs.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  rcases h2.eq_empty_or_singleton with h3 | ⟨a, h3⟩
  · rw [h3, measure_empty]
  · rw [h3, (D 0).measure_singleton]

/-- If one of the functions `ψ_S`, `ψ_B` is strictly increasing, ties have probability zero. -/
theorem ae_virtualGain_ne (h : StrictMonoOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi) ∨
    StrictMonoOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi)) :
    ∀ᵐ θ ∂prior D, (D 1).virtualValue (θ 1) ≠ (D 0).virtualCost (θ 0) := by
  have m0 := MWG.MechanismDesign.mss_measurable_virtualCost (D 0)
  have m1 := MWG.MechanismDesign.mss_measurable_virtualValue (D 1)
  rcases h with h | h
  · exact (ae_ne_of_strictMonoOn_seller m0 m1 h).mono fun θ hθ => hθ.symm
  · exact ae_ne_of_strictMonoOn m1 m0 h

namespace TradeMechanism

variable {M : TradeMechanism}

/-- **Proposition 3.14 with a determinate rule.** If in addition one of the functions `ψ_S`, `ψ_B`
is strictly increasing, an incentive compatible mechanism maximises expected profit iff its rule
agrees with (i) outside a set of probability zero and the payment formulas (ii) hold. -/
theorem proposition_3_14_strict (hD : Assumption33 D)
    (hs : StrictMonoOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi) ∨
      StrictMonoOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi))
    (hM : M.IsAdmissible D) (hIC : M.IsIC D) :
    M.IsProfitMax D ↔ M.q =ᵐ[prior D] profitTrade D ∧ M.HasTightPayments D := by
  rw [proposition_3_14 hD hM hIC]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => h.mono fun θ hθ _ => hθ⟩
  filter_upwards [h, ae_virtualGain_ne hs] with θ h1 h2 using h1 h2

/-- **Proposition 3.14, "necessary" with condition (i) for all `θ`, is false** as printed (Börgers,
p. 72), for all regular distributions: at any single type vector `c` the decision of an optimal
mechanism can be reversed, and the mechanism is still optimal. -/
theorem proposition_3_14_printed_false (hD : Assumption33 D) {c : Fin 2 → ℝ}
    (hc : IsProfile D c) : ∃ M : TradeMechanism, M.IsProfitMax D ∧ IsYesNo D M.q ∧
      ¬∀ θ, IsProfile D θ → M.q θ = profitTrade D θ := by
  obtain ⟨M, ⟨⟨hM, hIC, hIR⟩, hmax⟩, hq, -⟩ := proposition_3_14_exists hD
  have h01 := (profitTrade_isTradeRule D).2 c hc
  have hx : 1 - profitTrade D c = 0 ∨ 1 - profitTrade D c = 1 := by
    rcases h01 with h | h <;> simp [h]
  obtain ⟨a1, a2, a3, a4⟩ := toggle_spec hM c hx
  refine ⟨⟨Function.update M.q c (1 - profitTrade D c), M.tS, M.tB⟩,
    ⟨⟨a1, a2.2 hIC, a3.2 hIR⟩, hmax⟩, fun θ hθ => ?_, fun h => ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    · exact hx
    · rw [hq]; exact (profitTrade_isTradeRule D).2 θ hθ
  · have h1 := h c hc
    simp only [Function.update_self] at h1
    rcases h01 with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

end TradeMechanism

/-- **"The profit-maximising mechanism designer facilitates less trade than the welfare-maximising
mechanism designer"** (Börgers, p. 72). Whenever the rule of Proposition 3.14 prescribes trade, the
rule (3.70) does, for every `l > 0`; and if `lo_S < hi_B` and the budget constraint binds at the
second-best rule, the probability of trade is strictly smaller. -/
theorem claim_3_4_less_trade_than_second_best {l : ℝ} (hl : 0 < l) :
    (∀ θ, IsProfile D θ → profitTrade D θ ≤ discountedTrade D l θ) ∧
      ((D 0).lo < (D 1).hi → ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D = 0 →
        ∫ θ, profitTrade D θ ∂prior D < ∫ θ, discountedTrade D l θ ∂prior D) := by
  have h0 : ∀ θ, IsProfile D θ → profitTrade D θ ≤ discountedTrade D l θ := fun θ hθ => by
    rcases lt_or_ge 0 (virtualGain D θ) with h | h
    · have h1 := h.trans_le (virtualGain_le hθ)
      rw [discountedTrade_of_nonneg hl (by positivity)]
      exact ((profitTrade_isTradeRule D).1.mem_Icc θ hθ).2
    · rw [profitTrade_of_nonpos h]
      exact ((discountedTrade_isTradeRule D l).1.mem_Icc θ hθ).1
  refine ⟨h0, fun h2 hb => ?_⟩
  have i1 := (profitTrade_isTradeRule D).1.integrable
  have i2 := (discountedTrade_isTradeRule D l).1.integrable
  have h3 := (ae_isProfile D).mono h0
  refine lt_of_le_of_ne (integral_mono_ae i1 i2 h3) fun h4 => ?_
  have h5 := (integral_eq_iff_of_ae_le i1 i2 h3).1 h4
  obtain ⟨M, hA, hIC, hIR, hs⟩ := exists_strict_surplus h2
  have h6 := hs.trans_le ((TradeMechanism.surplus_le hA hIC hIR).1.trans
    (profitTrade_max hA.rule).1)
  have h7 : ∫ θ, profitTrade D θ * virtualGain D θ ∂prior D =
      ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (h5.mono fun θ hθ => by simp only [hθ])
  linarith

end Borgers.BayesianExamples
