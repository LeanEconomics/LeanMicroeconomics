/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeMechanism

/-!
# The Myerson-Satterthwaite theorem

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.4.3 (pp. 65-68), and the
trade part of Problem (b) of Section 3.6 (p. 75).

* `efficientTrade` (3.61) and `IsEfficientRule` (any decision in the case of equal values);
  `claim_3_4_first_best`: these rules are the first best.
* `tradePrices p r`: the seller is offered the price `p`, the buyer the price `r`, and they trade
  iff both accept. This is incentive compatible and individually rational. The posted price
  `tradePostedPrice p = tradePrices p p` is also balanced; it proves the "if" part of Proposition
  3.12.
* `tradePivot` (Definition 3.10), `lemma_3_9`, `lemma_3_10`, `lemma_3_11_cases`, `lemma_3_11`.
* `proposition_3_12`: the first-best rule belongs to an incentive compatible, individually rational
  and ex post budget balanced mechanism iff `hi_S ≤ lo_B` or `hi_B ≤ lo_S`; `proposition_3_12_ties`
  is the same for every other decision in the case of equal values. The project on MWG, Chapter 23,
  proves the "only if" part in another way (`proposition_23_E_1`).
* `problem_3_b_trade_ic_ir`, `problem_3_b_trade_ic_bb`, `problem_3_b_trade_ir_bb`: any two of the
  three properties are compatible with the first best.

Misprints of the text on pp. 67-68: the constraints that bind in the pivot mechanism are those of
the *highest* type of the seller and the *lowest* type of the buyer, and the region with a deficit
in the proof of Lemma 3.11 is `θ_S < θ_B`.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {D : Fin 2 → TypeDensity}

/-! ### Rectangles of types -/

/-- An event of probability one contains a point of every nondegenerate rectangle of types. -/
theorem exists_types_in_rect {a b c d : ℝ} (ha : (D 0).lo ≤ a) (hab : a < b) (hb : b ≤ (D 0).hi)
    (hc : (D 1).lo ≤ c) (hcd : c < d) (hd : d ≤ (D 1).hi) {p : (Fin 2 → ℝ) → Prop}
    (h : ∀ᵐ θ ∂prior D, p θ) : ∃ θ, θ 0 ∈ Set.Ioo a b ∧ θ 1 ∈ Set.Ioo c d ∧ p θ := by
  have := fun j => (D j).isProbabilityMeasure
  by_contra hne
  push Not at hne
  set S : Fin 2 → Set ℝ := ![Set.Ioo a b, Set.Ioo c d] with hS
  have h1 : prior D (Set.univ.pi S) = 0 := by
    refine measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h)
    exact hne θ (hθ 0 (Set.mem_univ _)) (hθ 1 (Set.mem_univ _))
  rw [prior, Measure.pi_pi, Fin.prod_univ_two] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((D 0).measure_Ioo_pos ha hab hb).ne' h2
  · exact ((D 1).measure_Ioo_pos hc hcd hd).ne' h2

/-- The two values are almost surely different. -/
theorem ae_values_ne (D : Fin 2 → TypeDensity) : ∀ᵐ θ ∂prior D, θ 1 ≠ θ 0 :=
  ae_type_ne D 1 (g := fun θ => θ 0) (measurable_pi_apply 0) fun θ z => by simp

/-! ### The first best -/

/-- **(3.61)** (Börgers, p. 65): trade iff `θ_B ≥ θ_S`. -/
noncomputable def efficientTrade : (Fin 2 → ℝ) → ℝ := {θ | θ 0 ≤ θ 1}.indicator 1

theorem efficientTrade_of_le {θ : Fin 2 → ℝ} (h : θ 0 ≤ θ 1) : efficientTrade θ = 1 :=
  Set.indicator_of_mem (s := {θ : Fin 2 → ℝ | θ 0 ≤ θ 1}) h 1

theorem efficientTrade_of_lt {θ : Fin 2 → ℝ} (h : θ 1 < θ 0) : efficientTrade θ = 0 :=
  Set.indicator_of_notMem (s := {θ : Fin 2 → ℝ | θ 0 ≤ θ 1}) (not_le.2 h) 1

/-- A first-best rule with an arbitrary decision in the case of equal values (Börgers, p. 66). -/
def IsEfficientRule (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → (θ 0 < θ 1 → g θ = 1) ∧ (θ 1 < θ 0 → g θ = 0)

theorem efficientTrade_isEfficientRule (D : Fin 2 → TypeDensity) :
    IsEfficientRule D efficientTrade :=
  fun _ _ => ⟨fun h => efficientTrade_of_le h.le, efficientTrade_of_lt⟩

theorem efficientTrade_isTradeRule (D : Fin 2 → TypeDensity) :
    IsTradeRule D efficientTrade ∧ IsYesNo D efficientTrade :=
  isTradeRule_indicator (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1))

theorem IsEfficientRule.ae_eq {g : (Fin 2 → ℝ) → ℝ} (h : IsEfficientRule D g) :
    g =ᵐ[prior D] efficientTrade := by
  filter_upwards [ae_isProfile D, ae_values_ne D] with θ h1 h2
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · rw [(h θ h1).2 h3, efficientTrade_of_lt h3]
  · rw [(h θ h1).1 h3, efficientTrade_of_le h3.le]

/-- Börgers, pp. 65-66: a first-best rule maximises the gains from trade at every type vector among
all probabilities of trade, and the maximisers are exactly the first-best rules. -/
theorem claim_3_4_first_best_pointwise {g : (Fin 2 → ℝ) → ℝ} (h : IsEfficientRule D g)
    {θ : Fin 2 → ℝ} (hθ : IsProfile D θ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * tradeGain θ ≤ g θ * tradeGain θ ∧
      (x * tradeGain θ = g θ * tradeGain θ ↔ (θ 0 ≠ θ 1 → x = g θ)) := by
  rcases lt_trichotomy (θ 0) (θ 1) with h1 | h1 | h1
  · have h2 : 0 < tradeGain θ := sub_pos.2 h1
    rw [(h θ hθ).1 h1]
    refine ⟨mul_le_mul_of_nonneg_right hx.2 h2.le, fun h3 _ => mul_right_cancel₀ h2.ne' h3,
      fun h3 => by rw [h3 h1.ne]⟩
  · have h2 : tradeGain θ = 0 := sub_eq_zero.2 h1.symm
    rw [h2]
    simp [h1]
  · have h2 : tradeGain θ < 0 := sub_neg.2 h1
    rw [(h θ hθ).2 h1]
    refine ⟨mul_le_mul_of_nonpos_right hx.1 h2.le, fun h3 _ => mul_right_cancel₀ h2.ne h3,
      fun h3 => by rw [h3 h1.ne']⟩

/-- The gains from trade are maximal under `efficientTrade`, and only under rules that agree with it
almost surely. -/
theorem efficientTrade_max {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    ∫ θ, g θ * tradeGain θ ∂prior D ≤ ∫ θ, efficientTrade θ * tradeGain θ ∂prior D ∧
      (∫ θ, g θ * tradeGain θ ∂prior D = ∫ θ, efficientTrade θ * tradeGain θ ∂prior D ↔
        g =ᵐ[prior D] efficientTrade) := by
  have h1 := hg.integrable_mul (integrable_tradeGain D)
  have h2 := (efficientTrade_isTradeRule D).1.integrable_mul (integrable_tradeGain D)
  have h3 : ∀ᵐ θ ∂prior D, g θ * tradeGain θ ≤ efficientTrade θ * tradeGain θ := by
    filter_upwards [ae_isProfile D] with θ hθ
    exact (claim_3_4_first_best_pointwise (efficientTrade_isEfficientRule D) hθ
      (hg.mem_Icc θ hθ)).1
  refine ⟨integral_mono_ae h1 h2 h3, fun h => ?_, fun h => ?_⟩
  · filter_upwards [(integral_eq_iff_of_ae_le h1 h2 h3).1 h, ae_isProfile D, ae_values_ne D]
      with θ h4 h5 h6
    exact (claim_3_4_first_best_pointwise (efficientTrade_isEfficientRule D) h5
      (hg.mem_Icc θ h5)).2.1 h4 h6.symm
  · exact integral_congr_ae (h.mono fun θ hθ => by simp only [hθ])

namespace TradeMechanism

variable {M M' : TradeMechanism}

/-- **The first best** (Börgers, pp. 65-66). If only ex post budget balance has to be respected, a
mechanism with a first-best rule and any balanced transfers yields at every type vector at least the
welfare of every other mechanism. In expectation the maximisers are the mechanisms whose rule agrees
with (3.61) almost surely. -/
theorem claim_3_4_first_best (hM : M.IsAdmissible D) (hM' : M'.IsAdmissible D)
    (hbal : M.IsBalanced D) (hbal' : M'.IsBalanced D) (h : IsEfficientRule D M'.q) :
    (∀ θ, IsProfile D θ → M.welfareAt θ ≤ M'.welfareAt θ) ∧ M.welfare D ≤ M'.welfare D ∧
      (M.welfare D = M'.welfare D ↔ M.q =ᵐ[prior D] efficientTrade) := by
  have e1 := (isExAnteBalanced_iff hM).1 hbal.exAnte
  have e2 := (isExAnteBalanced_iff hM').1 hbal'.exAnte
  have e3 : ∫ θ, M'.q θ * tradeGain θ ∂prior D = ∫ θ, efficientTrade θ * tradeGain θ ∂prior D :=
    (efficientTrade_max hM'.rule).2.2 h.ae_eq
  obtain ⟨h1, h2⟩ := efficientTrade_max hM.rule
  refine ⟨fun θ hθ => ?_, ?_, ?_⟩
  · have := (claim_3_4_first_best_pointwise h hθ (hM.rule.mem_Icc θ hθ)).1
    rw [equation_3_60, equation_3_60, hbal θ hθ, hbal' θ hθ]
    simp only [tradeGain] at this
    linarith
  · rw [welfare_eq hM, welfare_eq hM', e1, e2, e3]
    linarith
  · rw [welfare_eq hM, welfare_eq hM', e1, e2, e3, ← h2]
    constructor <;> intro h <;> linarith

/-! ### Dominant strategies -/

/-- Truth telling is optimal for each trader whatever the type of the other trader. -/
def IsDominant (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  (∀ b ∈ Set.Icc (D 1).lo (D 1).hi, ∀ x ∈ Set.Icc (D 0).lo (D 0).hi,
      ∀ z ∈ Set.Icc (D 0).lo (D 0).hi, x * (1 - M.q ![z, b]) + M.tS ![z, b] ≤
        x * (1 - M.q ![x, b]) + M.tS ![x, b]) ∧
    ∀ s ∈ Set.Icc (D 0).lo (D 0).hi, ∀ x ∈ Set.Icc (D 1).lo (D 1).hi,
      ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, x * M.q ![s, z] - M.tB ![s, z] ≤
        x * M.q ![s, x] - M.tB ![s, x]

/-- Both traders gain from participation at every type vector. -/
def IsExPostIR (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  ∀ θ, IsProfile D θ → θ 0 ≤ θ 0 * (1 - M.q θ) + M.tS θ ∧ 0 ≤ θ 1 * M.q θ - M.tB θ

theorem seller_utility (hM : M.IsAdmissible D) (x : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (D 0).lo (D 0).hi) :
    Integrable (fun y : Fin 2 → ℝ => x * (1 - M.q ![z, y 1]) + M.tS ![z, y 1]) (prior D) ∧
      ∫ y, (x * (1 - M.q ![z, y 1]) + M.tS ![z, y 1]) ∂prior D =
        x * (1 - M.QS D z) + M.TS D z := by
  have := isProbabilityMeasure_prior D
  have h1 := (hM.rule.isAdmissibleRule.integrable_interim hz).neg
  have h2 := hM.interim_tS hz
  simp only [update_zero, tradeAlloc, Matrix.cons_val_zero, Pi.neg_def, neg_neg] at h1 h2
  have h3 : Integrable (fun y : Fin 2 → ℝ => x * (1 - M.q ![z, y 1])) (prior D) :=
    ((integrable_const 1).sub h1).const_mul x
  refine ⟨h3.add h2, ?_⟩
  rw [integral_add h3 h2, integral_const_mul, integral_sub (integrable_const 1) h1]
  simp [QS, TS, interimMean, update_zero]

theorem buyer_utility (hM : M.IsAdmissible D) (x : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (D 1).lo (D 1).hi) :
    Integrable (fun y : Fin 2 → ℝ => x * M.q ![y 0, z] - M.tB ![y 0, z]) (prior D) ∧
      ∫ y, (x * M.q ![y 0, z] - M.tB ![y 0, z]) ∂prior D = x * M.QB D z - M.TB D z := by
  have h1 := hM.rule.isAdmissibleRule.integrable_interim hz
  have h2 := hM.interim_tB hz
  simp only [update_one, tradeAlloc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  refine ⟨(h1.const_mul x).sub h2, ?_⟩
  rw [integral_sub (h1.const_mul x) h2, integral_const_mul]
  simp only [QB, TB, interimMean, update_one]

theorem IsDominant.isIC (hM : M.IsAdmissible D) (h : M.IsDominant D) : M.IsIC D := by
  refine ⟨fun x hx z hz => ?_, fun x hx z hz => ?_⟩
  · obtain ⟨a1, a2⟩ := seller_utility hM x hz
    obtain ⟨b1, b2⟩ := seller_utility hM x hx
    rw [US, ← a2, mul_comm, add_comm (M.TS D x), mul_comm, mul_comm (1 - M.QS D x), ← b2]
    exact integral_mono_ae a1 b1 ((ae_isProfile D).mono fun y hy => h.1 _ (hy 1) x hx z hz)
  · obtain ⟨a1, a2⟩ := buyer_utility hM x hz
    obtain ⟨b1, b2⟩ := buyer_utility hM x hx
    rw [UB, ← a2, mul_comm, ← b2]
    exact integral_mono_ae a1 b1 ((ae_isProfile D).mono fun y hy => h.2 _ (hy 0) x hx z hz)

theorem IsExPostIR.isIR (hM : M.IsAdmissible D) (h : M.IsExPostIR D) : M.IsIR D := by
  have := isProbabilityMeasure_prior D
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨b1, b2⟩ := seller_utility hM x hx
    rw [US, add_comm, mul_comm, ← b2]
    have h1 := integral_mono_ae (integrable_const x) b1 ((ae_isProfile D).mono fun y hy => by
      simpa using (h ![x, y 1] (isProfile_two.2 ⟨by simpa using hx, by simpa using hy 1⟩)).1)
    simpa using h1
  · obtain ⟨b1, b2⟩ := buyer_utility hM x hx
    rw [UB, mul_comm, ← b2]
    refine integral_nonneg_of_ae ((ae_isProfile D).mono fun y hy => ?_)
    simpa using (h ![y 0, x] (isProfile_two.2 ⟨by simpa using hy 0, by simpa using hx⟩)).2

end TradeMechanism

/-! ### Posted prices -/

/-- The designer offers the seller the price `p` and the buyer the price `r`; the good is traded iff
both accept, `θ_S ≤ p` and `r ≤ θ_B`. -/
noncomputable def tradePrices (p r : ℝ) : TradeMechanism where
  q := {θ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1
  tS θ := p * {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1 θ
  tB θ := r * {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1 θ

theorem tradePrices_q (p r : ℝ) (θ : Fin 2 → ℝ) :
    (tradePrices p r).q θ = if θ 0 ≤ p ∧ r ≤ θ 1 then 1 else 0 := by
  simp [tradePrices, Set.indicator_apply]

theorem tradePrices_t (p r : ℝ) (θ : Fin 2 → ℝ) :
    (tradePrices p r).tS θ = (if θ 0 ≤ p ∧ r ≤ θ 1 then p else 0) ∧
      (tradePrices p r).tB θ = if θ 0 ≤ p ∧ r ≤ θ 1 then r else 0 := by
  simp [tradePrices, Set.indicator_apply]

/-- Trade at two posted prices is deterministic, incentive compatible (in dominant strategies) and
individually rational (at every type vector). -/
theorem tradePrices_spec (D : Fin 2 → TypeDensity) (p r : ℝ) :
    (tradePrices p r).IsAdmissible D ∧ IsYesNo D (tradePrices p r).q ∧
      (tradePrices p r).IsDominant D ∧ (tradePrices p r).IsExPostIR D ∧
      (tradePrices p r).IsIC D ∧ (tradePrices p r).IsIR D := by
  have hS : MeasurableSet {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply 1))
  have hm : ∀ c : ℝ, Measurable fun θ : Fin 2 → ℝ =>
      c * {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1 θ := fun c =>
    (measurable_one.indicator hS).const_mul c
  have hA : (tradePrices p r).IsAdmissible D := by
    refine TradeMechanism.isAdmissible_of_bdd (isTradeRule_indicator hS).1 (hm p) (hm r)
      (B := |p| + |r|) fun θ _ => ?_
    rw [(tradePrices_t p r θ).1, (tradePrices_t p r θ).2]
    have h1 := abs_nonneg p
    have h2 := abs_nonneg r
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · rw [abs_zero]; exact ⟨by linarith, by linarith⟩
  have hdom : (tradePrices p r).IsDominant D := by
    refine ⟨fun b _ x _ z _ => ?_, fun s _ x _ z _ => ?_⟩
    · simp only [tradePrices_q, (tradePrices_t p r _).1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs with h1 h2 h2
      · linarith
      · have : p < x := by by_contra h; exact h2 ⟨not_lt.1 h, h1.2⟩
        linarith
      · linarith [h2.1]
      · linarith
    · simp only [tradePrices_q, (tradePrices_t p r _).2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs with h1 h2 h2
      · linarith
      · have : x < r := by by_contra h; exact h2 ⟨h1.1, not_lt.1 h⟩
        linarith
      · linarith [h2.2]
      · linarith
  have hir : (tradePrices p r).IsExPostIR D := by
    intro θ _
    rw [tradePrices_q, (tradePrices_t p r θ).1, (tradePrices_t p r θ).2]
    split_ifs with h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp
  exact ⟨hA, (isTradeRule_indicator hS).2, hdom, hir, hdom.isIC hA, hir.isIR hA⟩

/-- The designer announces the price `p`; the good is traded at this price iff `θ_S ≤ p ≤ θ_B`. -/
noncomputable abbrev tradePostedPrice (p : ℝ) : TradeMechanism := tradePrices p p

/-- Trade at one posted price is also ex post budget balanced. -/
theorem tradePostedPrice_spec (D : Fin 2 → TypeDensity) (p : ℝ) :
    (tradePostedPrice p).IsAdmissible D ∧ IsYesNo D (tradePostedPrice p).q ∧
      (tradePostedPrice p).IsDominant D ∧ (tradePostedPrice p).IsExPostIR D ∧
      (tradePostedPrice p).IsIC D ∧ (tradePostedPrice p).IsIR D ∧
      (tradePostedPrice p).IsBalanced D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tradePrices_spec D p p
  exact ⟨h1, h2, h3, h4, h5, h6, fun _ _ => rfl⟩

/-! ### The pivot mechanism -/

/-- **Definition 3.10** (Börgers, p. 66): the pivot mechanism, with the first-best rule `q*` and
`t_S(θ) = q*(hi_S, θ_B) hi_S + (q*(θ) - q*(hi_S, θ_B)) θ_B`,
`t_B(θ) = q*(θ_S, lo_B) lo_B + (q*(θ) - q*(θ_S, lo_B)) θ_S`. -/
noncomputable def tradePivot (D : Fin 2 → TypeDensity) : TradeMechanism where
  q := efficientTrade
  tS θ := efficientTrade ![(D 0).hi, θ 1] * (D 0).hi +
    (efficientTrade θ - efficientTrade ![(D 0).hi, θ 1]) * θ 1
  tB θ := efficientTrade ![θ 0, (D 1).lo] * (D 1).lo +
    (efficientTrade θ - efficientTrade ![θ 0, (D 1).lo]) * θ 0

theorem efficientTrade_mem (θ : Fin 2 → ℝ) : efficientTrade θ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt (θ 0) (θ 1) with h | h
  · rw [efficientTrade_of_le h]; simp
  · rw [efficientTrade_of_lt h]; simp

theorem measurable_efficientTrade : Measurable efficientTrade :=
  measurable_one.indicator (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1))

theorem efficientTrade_mul_le (θ : Fin 2 → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * (θ 1 - θ 0) ≤ efficientTrade θ * (θ 1 - θ 0) := by
  rcases le_or_gt (θ 0) (θ 1) with h | h
  · rw [efficientTrade_of_le h]
    exact mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.2 h)
  · rw [efficientTrade_of_lt h]
    exact mul_le_mul_of_nonpos_right hx.1 (sub_neg.2 h).le

theorem tradePivot_isAdmissible (D : Fin 2 → TypeDensity) : (tradePivot D).IsAdmissible D := by
  have m0 : Measurable fun θ : Fin 2 → ℝ => efficientTrade ![(D 0).hi, θ 1] :=
    measurable_efficientTrade.comp ((measurable_pair_right _).comp (measurable_pi_apply 1))
  have m1 : Measurable fun θ : Fin 2 → ℝ => efficientTrade ![θ 0, (D 1).lo] :=
    measurable_efficientTrade.comp ((measurable_pair_left _).comp (measurable_pi_apply 0))
  have key : ∀ {a b x y C : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |x| ≤ C → |y| ≤ C →
      |a * x + (b - a) * y| ≤ C + C := by
    intro a b x y C ha hb hx hy
    have h1 : |a| ≤ 1 := abs_le.2 ⟨by linarith [ha.1], ha.2⟩
    have h2 : |b - a| ≤ 1 := abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_mul h1 hx (abs_nonneg _) zero_le_one).trans (one_mul C).le
    · exact (mul_le_mul h2 hy (abs_nonneg _) zero_le_one).trans (one_mul C).le
  set C := (|(D 0).lo| + |(D 0).hi|) + (|(D 1).lo| + |(D 1).hi|)
  have c0 : ∀ x ∈ Set.Icc (D 0).lo (D 0).hi, |x| ≤ C := fun x hx =>
    (MWG.MechanismDesign.re_abs_le_of_mem hx).trans (le_add_of_nonneg_right (by positivity))
  have c1 : ∀ x ∈ Set.Icc (D 1).lo (D 1).hi, |x| ≤ C := fun x hx =>
    (MWG.MechanismDesign.re_abs_le_of_mem hx).trans (le_add_of_nonneg_left (by positivity))
  refine TradeMechanism.isAdmissible_of_bdd (efficientTrade_isTradeRule D).1
    ((m0.mul_const _).add ((measurable_efficientTrade.sub m0).mul (measurable_pi_apply 1)))
    ((m1.mul_const _).add ((measurable_efficientTrade.sub m1).mul (measurable_pi_apply 0)))
    (B := C + C) fun θ hθ => ⟨?_, ?_⟩
  · exact key (efficientTrade_mem _) (efficientTrade_mem _) (c0 _ (hi_mem _)) (c1 _ (hθ 1))
  · exact key (efficientTrade_mem _) (efficientTrade_mem _) (c1 _ (lo_mem _)) (c0 _ (hθ 0))

/-- **(3.62)** (Börgers, pp. 67-68): in the pivot mechanism each trader's utility is the social
surplus at the reported types, evaluated with her own true type, plus a term that does not depend
on her report. -/
theorem equation_3_62 (D : Fin 2 → TypeDensity) (x z b : ℝ) :
    x * (1 - (tradePivot D).q ![z, b]) + (tradePivot D).tS ![z, b] =
        efficientTrade ![z, b] * (b - x) + (x + efficientTrade ![(D 0).hi, b] * ((D 0).hi - b)) ∧
      x * (tradePivot D).q ![b, z] - (tradePivot D).tB ![b, z] =
        efficientTrade ![b, z] * (x - b) - efficientTrade ![b, (D 1).lo] * ((D 1).lo - b) := by
  simp only [tradePivot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> ring

/-- **Lemma 3.9** (Börgers, p. 67). The pivot mechanism is incentive compatible and individually
rational. Truth telling is optimal whatever the type of the other trader; the highest type of the
seller gets `hi_S` and the lowest type of the buyer gets zero, again whatever the type of the other
trader (the book has the lowest type of the seller and the highest type of the buyer on p. 67, and
the correct types in the proof). -/
theorem lemma_3_9 (D : Fin 2 → TypeDensity) :
    (tradePivot D).IsIC D ∧ (tradePivot D).IsIR D ∧ (tradePivot D).IsDominant D ∧
      (tradePivot D).IsExPostIR D ∧
      (∀ b, (D 0).hi * (1 - (tradePivot D).q ![(D 0).hi, b]) + (tradePivot D).tS ![(D 0).hi, b] =
        (D 0).hi) ∧
      ∀ s, (D 1).lo * (tradePivot D).q ![s, (D 1).lo] - (tradePivot D).tB ![s, (D 1).lo] = 0 := by
  have hA := tradePivot_isAdmissible D
  have hdom : (tradePivot D).IsDominant D := by
    refine ⟨fun b _ x _ z _ => ?_, fun s _ x _ z _ => ?_⟩
    · rw [(equation_3_62 D x z b).1, (equation_3_62 D x x b).1]
      have := efficientTrade_mul_le ![x, b] (efficientTrade_mem ![z, b])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
    · rw [(equation_3_62 D x z s).2, (equation_3_62 D x x s).2]
      have := efficientTrade_mul_le ![s, x] (efficientTrade_mem ![s, z])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
  have hhi : ∀ b, (D 0).hi * (1 - (tradePivot D).q ![(D 0).hi, b]) +
      (tradePivot D).tS ![(D 0).hi, b] = (D 0).hi := fun b => by
    rw [(equation_3_62 D _ _ b).1]; ring
  have hlo : ∀ s, (D 1).lo * (tradePivot D).q ![s, (D 1).lo] -
      (tradePivot D).tB ![s, (D 1).lo] = 0 := fun s => by
    rw [(equation_3_62 D _ _ s).2]; ring
  have hir : (tradePivot D).IsExPostIR D := by
    intro θ hθ
    have e : θ = ![θ 0, θ 1] := by funext j; fin_cases j <;> rfl
    constructor
    · -- truth telling is at least as good as the report `hi_S`
      have h1 := hdom.1 _ (hθ 1) _ (hθ 0) _ (hi_mem _)
      have h2 := hhi (θ 1)
      have h3 := mul_nonneg (sub_nonneg.2 (hθ 0).2) (efficientTrade_mem ![(D 0).hi, θ 1]).1
      have h4 : (tradePivot D).q ![(D 0).hi, θ 1] = efficientTrade ![(D 0).hi, θ 1] := rfl
      rw [← e] at h1
      rw [h4] at h1 h2
      linarith
    · have h1 := hdom.2 _ (hθ 0) _ (hθ 1) _ (lo_mem _)
      have h2 := hlo (θ 0)
      have h3 := mul_nonneg (sub_nonneg.2 (hθ 1).1) (efficientTrade_mem ![θ 0, (D 1).lo]).1
      have h4 : (tradePivot D).q ![θ 0, (D 1).lo] = efficientTrade ![θ 0, (D 1).lo] := rfl
      rw [← e] at h1
      rw [h4] at h1 h2
      linarith
  exact ⟨hdom.isIC hA, hir.isIR hA, hdom, hir, hhi, hlo⟩

/-- In the pivot mechanism the individual rationality constraints of the highest type of the seller
and the lowest type of the buyer hold with equality (corrected from p. 67). -/
theorem tradePivot_binds (D : Fin 2 → TypeDensity) :
    (tradePivot D).US D (D 0).hi = (D 0).hi ∧ (tradePivot D).UB D (D 1).lo = 0 := by
  have := isProbabilityMeasure_prior D
  have hA := tradePivot_isAdmissible D
  obtain ⟨-, -, -, -, h1, h2⟩ := lemma_3_9 D
  constructor
  · rw [TradeMechanism.US, add_comm, mul_comm,
      ← (TradeMechanism.seller_utility hA _ (hi_mem _)).2]
    simp [h1]
  · rw [TradeMechanism.UB, mul_comm, ← (TradeMechanism.buyer_utility hA _ (lo_mem _)).2]
    simp [h2]

theorem tradePivot_surplus (D : Fin 2 → TypeDensity) :
    (tradePivot D).surplus D = ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D :=
  (TradeMechanism.surplus_le (tradePivot_isAdmissible D) (lemma_3_9 D).1 (lemma_3_9 D).2.1).2.2
    (tradePivot_binds D)

/-- **Lemma 3.10** (Börgers, pp. 67-68). Among the incentive compatible and individually rational
mechanisms with a first-best trading rule the pivot mechanism has the largest expected difference
between the buyer's payment and the seller's receipt. -/
theorem lemma_3_10 {M : TradeMechanism} (hM : M.IsAdmissible D) (hq : IsEfficientRule D M.q)
    (hIC : M.IsIC D) (hIR : M.IsIR D) : M.surplus D ≤ (tradePivot D).surplus D := by
  rw [tradePivot_surplus]
  refine (TradeMechanism.surplus_le hM hIC hIR).1.trans (le_of_eq ?_)
  exact integral_congr_ae (hq.ae_eq.mono fun θ hθ => by simp only [hθ])

/-- The four cases in the proof of **Lemma 3.11** (Börgers, p. 68), and the case without trade: the
surplus `t_B(θ) - t_S(θ)` of the pivot mechanism, which the book calls the deficit. -/
theorem lemma_3_11_cases (D : Fin 2 → TypeDensity) (θ : Fin 2 → ℝ) (hθ : IsProfile D θ) :
    (efficientTrade θ = 0 → (tradePivot D).tB θ = 0 ∧ (tradePivot D).tS θ = 0) ∧
      (efficientTrade θ = 1 →
        (efficientTrade ![(D 0).hi, θ 1] = 1 → efficientTrade ![θ 0, (D 1).lo] = 1 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = (D 1).lo - (D 0).hi) ∧
        (efficientTrade ![(D 0).hi, θ 1] = 1 → efficientTrade ![θ 0, (D 1).lo] = 0 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = θ 0 - (D 0).hi) ∧
        (efficientTrade ![(D 0).hi, θ 1] = 0 → efficientTrade ![θ 0, (D 1).lo] = 1 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = (D 1).lo - θ 1) ∧
        (efficientTrade ![(D 0).hi, θ 1] = 0 → efficientTrade ![θ 0, (D 1).lo] = 0 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = θ 0 - θ 1)) := by
  refine ⟨fun h => ?_, fun h => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩⟩
  · have h0 : θ 1 < θ 0 := by
      by_contra h'
      rw [efficientTrade_of_le (not_lt.1 h')] at h
      exact one_ne_zero h
    have h1 : efficientTrade ![(D 0).hi, θ 1] = 0 :=
      efficientTrade_of_lt (by simpa using h0.trans_le (hθ 0).2)
    have h2 : efficientTrade ![θ 0, (D 1).lo] = 0 :=
      efficientTrade_of_lt (by simpa using (hθ 1).1.trans_lt h0)
    simp [tradePivot, h, h1, h2]
  all_goals
    simp only [tradePivot, h, h1, h2]
    ring

theorem tradePivot_surplus_nonpos (h : (D 1).lo ≤ (D 0).hi) {θ : Fin 2 → ℝ} (hθ : IsProfile D θ) :
    (tradePivot D).tB θ - (tradePivot D).tS θ ≤ 0 := by
  have h01 : ∀ θ, efficientTrade θ = 0 ∨ efficientTrade θ = 1 := fun θ => by
    rcases le_or_gt (θ 0) (θ 1) with h | h
    · exact Or.inr (efficientTrade_of_le h)
    · exact Or.inl (efficientTrade_of_lt h)
  obtain ⟨c0, c1⟩ := lemma_3_11_cases D θ hθ
  rcases h01 θ with h1 | h1
  · rw [(c0 h1).1, (c0 h1).2, sub_zero]
  obtain ⟨d1, d2, d3, d4⟩ := c1 h1
  have h2 : θ 0 ≤ θ 1 := by
    by_contra h'
    rw [efficientTrade_of_lt (not_le.1 h')] at h1
    exact zero_ne_one h1
  rcases h01 ![(D 0).hi, θ 1] with h3 | h3 <;> rcases h01 ![θ 0, (D 1).lo] with h4 | h4
  · rw [d4 h3 h4]; linarith
  · rw [d3 h3 h4]; linarith [(hθ 1).1]
  · rw [d2 h3 h4]; linarith [(hθ 0).2]
  · rw [d1 h3 h4]; linarith

/-- **Lemma 3.11** (Börgers, p. 68). If `lo_B < hi_S` and `lo_S < hi_B`, the pivot mechanism has an
expected deficit. The deficit is positive where `max lo < θ_S < θ_B < min hi`; the book prints
`θ_S > θ_B`, where there is no trade and no transfer. -/
theorem lemma_3_11 (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi) :
    (tradePivot D).surplus D < 0 := by
  have hA := tradePivot_isAdmissible D
  have hle : ∀ᵐ θ ∂prior D, (tradePivot D).tB θ - (tradePivot D).tS θ ≤ 0 :=
    (ae_isProfile D).mono fun θ hθ => tradePivot_surplus_nonpos h1.le hθ
  refine lt_of_le_of_ne (integral_nonpos_of_ae hle) fun h0 => ?_
  have hint : Integrable (fun θ => (tradePivot D).tS θ - (tradePivot D).tB θ) (prior D) :=
    hA.integrable_tS.sub hA.integrable_tB
  have h3 : ∫ θ, ((tradePivot D).tS θ - (tradePivot D).tB θ) ∂prior D = 0 := by
    have e : ∀ θ, (tradePivot D).tS θ - (tradePivot D).tB θ =
        -((tradePivot D).tB θ - (tradePivot D).tS θ) := fun θ => by ring
    simp only [e]
    rw [integral_neg]
    exact neg_eq_zero.2 h0
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun θ hθ => by
    simp only [Pi.zero_apply]; linarith) hint).1 h3
  have h5 : max (D 0).lo (D 1).lo < min (D 0).hi (D 1).hi :=
    max_lt (lt_min (D 0).lo_lt_hi h2) (lt_min h1 (D 1).lo_lt_hi)
  obtain ⟨m, h6, h7⟩ := exists_between h5
  obtain ⟨θ, h8, h9, h10⟩ := exists_types_in_rect (D := D) (le_max_left _ _) h6
    (h7.le.trans (min_le_left _ _)) ((le_max_right _ _).trans h6.le) h7 (min_le_right _ _)
    (h4.and (ae_isProfile D))
  have h11 : θ 0 < θ 1 := h8.2.trans h9.1
  have h12 := ((lemma_3_11_cases D θ h10.2).2 (efficientTrade_of_le h11.le)).2.2.2
    (efficientTrade_of_lt (by simpa using h9.2.trans_le (min_le_left _ _)))
    (efficientTrade_of_lt (by simpa using (le_max_right _ _).trans_lt h8.1))
  have h13 : (tradePivot D).tS θ - (tradePivot D).tB θ = 0 := h10.1
  linarith

/-- With overlapping intervals the first-best rule violates the budget constraint (3.68). -/
theorem efficientTrade_virtual_neg (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi) :
    ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D < 0 := by
  rw [← tradePivot_surplus]
  exact lemma_3_11 h1 h2

/-! ### Proposition 3.12 -/

/-- **Proposition 3.12** (Myerson-Satterthwaite; Börgers, p. 66) for every first-best rule, whatever
its decision in the case of equal values. If `lo_B < hi_S` and `lo_S < hi_B`, no incentive
compatible, individually rational mechanism with such a rule is budget balanced, not even ex ante
(and the receipts exceed the payments in expectation). -/
theorem proposition_3_12_ties (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    {M : TradeMechanism} (hM : M.IsAdmissible D) (hq : M.q =ᵐ[prior D] efficientTrade)
    (hIC : M.IsIC D) (hIR : M.IsIR D) :
    M.surplus D < 0 ∧ ¬M.IsExAnteBalanced D ∧ ¬M.IsBalanced D := by
  have h : M.surplus D < 0 := by
    refine (TradeMechanism.surplus_le hM hIC hIR).1.trans_lt (lt_of_eq_of_lt ?_
      (efficientTrade_virtual_neg h1 h2))
    exact integral_congr_ae (hq.mono fun θ hθ => by simp only [hθ])
  have h' : ¬M.IsExAnteBalanced D := fun hb =>
    h.ne ((TradeMechanism.isExAnteBalanced_iff hM).1 hb)
  exact ⟨h, h', fun hb => h' hb.exAnte⟩

/-- The "if" part of Proposition 3.12 (Börgers, p. 66): trade at any price in `[hi_S, lo_B]` in the
first case, no trade in the second case. If `hi_B = lo_S`, the posted price at this value trades
only at the one type vector with equal values, as (3.61) requires. -/
theorem proposition_3_12_if (D : Fin 2 → TypeDensity) :
    (∀ p ∈ Set.Icc (D 0).hi (D 1).lo, ∀ θ, IsProfile D θ →
        (tradePostedPrice p).q θ = efficientTrade θ ∧ (tradePostedPrice p).q θ = 1) ∧
      ((D 1).hi ≤ (D 0).lo → ∀ θ, IsProfile D θ →
        (tradePostedPrice (D 0).lo).q θ = efficientTrade θ ∧
          (θ 0 ≠ θ 1 → (tradePostedPrice (D 0).lo).q θ = 0)) := by
  refine ⟨fun p hp θ hθ => ?_, fun h θ hθ => ?_⟩
  · have h1 : θ 0 ≤ p := (hθ 0).2.trans hp.1
    have h2 : p ≤ θ 1 := hp.2.trans (hθ 1).1
    rw [tradePrices_q, efficientTrade_of_le (h1.trans h2)]
    simp [h1, h2]
  · rw [tradePrices_q]
    have h3 : θ 1 ≤ θ 0 := (hθ 1).2.trans (h.trans (hθ 0).1)
    rcases h3.eq_or_lt with h4 | h4
    · have h5 : θ 0 = (D 0).lo := le_antisymm (by linarith [(hθ 1).2]) (hθ 0).1
      rw [efficientTrade_of_le h4.ge]
      simp [h4, h5]
    · have h5 : ¬(θ 0 ≤ (D 0).lo ∧ (D 0).lo ≤ θ 1) := fun h5 => by linarith [h5.1, h5.2]
      rw [efficientTrade_of_lt h4]
      simp [h5]

/-- **Proposition 3.12** (Myerson and Satterthwaite; Börgers, p. 66). An incentive compatible,
individually rational and ex post budget balanced direct mechanism with the decision rule `q*` of
(3.61) exists iff `lo_B ≥ hi_S` or `lo_S ≥ hi_B`. -/
theorem proposition_3_12 (D : Fin 2 → TypeDensity) :
    (∃ M : TradeMechanism, M.IsAdmissible D ∧ (∀ θ, IsProfile D θ → M.q θ = efficientTrade θ) ∧
      M.IsIC D ∧ M.IsIR D ∧ M.IsBalanced D) ↔ (D 0).hi ≤ (D 1).lo ∨ (D 1).hi ≤ (D 0).lo := by
  constructor
  · rintro ⟨M, hM, hq, hIC, hIR, hb⟩
    by_contra h
    push Not at h
    exact (proposition_3_12_ties h.1 h.2 hM ((ae_isProfile D).mono hq) hIC hIR).2.2 hb
  · obtain ⟨h1, h2⟩ := proposition_3_12_if D
    rintro (h | h)
    · obtain ⟨a1, -, -, -, a2, a3, a4⟩ := tradePostedPrice_spec D (D 0).hi
      exact ⟨_, a1, fun θ hθ => (h1 _ ⟨le_rfl, h⟩ θ hθ).1, a2, a3, a4⟩
    · obtain ⟨a1, -, -, -, a2, a3, a4⟩ := tradePostedPrice_spec D (D 0).lo
      exact ⟨_, a1, fun θ hθ => (h2 h θ hθ).1, a2, a3, a4⟩

/-! ### Problem (b): two of the three properties -/

/-- **Problem (b)** of Section 3.6 for trade (Börgers, p. 75): the first-best rule with incentive
compatibility and individual rationality, but without budget balance. -/
theorem problem_3_b_trade_ic_ir (D : Fin 2 → TypeDensity) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.q = efficientTrade ∧ M.IsIC D ∧ M.IsIR D :=
  ⟨tradePivot D, tradePivot_isAdmissible D, rfl, (lemma_3_9 D).1, (lemma_3_9 D).2.1⟩

/-- **Problem (b)** for trade: the first-best rule with incentive compatibility and ex post budget
balance, but without individual rationality. The expected deficit of the pivot mechanism is charged
to the seller, and the budget is then balanced at every type vector as in Proposition 3.6. -/
theorem problem_3_b_trade_ic_bb (D : Fin 2 → TypeDensity) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.q = efficientTrade ∧ M.IsIC D ∧ M.IsBalanced D := by
  have hA := tradePivot_isAdmissible D
  have h1 := TradeMechanism.shift_isAdmissible hA ((tradePivot D).surplus D) 0
  have h2 : ((tradePivot D).shift ((tradePivot D).surplus D) 0).surplus D = 0 := by
    rw [TradeMechanism.shift_surplus hA]; ring
  obtain ⟨M', a1, a2, a3, -, -, a4, -⟩ := TradeMechanism.claim_3_4_exante_to_expost h1
    ((TradeMechanism.isExAnteBalanced_iff h1).2 h2)
  exact ⟨M', a1, a2, a4.2 ((TradeMechanism.shift_isIC hA _ _).2 (lemma_3_9 D).1), fun θ _ => a3 θ⟩

/-- Trade whenever it is efficient, at the price halfway between the reported values. -/
noncomputable def splitDifference : TradeMechanism where
  q := efficientTrade
  tS θ := (θ 0 + θ 1) / 2 * efficientTrade θ
  tB θ := (θ 0 + θ 1) / 2 * efficientTrade θ

/-- **Problem (b)** for trade: the first-best rule with individual rationality (at every type
vector) and ex post budget balance, but without incentive compatibility. -/
theorem problem_3_b_trade_ir_bb (D : Fin 2 → TypeDensity) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.q = efficientTrade ∧ M.IsIR D ∧ M.IsExPostIR D ∧
      M.IsBalanced D := by
  have hm : Measurable fun θ : Fin 2 → ℝ => (θ 0 + θ 1) / 2 * efficientTrade θ :=
    (((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2).mul
      measurable_efficientTrade
  have hA : splitDifference.IsAdmissible D := by
    refine TradeMechanism.isAdmissible_of_bdd (efficientTrade_isTradeRule D).1 hm hm
      (B := (|(D 0).lo| + |(D 0).hi| + (|(D 1).lo| + |(D 1).hi|)) / 2) fun θ hθ => ?_
    have h : |(θ 0 + θ 1) / 2 * efficientTrade θ| ≤
        (|(D 0).lo| + |(D 0).hi| + (|(D 1).lo| + |(D 1).hi|)) / 2 := by
      have h0 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 0)
      have h1 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 1)
      rw [abs_mul, abs_of_nonneg (efficientTrade_mem θ).1]
      refine (mul_le_of_le_one_right (abs_nonneg _) (efficientTrade_mem θ).2).trans ?_
      rw [abs_div, abs_two]
      linarith [abs_add_le (θ 0) (θ 1)]
    exact ⟨h, h⟩
  have hir : splitDifference.IsExPostIR D := by
    intro θ _
    simp only [splitDifference]
    rcases le_or_gt (θ 0) (θ 1) with h | h
    · rw [efficientTrade_of_le h]
      exact ⟨by linarith, by linarith⟩
    · rw [efficientTrade_of_lt h]
      simp
  exact ⟨_, hA, rfl, hir.isIR hA, hir, fun _ _ => rfl⟩

end Borgers.BayesianExamples
