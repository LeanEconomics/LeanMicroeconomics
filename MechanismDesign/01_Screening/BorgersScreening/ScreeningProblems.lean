/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.PostedPriceOptimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Problems (a), (b) and (c) of Chapter 2

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.6 (p. 30).

* **Problem (a)**: the seller posts the price `1/2`; if the buyer declines, a price is drawn from
  the uniform distribution on `[lo, hi]` and offered. `twoStage` is this game as a
  `DynamicProcedure`; `problem_2_a_optimal` gives the buyer's optimal strategy, and `problem_2_a`
  the equivalent direct mechanism. Type `θ` accepts the first price iff
  `(θ - lo)² / (2 (hi - lo)) ≤ θ - 1/2`; by `problem_2_a_cutoff` this means
  `θ ≥ hi - √((hi - lo)(hi + lo - 1))` if `lo + hi ≥ 1`, and never happens if `lo + hi < 1`.
* **Problem (b)**: with the two types `1` and `2` revenue equivalence fails (`problem_2_b`).
* **Problem (c)**: Proposition 2.5 remains true for discrete distributions, and for every law of
  types concentrated on any set of types in `[lo, hi]`, although the mechanism only has to satisfy
  the constraints of the types in that set (`problem_2_c`). For finitely many types an optimal price
  is one of the types (`problem_2_c_finite`). Two changes are needed: indifferent types must buy,
  and `1 - F(p)` must be replaced by the probability of a value of at least `p`; with `1 - F(p)` an
  optimal price need not exist (`problem_2_c_printed_price_fails`).
-/

namespace Borgers.Screening

open MeasureTheory Filter MWG.MechanismDesign

/-! ### Problem (a) -/

variable {lo hi : ℝ}

/-- **Problem 2(a)** (Börgers, p. 30): the two-stage mechanism. The signal at each stage is the
price offered: `1/2` at the first stage, and a price drawn from the uniform distribution on
`[lo, hi]` at the second. The action says whether the buyer accepts; if he accepts the first price,
the second stage is irrelevant. -/
noncomputable def twoStage (h : lo < hi) : DynamicProcedure ℝ ℝ Bool where
  P := (uniformDensity lo hi h).measure
  prob := (uniformDensity lo hi h).isProbabilityMeasure
  horizon := 2
  signal
    | [], _ => 1 / 2
    | _ :: _, w => w
  outcome
    | (p₁, true) :: _, _ => Lottery.sure true p₁
    | [(_, false), (p₂, true)], _ => Lottery.sure true p₂
    | _, _ => Lottery.sure false 0

/-- Buying at the first stage: the utility `θ - 1/2` is at least the expected utility
`(θ - lo)² / (2 (hi - lo))` from waiting for the random price. -/
def BuysFirst (lo hi θ : ℝ) : Prop := (θ - lo) ^ 2 / (2 * (hi - lo)) ≤ θ - 1 / 2

/-- **Problem 2(a)**, the first-stage decision in closed form (Börgers, p. 30). For types in
`[lo, hi]`: if `lo + hi ≥ 1`, the types that buy at the price `1/2` are those above the cutoff
`hi - √((hi - lo)(hi + lo - 1))`. If `lo + hi < 1`, no type does. -/
theorem problem_2_a_cutoff (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    (1 ≤ lo + hi → (BuysFirst lo hi θ ↔ hi - √((hi - lo) * (hi + lo - 1)) ≤ θ)) ∧
      (lo + hi < 1 → ¬BuysFirst lo hi θ) := by
  have hL : 0 < 2 * (hi - lo) := by linarith
  have key : BuysFirst lo hi θ ↔ (hi - θ) ^ 2 ≤ (hi - lo) * (hi + lo - 1) := by
    rw [BuysFirst, div_le_iff₀ hL]
    constructor <;> intro h' <;> nlinarith
  have hy : 0 ≤ hi - θ := by linarith [hθ.2]
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · have h4 := mul_nonneg (sub_nonneg.2 h.le) (by linarith : (0 : ℝ) ≤ hi + lo - 1)
    have h5 : (hi - θ) ^ 2 ≤ (hi - lo) * (hi + lo - 1) ↔ hi - θ ≤ √((hi - lo) * (hi + lo - 1)) :=
      ⟨fun h' => Real.le_sqrt_of_sq_le h', fun h' => by
        rw [← Real.sq_sqrt h4]
        exact pow_le_pow_left₀ hy h' 2⟩
    rw [key, h5]
    constructor <;> intro h' <;> linarith
  · have h3 := key.1 h2
    have h4 : (hi - lo) * (hi + lo - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith [sq_nonneg (hi - θ)]

/-- Integrals over the prices not above `θ` under the uniform distribution. -/
theorem uniform_integral_below (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) (g : ℝ → ℝ) :
    ∫ w, (if w ≤ θ then g w else 0) ∂(uniformDensity lo hi h).measure =
      (hi - lo)⁻¹ * ∫ x in lo..θ, g x := by
  have e : ∀ x ∈ Set.Ioc lo hi, (if x ≤ θ then g x else 0) * (uniformDensity lo hi h).dens x =
      (Set.Iic θ).indicator (fun x => (hi - lo)⁻¹ * g x) x := by
    intro x hx
    have h1 : (uniformDensity lo hi h).dens x = (hi - lo)⁻¹ := by
      change (Set.Icc lo hi).indicator (fun _ => (hi - lo)⁻¹) x = _
      exact Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx) _
    rw [h1]
    by_cases h2 : x ≤ θ
    · simp [h2, mul_comm]
    · simp [h2]
  rw [TypeDensity.integral_eq]
  change ∫ x in lo..hi, _ = _
  rw [intervalIntegral.integral_of_le h.le, setIntegral_congr_fun measurableSet_Ioc e,
    setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hθ.2,
    integral_const_mul, intervalIntegral.integral_of_le hθ.1]

/-- The outcome of a strategy in the two-stage mechanism. -/
theorem twoStage_reached (h : lo < hi) (s : List (ℝ × Bool) → ℝ → Bool) (w : ℝ) :
    (twoStage h).reached s w = if s [] (1 / 2) = true then Lottery.sure true (1 / 2) else
      if s [(1 / 2, false)] w = true then Lottery.sure true w else Lottery.sure false 0 := by
  have e : (twoStage h).reached s w = (twoStage h).outcome
      [(1 / 2, s [] (1 / 2)), (w, s [(1 / 2, s [] (1 / 2))] w)] w := rfl
  rw [e]
  cases h1 : s [] (1 / 2)
  · cases h2 : s [(1 / 2, false)] w <;> simp [twoStage]
  · simp [twoStage]

open Classical in
/-- The buyer's strategy: at the first stage accept iff `BuysFirst`, later accept iff the price
does not exceed the value. -/
noncomputable def twoStageRule (lo hi θ : ℝ) : List (ℝ × Bool) → ℝ → Bool
  | [], _ => decide (BuysFirst lo hi θ)
  | _ :: _, p => decide (p ≤ θ)

open Classical in
theorem twoStageRule_reached (h : lo < hi) (θ w : ℝ) :
    ((twoStage h).reached (twoStageRule lo hi θ) w).win =
        (if BuysFirst lo hi θ then 1 else if w ≤ θ then 1 else 0) ∧
      ((twoStage h).reached (twoStageRule lo hi θ) w).pay =
        (if BuysFirst lo hi θ then 1 / 2 else if w ≤ θ then w else 0) := by
  rw [twoStage_reached]
  by_cases h1 : BuysFirst lo hi θ <;> by_cases h2 : w ≤ θ <;>
    simp [twoStageRule, h1, h2, Lottery.sure_win, Lottery.sure_pay]

theorem integrable_below (h : lo < hi) (θ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun w => if w ≤ θ then g w else 0) (uniformDensity lo hi h).measure := by
  have := (uniformDensity lo hi h).isProbabilityMeasure
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound (C := max B 0) (Measurable.aestronglyMeasurable
    (Measurable.ite measurableSet_Iic hg.measurable measurable_const)) ?_
  filter_upwards [mem_ae_iff.2 (uniformDensity lo hi h).measure_compl_Icc] with x hx
  split_ifs
  · exact (hB x hx).trans (le_max_left _ _)
  · simp

/-- The strategy of type `θ`, for which expected utility exists. -/
noncomputable def twoStageStrategy (h : lo < hi) (θ : ℝ) : (twoStage h).Strategy :=
  ⟨twoStageRule lo hi θ, by
    have := (uniformDensity lo hi h).isProbabilityMeasure
    simp only [(twoStageRule_reached h θ _).1, (twoStageRule_reached h θ _).2]
    change AEStronglyMeasurable _ (uniformDensity lo hi h).measure ∧
      Integrable _ (uniformDensity lo hi h).measure
    by_cases h1 : BuysFirst lo hi θ
    · simp only [h1, ↓reduceIte]
      exact ⟨aestronglyMeasurable_const, integrable_const _⟩
    · simp only [h1, ↓reduceIte]
      exact ⟨(integrable_below h θ continuous_const).aestronglyMeasurable,
        integrable_below h θ continuous_id⟩⟩

open Classical in
/-- **Problem 2(a)** (Börgers, p. 30): the equivalent direct mechanism. Types that accept the price
`1/2` get the good and pay `1/2`. Every other type `θ` gets the good with probability
`(θ - lo)/(hi - lo)` and pays `(θ² - lo²)/(2 (hi - lo))` in expectation. -/
noncomputable def twoStageDirect (lo hi : ℝ) : DirectMechanism where
  q θ := if BuysFirst lo hi θ then 1 else (θ - lo) / (hi - lo)
  t θ := if BuysFirst lo hi θ then 1 / 2 else (θ ^ 2 - lo ^ 2) / (2 * (hi - lo))

/-- The probability of getting the good and the expected payment under the buyer's strategy. -/
theorem twoStage_win_pay (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    (twoStage h).toProcedure.win (twoStageStrategy h θ) = (twoStageDirect lo hi).q θ ∧
      (twoStage h).toProcedure.pay (twoStageStrategy h θ) = (twoStageDirect lo hi).t θ := by
  classical
  have hP := (uniformDensity lo hi h).isProbabilityMeasure
  have hL : hi - lo ≠ 0 := by linarith
  have e1 : (twoStage h).toProcedure.win (twoStageStrategy h θ) =
      ∫ w, (if BuysFirst lo hi θ then (1 : ℝ) else if w ≤ θ then 1 else 0)
        ∂(uniformDensity lo hi h).measure :=
    integral_congr_ae (Eventually.of_forall fun w => (twoStageRule_reached h θ w).1)
  have e2 : (twoStage h).toProcedure.pay (twoStageStrategy h θ) =
      ∫ w, (if BuysFirst lo hi θ then (1 / 2 : ℝ) else if w ≤ θ then w else 0)
        ∂(uniformDensity lo hi h).measure :=
    integral_congr_ae (Eventually.of_forall fun w => (twoStageRule_reached h θ w).2)
  rw [e1, e2]
  by_cases h1 : BuysFirst lo hi θ
  · simp [h1, twoStageDirect]
  · simp only [h1, ↓reduceIte, twoStageDirect]
    rw [uniform_integral_below h hθ fun _ => 1, uniform_integral_below h hθ fun w => w]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
    constructor <;> field_simp

/-- The utility of type `θ` in the two-stage mechanism is the larger of `θ - 1/2` and
`(θ - lo)²/(2 (hi - lo))`. -/
theorem twoStageDirect_payoff (h : lo < hi) (θ : ℝ) :
    (twoStageDirect lo hi).payoff θ = max (θ - 1 / 2) ((θ - lo) ^ 2 / (2 * (hi - lo))) := by
  have hL : hi - lo ≠ 0 := by linarith
  by_cases h1 : BuysFirst lo hi θ
  · rw [max_eq_left h1]
    simp [DirectMechanism.payoff, twoStageDirect, h1]
  · rw [max_eq_right (le_of_lt (not_le.1 h1))]
    simp only [DirectMechanism.payoff, twoStageDirect, h1, ↓reduceIte]
    field_simp
    ring

/-- **Problem 2(a)**, the buyer's optimal strategy (Börgers, p. 30). For every type in `[lo, hi]` it
is optimal, among all strategies for which expected utility exists, to accept the price `1/2` iff
`θ - 1/2 ≥ (θ - lo)²/(2 (hi - lo))`, and to accept the random price iff it is at most `θ`. -/
theorem problem_2_a_optimal (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    (twoStage h).toProcedure.IsBest θ (twoStageStrategy h θ) := by
  intro s
  have hP := (uniformDensity lo hi h).isProbabilityMeasure
  have hL : hi - lo ≠ 0 := by linarith
  have hR : (twoStage h).toProcedure.payoff θ (twoStageStrategy h θ) =
      max (θ - 1 / 2) ((θ - lo) ^ 2 / (2 * (hi - lo))) := by
    rw [SellingProcedure.payoff, (twoStage_win_pay h hθ).1, (twoStage_win_pay h hθ).2]
    exact twoStageDirect_payoff h θ
  rw [hR]
  have hw := s.2.1
  have hp := s.2.2
  have e : (twoStage h).toProcedure.payoff θ s =
      θ * ∫ w, ((twoStage h).reached s.1 w).win ∂(uniformDensity lo hi h).measure -
        ∫ w, ((twoStage h).reached s.1 w).pay ∂(uniformDensity lo hi h).measure := rfl
  rw [e]
  simp only [twoStage_reached] at hw hp ⊢
  change AEStronglyMeasurable _ (uniformDensity lo hi h).measure at hw
  change Integrable _ (uniformDensity lo hi h).measure at hp
  by_cases h1 : s.1 [] (1 / 2) = true
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [h1, ↓reduceIte, Lottery.sure_win, Lottery.sure_pay, integral_const]
    simp
  · refine le_trans ?_ (le_max_right _ _)
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hw hp ⊢
    have hw' : Integrable (fun w => (if s.1 [(1 / 2, false)] w = true then Lottery.sure true w
        else Lottery.sure false 0).win) (uniformDensity lo hi h).measure := by
      refine Integrable.of_bound hw 1 (Eventually.of_forall fun w => ?_)
      have := (if s.1 [(1 / 2, false)] w = true then Lottery.sure true w
        else Lottery.sure false 0).win_mem
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
    rw [← integral_const_mul, ← integral_sub (hw'.const_mul θ) hp]
    have h2 : ∫ w, (if w ≤ θ then θ - w else 0) ∂(uniformDensity lo hi h).measure =
        (θ - lo) ^ 2 / (2 * (hi - lo)) := by
      have h3 : ∫ x in lo..θ, (θ - x) = (θ - lo) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
          smul_eq_mul]
        ring
      rw [uniform_integral_below h hθ fun w => θ - w, h3]
      field_simp
    rw [← h2]
    refine integral_mono ((hw'.const_mul θ).sub hp)
      (integrable_below h θ (continuous_const.sub continuous_id)) fun w => ?_
    by_cases h3 : s.1 [(1 / 2, false)] w = true <;> by_cases h4 : w ≤ θ <;>
      simp only [h3, h4, Bool.false_eq_true, ↓reduceIte, Lottery.sure_win, Lottery.sure_pay] <;>
      linarith

/-- **Problem 2(a)** (Börgers, p. 30). In the direct mechanism `twoStageDirect` every type gets the
good with the same probability and makes the same expected payment as under his optimal strategy in
the two-stage mechanism; it is incentive compatible, so telling the truth is optimal, and it is
individually rational. -/
theorem problem_2_a (h : lo < hi) :
    (∀ θ ∈ Set.Icc lo hi, (twoStage h).toProcedure.IsBest θ (twoStageStrategy h θ) ∧
      (twoStageDirect lo hi).q θ = (twoStage h).toProcedure.win (twoStageStrategy h θ) ∧
      (twoStageDirect lo hi).t θ = (twoStage h).toProcedure.pay (twoStageStrategy h θ)) ∧
      (twoStageDirect lo hi).IsFeasible (Set.Icc lo hi) := by
  refine ⟨fun θ hθ => ⟨problem_2_a_optimal h hθ, (twoStage_win_pay h hθ).1.symm,
    (twoStage_win_pay h hθ).2.symm⟩, fun θ hθ => ?_, fun θ hθ r hr => ?_, fun θ _ => ?_⟩
  · rw [← (twoStage_win_pay h hθ).1]
    exact (twoStage h).toProcedure.win_mem _
  · have := problem_2_a_optimal h hθ (twoStageStrategy h r)
    unfold SellingProcedure.payoff at this
    rwa [(twoStage_win_pay h hθ).1, (twoStage_win_pay h hθ).2, (twoStage_win_pay h hr).1,
      (twoStage_win_pay h hr).2] at this
  · rw [twoStageDirect_payoff h]
    exact le_max_of_le_right (div_nonneg (sq_nonneg _) (by linarith))

/-- **Problem 2(a)** for types in `[0, 1]` (Börgers, p. 30): no type below `1` buys at the first
stage, type `1` is indifferent, and the equivalent direct mechanism has `q(θ) = θ` and
`t(θ) = θ²/2` for `θ < 1`. -/
theorem problem_2_a_unit {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ¬BuysFirst 0 1 θ ∧ BuysFirst 0 1 1 ∧ (twoStageDirect 0 1).q θ = θ ∧
      (twoStageDirect 0 1).t θ = θ ^ 2 / 2 := by
  have h1 : ¬BuysFirst 0 1 θ := by
    unfold BuysFirst
    nlinarith [mul_pos (sub_pos.2 hθ.2) (sub_pos.2 hθ.2)]
  refine ⟨h1, by unfold BuysFirst; norm_num, ?_, ?_⟩ <;> simp [twoStageDirect, h1]

/-! ### Problem (b) -/

/-- The law of a type that is `1` or `2` with equal probability. -/
noncomputable def twoTypes : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 2

theorem twoTypes_isProbabilityMeasure : IsProbabilityMeasure twoTypes := by
  refine ⟨?_⟩
  simp [twoTypes, ENNReal.inv_two_add_inv_two]

theorem twoTypes_compl : twoTypes ({1, 2} : Set ℝ)ᶜ = 0 := by
  have hs : MeasurableSet ({1, 2} : Set ℝ)ᶜ := (Set.toFinite _).measurableSet.compl
  simp [twoTypes, Measure.dirac_apply' _ hs]

theorem integral_twoTypes (f : ℝ → ℝ) : ∫ x, f x ∂twoTypes = (f 1 + f 2) / 2 := by
  have h : ∀ a : ℝ, Integrable f ((1 / 2 : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoTypes, integral_add_measure (h 1) (h 2), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-- The mechanisms of Problem 2(b): type `2` gets the good and pays `c`, type `1` gets nothing and
pays nothing. -/
noncomputable def highOnly (c : ℝ) : DirectMechanism where
  q θ := if θ = 2 then 1 else 0
  t θ := if θ = 2 then c else 0

/-- **Problem 2(b)** (Börgers, p. 30). Let the buyer have the two possible types `1` and `2`. For
every `c ∈ [1, 2]` the mechanism `highOnly c` is incentive compatible and individually rational. All
these mechanisms have the same `q`, the same payment and the same utility of the lowest type,
but the payment `c` of type `2` and the expected revenue `c/2` differ. So the conclusions of
Lemmas 2.3 and 2.4 fail with two types. -/
theorem problem_2_b : (∀ c ∈ Set.Icc (1 : ℝ) 2, (highOnly c).IsFeasible {1, 2}) ∧
    (∀ c, (highOnly c).q = (highOnly 1).q ∧ (highOnly c).t 1 = 0 ∧ (highOnly c).payoff 1 = 0 ∧
      (highOnly c).t 2 = c ∧ (highOnly c).revenue twoTypes = c / 2) ∧
    (highOnly 1).revenue twoTypes ≠ (highOnly 2).revenue twoTypes := by
  have hrev : ∀ c, (highOnly c).revenue twoTypes = c / 2 := fun c => by
    rw [DirectMechanism.revenue, integral_twoTypes]
    norm_num [highOnly]
  refine ⟨fun c hc => ⟨?_, ?_, ?_⟩, fun c => ⟨rfl, by simp [highOnly],
    by simp [highOnly, DirectMechanism.payoff], by simp [highOnly], hrev c⟩, ?_⟩
  · rintro θ (rfl | rfl) <;> simp [highOnly]
  · rintro θ (rfl | rfl) r (rfl | rfl) <;> norm_num [highOnly, DirectMechanism.payoff] <;>
      linarith [hc.1, hc.2]
  · rintro θ (rfl | rfl) <;> norm_num [highOnly, DirectMechanism.payoff]
    exact hc.2
  · rw [hrev, hrev]
    norm_num

/-! ### Problem (c) -/

/-- **Problem 2(c)** (Börgers, p. 30): yes. Let the type have any law `m` concentrated on a set `T`
of types in `[lo, hi]`, `0 ≤ lo`; `T` may be finite or countable. Some price `p` maximises the
revenue `p · m [p, ∞)`, and every such price, with indifferent types buying, is optimal among all
direct mechanisms that satisfy incentive compatibility and individual rationality for the types in
`T` only. -/
theorem problem_2_c {m : Measure ℝ} [IsProbabilityMeasure m] {T : Set ℝ} (h0 : 0 ≤ lo)
    (hle : lo ≤ hi) (hT : T ⊆ Set.Icc lo hi) (hm : m Tᶜ = 0) :
    (∃ p ∈ Set.Icc lo hi, ∀ p' ∈ Set.Icc lo hi,
      p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p)) ∧
    ∀ p : ℝ, (∀ p' ∈ Set.Icc lo hi, p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p)) →
      (postedPrice p 1).IsOptimal m T := by
  refine ⟨exists_optimal_price m h0 hle, fun p hmax =>
    ⟨postedPrice_isFeasible ⟨zero_le_one, le_rfl⟩ _, fun K hK => ?_⟩⟩
  obtain ⟨K', hag, h1, h2, h3⟩ :=
    hK.2.1.exists_extension hK.2.2 hK.1 hT (Set.Icc lo hi)
  rw [DirectMechanism.revenue_congr hm fun θ hθ => (hag θ hθ).2.symm]
  exact (proposition_2_5_general h0 hle (measure_mono_null (Set.compl_subset_compl.2 hT) hm)
    hmax).2 K' ⟨h1, h2, h3⟩

/-- **Problem 2(c)** for finitely many types (Börgers, p. 30): one of the types is an optimal
price. -/
theorem problem_2_c_finite {m : Measure ℝ} [IsProbabilityMeasure m] {T : Finset ℝ}
    (hne : T.Nonempty) (h0 : ∀ θ ∈ T, 0 ≤ θ) (hm : m (T : Set ℝ)ᶜ = 0) :
    ∃ p ∈ T, (postedPrice p 1).IsOptimal m T := by
  obtain ⟨p, hp, hmax⟩ := T.exists_max_image (fun p => p * m.real (Set.Ici p)) hne
  have hT : (T : Set ℝ) ⊆ Set.Icc (T.min' hne) (T.max' hne) := fun θ hθ =>
    ⟨T.min'_le θ hθ, T.le_max' θ hθ⟩
  refine ⟨p, hp, (problem_2_c (h0 _ (T.min'_mem hne)) (T.min'_le_max' hne) hT hm).2 p
    fun p' hp' => ?_⟩
  -- raise the price to the next type
  have hS : (T.filter fun θ => p' ≤ θ).Nonempty :=
    ⟨T.max' hne, Finset.mem_filter.2 ⟨T.max'_mem hne, hp'.2⟩⟩
  set r := (T.filter fun θ => p' ≤ θ).min' hS with hr
  have hrm := Finset.mem_filter.1 ((T.filter fun θ => p' ≤ θ).min'_mem hS)
  have h1 : m.real (Set.Ici p') ≤ m.real (Set.Ici r) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [mem_ae_iff.2 hm] with θ hθ hθ'
    exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hθ, hθ'⟩)
  have h2 : 0 ≤ r := h0 r hrm.1
  calc p' * m.real (Set.Ici p') ≤ r * m.real (Set.Ici p') :=
        mul_le_mul_of_nonneg_right hrm.2 measureReal_nonneg
    _ ≤ r * m.real (Set.Ici r) := mul_le_mul_of_nonneg_left h1 h2
    _ ≤ p * m.real (Set.Ici p) := hmax r hrm.1

theorem twoTypes_real_Iic (p : ℝ) : twoTypes.real (Set.Iic p) =
    ((if 1 ≤ p then 1 else 0) + (if 2 ≤ p then 1 else 0)) / 2 := by
  have := integral_twoTypes ((Set.Iic p).indicator fun _ => 1)
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at this
  rw [this]
  simp [Set.indicator]

/-- **Problem 2(c)**, why the formula of Proposition 2.5 has to change (Börgers, pp. 17 and 30). If
the type is `1` or `2` with equal probability and `F` is its distribution function, no price in
`[1, 2]` maximises `p (1 - F(p))`: prices just below `2` earn almost `1`, but `1 - F(2) = 0`. So
the argmax in the printed proposition is empty, although the posted prices `1` and `2`, accepted by
indifferent types, are optimal. -/
theorem problem_2_c_printed_price_fails :
    (¬∃ p ∈ Set.Icc (1 : ℝ) 2, ∀ p' ∈ Set.Icc (1 : ℝ) 2,
      p' * (1 - twoTypes.real (Set.Iic p')) ≤ p * (1 - twoTypes.real (Set.Iic p))) ∧
    (postedPrice 1 1).IsOptimal twoTypes {1, 2} ∧ (postedPrice 2 1).IsOptimal twoTypes {1, 2} := by
  have hP := twoTypes_isProbabilityMeasure
  have hrev : ∀ p, (postedPrice p 1).revenue twoTypes =
      p * ((if p ≤ 1 then 1 else 0) + (if p ≤ 2 then 1 else 0)) / 2 := fun p => by
    rw [postedPrice_one_revenue]
    have := integral_twoTypes ((Set.Ici p).indicator fun _ => 1)
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at this
    rw [this]
    simp [Set.indicator, mul_div_assoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    rw [twoTypes_real_Iic] at h
    rcases hp.2.lt_or_eq with h2 | h2
    · have h3 := h ((p + 2) / 2) ⟨by linarith [hp.1], by linarith⟩
      rw [twoTypes_real_Iic] at h3
      have a1 : (1 : ℝ) ≤ (p + 2) / 2 := by linarith [hp.1]
      have a2 : ¬(2 : ℝ) ≤ (p + 2) / 2 := by linarith
      simp only [a1, a2, hp.1, not_le.2 h2, ↓reduceIte] at h3
      linarith
    · have h3 := h 1 ⟨le_rfl, by norm_num⟩
      rw [twoTypes_real_Iic, h2] at h3
      norm_num at h3
  · have hT : ({1, 2} : Set ℝ) ⊆ Set.Icc 1 2 := by rintro θ (rfl | rfl) <;> norm_num
    have key := (problem_2_c (m := twoTypes) zero_le_one one_le_two hT twoTypes_compl).2
    have hbound : ∀ p' ∈ Set.Icc (1 : ℝ) 2, p' * twoTypes.real (Set.Ici p') ≤ 1 := fun p' hp' => by
      rw [← postedPrice_one_revenue, hrev]
      rcases hp'.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · simp only [not_le.2 h, hp'.2, ↓reduceIte]
        linarith [hp'.2]
    constructor
    · refine key 1 fun p' hp' => (hbound p' hp').trans (le_of_eq ?_)
      rw [← postedPrice_one_revenue, hrev]; norm_num
    · refine key 2 fun p' hp' => (hbound p' hp').trans (le_of_eq ?_)
      rw [← postedPrice_one_revenue, hrev]; norm_num

end Borgers.Screening
