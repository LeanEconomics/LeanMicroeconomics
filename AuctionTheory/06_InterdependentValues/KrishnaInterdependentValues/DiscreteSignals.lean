/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.TwoBidderBeliefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem 6.5: discrete signals and an equilibrium in mixed strategies

Krishna, *Auction Theory*, pp. 103-104. The common value `V` and the two signals take only the
values `0` and `1`. A mixed strategy gives for each signal a probability distribution of the bid.

* `bidProfit`: the expected profit of a bid given the own signal, when the rival draws his bid from
  his mixed strategy; the expectation is over the value, the rival's signal and the rival's bid.
* `IsMixedEq`: Bayesian-Nash equilibrium in mixed strategies: no other distribution of the bid is
  better, for either bidder and either signal.
* `problem_6_5`: it is an equilibrium that the signal `0` bids `E[V | X₁ = 0, X₂ = 0] = 1/5`, and
  the signal `1` draws its bid from `G(b) = (4/5) (5b - 1) / (4 - 5b)` on `[1/5, 8/15]`.
* `problem_6_5_no_pure`: there is no symmetric equilibrium in pure strategies.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **The joint distribution of `V`, `X₁` and `X₂`** (Krishna, p. 103). -/
noncomputable def discreteProb (v x y : Fin 2) : ℝ :=
  if x = y then if x = v then 2 / 9 else 1 / 18 else 1 / 9

/-- The probabilities sum to one, each signal has probability `1/2`, and `E[V | X₁, X₂]` is `1/5`
for two signals `0`, `1/2` for different signals and `4/5` for two signals `1`. -/
theorem discreteProb_facts :
    (∀ v x y, 0 ≤ discreteProb v x y) ∧ ∑ v, ∑ x, ∑ y, discreteProb v x y = 1 ∧
      (∀ x, ∑ v, ∑ y, discreteProb v x y = 1 / 2) ∧
      ∀ x y, (∑ v : Fin 2, (v : ℝ) * discreteProb v x y) / ∑ v, discreteProb v x y =
        if x = y then if x = 0 then 1 / 5 else 4 / 5 else 1 / 2 := by
  refine ⟨fun v x y => ?_, ?_, fun x => ?_, fun x y => ?_⟩
  · unfold discreteProb; split_ifs <;> norm_num
  · simp [Fin.sum_univ_two, discreteProb]; norm_num
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x with rfl | rfl <;>
      simp [Fin.sum_univ_two, discreteProb] <;> norm_num
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x with rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) y with rfl | rfl <;>
      simp [Fin.sum_univ_two, discreteProb] <;> norm_num

/-- **The expected profit** of bidder `i` with signal `x` from the bid `b` in the first-price
auction, when the rival with signal `y` draws his bid from the distribution `σ i.rev y`. -/
noncomputable def bidProfit (σ : Fin 2 → Fin 2 → Measure ℝ) (i x : Fin 2) (b : ℝ) : ℝ :=
  (∑ v, ∑ y, discreteProb v x y * ∫ a, (firstPrice (Fin 2) 0).payoff
    (Function.update (fun _ => a) i b) i (v : ℝ) ∂(σ i.rev y)) / ∑ v, ∑ y, discreteProb v x y

/-- **Equilibrium in mixed strategies**: `σ i x` is the distribution of the bid of bidder `i` with
signal `x`, and no distribution `τ` of the bid has a higher expected profit. -/
def IsMixedEq (σ : Fin 2 → Fin 2 → Measure ℝ) : Prop :=
  ∀ i x, IsProbabilityMeasure (σ i x) ∧ Integrable (bidProfit σ i x) (σ i x) ∧
    ∀ τ : Measure ℝ, IsProbabilityMeasure τ → Integrable (bidProfit σ i x) τ →
      ∫ b, bidProfit σ i x b ∂τ ≤ ∫ b, bidProfit σ i x b ∂(σ i x)

/-- The probability to win with the bid `b` against a bid drawn from `μ`. -/
noncomputable def winChance (μ : Measure ℝ) (b : ℝ) : ℝ := ∫ a, winShare b a ∂μ

/-- The expected profit in terms of the chances to win against a rival with either signal. -/
theorem bidProfit_eq (σ : Fin 2 → Fin 2 → Measure ℝ) (i : Fin 2) (b : ℝ) :
    bidProfit σ i 0 b = 5 / 9 * (1 / 5 - b) * winChance (σ i.rev 0) b +
        4 / 9 * (1 / 2 - b) * winChance (σ i.rev 1) b ∧
      bidProfit σ i 1 b = 4 / 9 * (1 / 2 - b) * winChance (σ i.rev 0) b +
        5 / 9 * (4 / 5 - b) * winChance (σ i.rev 1) b := by
  have hne : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) i
  have e : ∀ (v y : Fin 2), ∫ a, (firstPrice (Fin 2) 0).payoff (Function.update (fun _ => a) i b) i
      (v : ℝ) ∂(σ i.rev y) = winChance (σ i.rev y) b * ((v : ℝ) - b) := fun v y => by
    rw [winChance, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only
    rw [firstPrice_payoff, winProb_eq_winShare, sub_zero, sub_zero, Function.update_self,
      Function.update_of_ne hne]
  constructor
  · rw [bidProfit, discreteProb_facts.2.2.1]
    simp only [e, Fin.sum_univ_two, discreteProb]
    simp
    ring
  · rw [bidProfit, discreteProb_facts.2.2.1]
    simp only [e, Fin.sum_univ_two, discreteProb]
    simp
    ring

theorem winChance_neg (μ : Measure ℝ) {b : ℝ} (hb : b < 0) : winChance μ b = 0 := by
  simp only [winChance, winShare_of_neg hb, integral_zero]

theorem winChance_dirac (c b : ℝ) : winChance (Measure.dirac c) b = winShare b c :=
  integral_dirac _ _

/-- Against a distribution without atoms the chance to win is the distribution function. -/
theorem winChance_eq (μ : Measure ℝ) [NullSingletonClass μ] {b : ℝ} (hb : 0 ≤ b) :
    winChance μ b = μ.real (Set.Iic b) := by
  have e : ∀ᵐ a ∂μ, winShare b a = (Set.Iic b).indicator (fun _ => 1) a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) b)] with a ha
    rcases lt_trichotomy a b with h | h | h
    · rw [winShare_of_lt hb h, Set.indicator_of_mem (show a ∈ Set.Iic b from h.le)]
    · exact absurd h ha
    · rw [winShare_of_gt h, Set.indicator_of_notMem (show a ∉ Set.Iic b from not_le.2 h)]
  rw [winChance, integral_congr_ae e, integral_indicator_const _ measurableSet_Iic, smul_eq_mul,
    mul_one]

/-! ### The distribution `G` -/

/-- **The distribution function of Problem 6.5**, for `1/5 ≤ b ≤ 8/15`. -/
noncomputable def mixCdf (b : ℝ) : ℝ := 4 / 5 * ((5 * b - 1) / (4 - 5 * b))

/-- The density of `G`. -/
noncomputable def mixPdf : ℝ → ℝ :=
  (Set.Ioc (1 / 5 : ℝ) (8 / 15)).indicator fun b => 12 / (4 - 5 * b) ^ 2

/-- The distribution of the bids of the signal `1`. -/
noncomputable def mixLaw : Measure ℝ := volume.withDensity fun b => ENNReal.ofReal (mixPdf b)

theorem mixPdf_nonneg (b : ℝ) : 0 ≤ mixPdf b := Set.indicator_nonneg (fun _ _ => by positivity) b

theorem mixPdf_integral {b : ℝ} (h0 : 1 / 5 ≤ b) (h1 : b ≤ 8 / 15) :
    IntegrableOn (fun b : ℝ => 12 / (4 - 5 * b) ^ 2) (Set.Ioc (1 / 5) b) ∧
      ∫ s in Set.Ioc (1 / 5) b, 12 / (4 - 5 * s) ^ 2 = mixCdf b := by
  have hne : ∀ s ∈ Set.uIcc (1 / 5) b, 4 - 5 * s ≠ 0 := fun s hs => by
    rw [Set.uIcc_of_le h0] at hs
    have : 0 < 4 - 5 * s := by linarith [hs.2]
    exact this.ne'
  have hi : IntervalIntegrable (fun s : ℝ => 12 / (4 - 5 * s) ^ 2) volume (1 / 5) b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      fun s hs => pow_ne_zero 2 (hne s hs))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 hi, ?_⟩
  rw [← intervalIntegral.integral_of_le h0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := mixCdf) (fun s hs => ?_) hi]
  · simp [mixCdf]
  · have h2 := hne s hs
    have a1 : HasDerivAt (fun s : ℝ => 5 * s - 1) 5 s := by
      simpa using ((hasDerivAt_id s).const_mul 5).sub_const 1
    have a2 : HasDerivAt (fun s : ℝ => 4 - 5 * s) (-5) s := by
      simpa using ((hasDerivAt_id s).const_mul 5).const_sub 4
    refine ((a1.div a2 h2).const_mul (4 / 5)).congr_deriv ?_
    field_simp
    ring

/-- **`G` is a probability distribution on `[1/5, 8/15]` with the printed distribution function**
(Krishna, p. 104). -/
theorem mixLaw_facts : IsProbabilityMeasure mixLaw ∧ NullSingletonClass mixLaw ∧
    (∀ b, b ≤ 1 / 5 → mixLaw.real (Set.Iic b) = 0) ∧
    (∀ b ∈ Set.Icc (1 / 5 : ℝ) (8 / 15), mixLaw.real (Set.Iic b) = mixCdf b) ∧
    (∀ b, 8 / 15 ≤ b → mixLaw.real (Set.Iic b) = 1) ∧
    ∀ᵐ b ∂mixLaw, b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15) := by
  have hm : Measurable mixPdf := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have key : ∀ S : Set ℝ, MeasurableSet S → ∀ c ∈ Set.Icc (1 / 5 : ℝ) (8 / 15),
      S ∩ Set.Ioc (1 / 5) (8 / 15) = Set.Ioc (1 / 5) c → mixLaw S = ENNReal.ofReal (mixCdf c) := by
    intro S hS c hc h
    obtain ⟨h1, h2⟩ := mixPdf_integral hc.1 hc.2
    have e : (fun b => ENNReal.ofReal (mixPdf b)) = (Set.Ioc (1 / 5 : ℝ) (8 / 15)).indicator
        fun b => ENNReal.ofReal (12 / (4 - 5 * b) ^ 2) := by
      funext b
      by_cases hb : b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15)
      · rw [mixPdf, Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      · rw [mixPdf, Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, ENNReal.ofReal_zero]
    rw [mixLaw, withDensity_apply _ hS, e, setLIntegral_indicator measurableSet_Ioc,
      Set.inter_comm, h, ← ofReal_integral_eq_lintegral_ofReal h1
        (.of_forall fun _ => by positivity), h2]
  have hG0 : mixCdf (1 / 5) = 0 := by norm_num [mixCdf]
  have hG1 : mixCdf (8 / 15) = 1 := by norm_num [mixCdf]
  have hG : ∀ b ∈ Set.Icc (1 / 5 : ℝ) (8 / 15), 0 ≤ mixCdf b := fun b hb =>
    mul_nonneg (by norm_num) (div_nonneg (by linarith [hb.1]) (by linarith [hb.2]))
  have l0 : (1 / 5 : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (8 / 15) := by constructor <;> norm_num
  have l1 : (8 / 15 : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (8 / 15) := by constructor <;> norm_num
  refine ⟨⟨?_⟩, ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, ?_⟩
  · rw [key _ .univ _ l1 (Set.univ_inter _), hG1, ENNReal.ofReal_one]
  · unfold mixLaw; infer_instance
  · rw [measureReal_def, key _ measurableSet_Iic _ l0, hG0]
    · simp
    · rw [Set.Ioc_self]
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      linarith
  · rw [measureReal_def, key _ measurableSet_Iic b hb, ENNReal.toReal_ofReal (hG b hb)]
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hb.2⟩⟩
  · rw [measureReal_def, key _ measurableSet_Iic _ l1, hG1]
    · simp
    · ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨h.2.trans hb, h⟩⟩
  · refine (ae_withDensity_iff hm.ennreal_ofReal).2 (.of_forall fun b hb => ?_)
    by_contra hc
    exact hb (by rw [mixPdf, Set.indicator_of_notMem hc, ENNReal.ofReal_zero])

/-! ### The equilibrium -/

open Classical in
/-- **The strategy of Problem 6.5** (Krishna, p. 104): the signal `0` bids `1/5`, and the signal `1`
draws its bid from `G`. -/
noncomputable def mixStrategy (x : Fin 2) : Measure ℝ :=
  if x = 0 then Measure.dirac (1 / 5) else mixLaw

theorem mixStrategy_zero : mixStrategy 0 = Measure.dirac (1 / 5) := by simp [mixStrategy]

theorem mixStrategy_one : mixStrategy 1 = mixLaw := by simp [mixStrategy]

/-- The expected profits of all bids: with the signal `0` no bid is better than `1/5`, which gives
`0`; with the signal `1` all bids in `(1/5, 8/15]` give `2/15`, and no bid gives more. -/
theorem mixStrategy_profit (i : Fin 2) :
    (∀ b, bidProfit (fun _ => mixStrategy) i 0 b ≤ 0) ∧
      bidProfit (fun _ => mixStrategy) i 0 (1 / 5) = 0 ∧
      (∀ b, bidProfit (fun _ => mixStrategy) i 1 b ≤ 2 / 15) ∧
      ∀ b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15), bidProfit (fun _ => mixStrategy) i 1 b = 2 / 15 := by
  obtain ⟨-, hN, G0, G1, G2, -⟩ := mixLaw_facts
  have hp := bidProfit_eq (fun _ => mixStrategy) i
  simp only [mixStrategy_zero, mixStrategy_one, winChance_dirac] at hp
  have low : ∀ b < (1 / 5 : ℝ), winShare b (1 / 5) = 0 ∧ winChance mixLaw b = 0 := fun b hb => by
    refine ⟨winShare_of_gt hb, ?_⟩
    rcases lt_or_ge b 0 with h | h
    · exact winChance_neg _ h
    · rw [winChance_eq _ h, G0 b hb.le]
  have mid : ∀ b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15),
      winShare b (1 / 5) = 1 ∧ winChance mixLaw b = mixCdf b := fun b hb => by
    have h0 : 0 ≤ b := by linarith [hb.1]
    exact ⟨winShare_of_lt h0 hb.1, by rw [winChance_eq _ h0, G1 b ⟨hb.1.le, hb.2⟩]⟩
  have high : ∀ b, 8 / 15 < b → winShare b (1 / 5) = 1 ∧ winChance mixLaw b = 1 := fun b hb => by
    have h0 : 0 ≤ b := by linarith
    exact ⟨winShare_of_lt h0 (by linarith), by rw [winChance_eq _ h0, G2 b hb.le]⟩
  have tie : winShare (1 / 5) (1 / 5) = 1 / 2 ∧ winChance mixLaw (1 / 5) = 0 :=
    ⟨winShare_self (by norm_num), by rw [winChance_eq _ (by norm_num), G0 _ le_rfl]⟩
  have on : ∀ b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15),
      bidProfit (fun _ => mixStrategy) i 1 b = 2 / 15 := fun b hb => by
    have h4 : 4 - 5 * b ≠ 0 := by
      have : 0 < 4 - 5 * b := by linarith [hb.2]
      exact this.ne'
    have h5 : (4 / 5 - b) * ((5 * b - 1) / (4 - 5 * b)) = (5 * b - 1) / 5 := by
      rw [← mul_div_assoc, div_eq_iff h4]; ring
    rw [(hp b).2, (mid b hb).1, (mid b hb).2, mixCdf]
    linear_combination (4 / 9) * h5
  refine ⟨fun b => ?_, ?_, fun b => ?_, on⟩
  · rw [(hp b).1]
    rcases lt_trichotomy b (1 / 5) with h | rfl | h
    · rw [(low b h).1, (low b h).2]; simp
    · rw [tie.1, tie.2]; simp
    · rcases le_or_gt b (8 / 15) with h1 | h1
      · rw [(mid b ⟨h, h1⟩).1, (mid b ⟨h, h1⟩).2, mixCdf]
        have h4 : 0 < 4 - 5 * b := by linarith
        have e : 5 / 9 * (1 / 5 - b) * 1 + 4 / 9 * (1 / 2 - b) *
            (4 / 5 * ((5 * b - 1) / (4 - 5 * b))) =
              -((5 * b - 1) * (12 - 9 * b) / (45 * (4 - 5 * b))) := by
          field_simp
          ring
        rw [e, neg_nonpos]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · rw [(high b h1).1, (high b h1).2]; linarith
  · rw [(hp _).1, tie.1, tie.2]; norm_num
  · rcases lt_trichotomy b (1 / 5) with h | rfl | h
    · rw [(hp b).2, (low b h).1, (low b h).2]; norm_num
    · rw [(hp _).2, tie.1, tie.2]; norm_num
    · rcases le_or_gt b (8 / 15) with h1 | h1
      · rw [on b ⟨h, h1⟩]
      · rw [(hp b).2, (high b h1).1, (high b h1).2]; linarith

/-- **Problem 6.5** (Krishna, pp. 103-104): it is a symmetric equilibrium in mixed strategies that a
bidder with the signal `0` bids `E[V | X₁ = 0, X₂ = 0] = 1/5` and a bidder with the signal `1` draws
his bid from the distribution `G(b) = (4/5) (5b - 1) / (4 - 5b)` on `[1/5, 8/15]`. All pure and all
mixed deviations are allowed. The expected profits are `0` and `2/15`. -/
theorem problem_6_5 :
    IsMixedEq (fun _ => mixStrategy) ∧
      ∀ i, ∫ b, bidProfit (fun _ => mixStrategy) i 0 b ∂(mixStrategy 0) = 0 ∧
        ∫ b, bidProfit (fun _ => mixStrategy) i 1 b ∂(mixStrategy 1) = 2 / 15 := by
  obtain ⟨hP, -, -, -, -, hs⟩ := mixLaw_facts
  have i0 : ∀ i, ∫ b, bidProfit (fun _ => mixStrategy) i 0 b ∂(mixStrategy 0) = 0 := fun i => by
    rw [mixStrategy_zero, integral_dirac]; exact (mixStrategy_profit i).2.1
  have e1 : ∀ i, ∀ᵐ b ∂mixLaw, bidProfit (fun _ => mixStrategy) i 1 b = 2 / 15 := fun i =>
    hs.mono fun b hb => (mixStrategy_profit i).2.2.2 b hb
  have i1 : ∀ i, ∫ b, bidProfit (fun _ => mixStrategy) i 1 b ∂(mixStrategy 1) = 2 / 15 :=
    fun i => by rw [mixStrategy_one, integral_congr_ae (e1 i)]; simp
  have up : ∀ (g : ℝ → ℝ) (C : ℝ), (∀ b, g b ≤ C) → ∀ τ : Measure ℝ, IsProbabilityMeasure τ →
      Integrable g τ → ∫ b, g b ∂τ ≤ C := fun g C h τ hτ hi => by
    refine (integral_mono hi (integrable_const C) h).trans ?_
    simp
  refine ⟨fun i x => ?_, fun i => ⟨i0 i, i1 i⟩⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x with rfl | rfl
  · refine ⟨?_, ?_, fun τ hτ hi => ?_⟩
    · simp only [mixStrategy_zero]; infer_instance
    · simp only [mixStrategy_zero]
      exact integrable_dirac (by simp)
    · change _ ≤ ∫ b, bidProfit (fun _ => mixStrategy) i 0 b ∂(mixStrategy 0)
      rw [i0]; exact up _ _ (mixStrategy_profit i).1 τ hτ hi
  · refine ⟨?_, ?_, fun τ hτ hi => ?_⟩
    · simp only [mixStrategy_one]; exact hP
    · change Integrable _ (mixStrategy 1)
      rw [mixStrategy_one]
      exact (integrable_const (2 / 15 : ℝ)).congr ((e1 i).mono fun b hb => hb.symm)
    · change _ ≤ ∫ b, bidProfit (fun _ => mixStrategy) i 1 b ∂(mixStrategy 1)
      rw [i1]; exact up _ _ (mixStrategy_profit i).2.2.1 τ hτ hi

/-- **No equilibrium in pure strategies** (Krishna, p. 104, the remark that "the equilibrium is in
mixed strategies"): whatever the bids `β 0` and `β 1` of the two signals, both bidders following `β`
is not an equilibrium. -/
theorem problem_6_5_no_pure (β : Fin 2 → ℝ) :
    ¬ IsMixedEq fun _ x => Measure.dirac (β x) := fun h => by
  have hp := bidProfit_eq (fun _ x => Measure.dirac (β x)) 0
  simp only [winChance_dirac] at hp
  have hdev : ∀ x b, bidProfit (fun _ x => Measure.dirac (β x)) 0 x b ≤
      bidProfit (fun _ x => Measure.dirac (β x)) 0 x (β x) := fun x b => by
    have := (h 0 x).2.2 (Measure.dirac b) inferInstance (integrable_dirac (by simp))
    simpa only [integral_dirac] using this
  have h0 := fun b => hdev 0 b
  have h1 := fun b => hdev 1 b
  simp only [hp] at h0 h1
  set c := β 0
  set d := β 1
  have n0 := h0 (-1)
  have n1 := h1 (-1)
  simp only [winShare_of_neg (show (-1 : ℝ) < 0 by norm_num), mul_zero, add_zero] at n0 n1
  have hc : c < 1 / 2 := by
    by_contra hc
    push Not at hc
    rw [winShare_self (by linarith)] at n0
    have := (winShare_mem c d).1
    nlinarith
  have hd : d < 4 / 5 := by
    by_contra hd
    push Not at hd
    rw [winShare_self (by linarith), winShare_of_lt (by linarith) (by linarith)] at n1
    linarith
  have hd0 : 0 ≤ d := by
    by_contra hd0
    push Not at hd0
    have h2 := h1 ((max c 0 + 1 / 2) / 2)
    have m1 := le_max_left c 0
    have m2 := le_max_right c 0
    have m3 : max c 0 < 1 / 2 := max_lt hc (by norm_num)
    rw [winShare_of_neg hd0, winShare_of_neg hd0, winShare_of_lt (by linarith) (by linarith),
      winShare_of_lt (by linarith) (by linarith)] at h2
    linarith
  rcases lt_trichotomy c d with hcd | hcd | hcd
  · have h2 := h1 (d + (4 / 5 - d) / 4)
    rw [winShare_self hd0, winShare_of_lt hd0 hcd, winShare_of_lt (by linarith) (by linarith),
      winShare_of_lt (by linarith) (by linarith)] at h2
    linarith
  · have h2 := h1 (d + (4 / 5 - d) / 4)
    rw [hcd, winShare_self hd0, winShare_of_lt (by linarith) (by linarith)] at h2
    linarith
  · set ε := min ((4 / 5 - d) / 4) ((c - d) / 2)
    have e0 : 0 < ε := lt_min (by linarith) (by linarith)
    have e1 : ε ≤ (4 / 5 - d) / 4 := min_le_left _ _
    have e2 : ε ≤ (c - d) / 2 := min_le_right _ _
    have h2 := h1 (d + ε)
    rw [winShare_self hd0, winShare_of_gt hcd, winShare_of_gt (by linarith),
      winShare_of_lt (by linarith) (by linarith)] at h2
    linarith

end Krishna.InterdependentValues
