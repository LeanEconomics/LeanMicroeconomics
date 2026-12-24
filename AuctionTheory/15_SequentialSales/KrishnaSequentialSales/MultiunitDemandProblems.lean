/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.TwoUnitDemand
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Problems 15.2 and 15.3

Krishna, *Auction Theory*, p. 225. Two objects are sold to two bidders in two sequential
second-price auctions; the values of a bidder are the larger one `X₁` and the smaller one `X₂` of
two uniform draws.

* `problem_15_2_a`: bidding `x₁/2` first and truthfully afterwards is a symmetric equilibrium;
  `problem_15_2_a_rival`: it is optimal for every value `y₁` of the other bidder.
* `problem_15_2_b`: `E[P₂ given P₁ = p] = 2p/(1 + 2p)`, which exceeds `p` almost surely.
* `problem_15_3_a`: bidding `x₂` first and truthfully afterwards is a symmetric equilibrium, for all
  distributions with finite mean; `problem_15_3_a_ex_post`: it is optimal for all values of the
  other bidder.
* `problem_15_3_b`: the price never falls, it rises almost surely, and
  `E[P₂ given P₁ = p] = (1 + 3p)/4`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist

variable {D : ValueDist}

/-! ### Problem 15.3 (a) -/

/-- Winning against `y₂ ≤ x₂` and losing against `y₂ ≥ x₂` is optimal for every pair `y`. -/
theorem problem_15_3_a_ex_post {x y : ℝ × ℝ} (hx : x.2 ≤ x.1) (hy : y.2 ≤ y.1) (p : TwoUnitPlan) :
    twoUnitProfit x p (truthfulSecond Prod.snd y) ≤
      twoUnitProfit x (truthfulSecond Prod.snd x) (truthfulSecond Prod.snd y) := by
  refine (twoUnitProfit_le _ x y p).trans ?_
  rw [twoUnitProfit_truthful]
  have hL : y.2 < x.2 → bestLose x y ≤ bestWin Prod.snd x y := fun h => by
    unfold bestLose bestWin
    exact max_le (by linarith [le_max_right (x.2 - y.1) 0])
      (by linarith [le_max_right (x.2 - y.1) 0])
  have hW : x.2 ≤ y.2 → bestWin Prod.snd x y ≤ bestLose x y := fun h => by
    unfold bestLose bestWin
    rw [max_eq_right (show x.2 - y.1 ≤ 0 by linarith), add_zero]
    exact le_max_left _ _
  have hE : x.2 = y.2 → bestLose x y = bestWin Prod.snd x y := fun h => by
    unfold bestLose bestWin
    rw [max_eq_right (show x.2 - y.1 ≤ 0 by linarith), max_eq_left (by linarith), add_zero]
  unfold bestProfit
  rcases lt_trichotomy y.2 x.2 with h | h | h
  · have := hL h
    rw [ite_eq_left h]
    split_ifs <;> linarith
  · have := hE h.symm
    split_ifs <;> linarith
  · have := hW h.le
    rw [ite_eq_right h.not_gt, ite_eq_right h.ne]
    split_ifs <;> linarith

theorem integrable_fst_typeLaw (hD : Integrable (fun x => x) D.law) :
    Integrable Prod.fst (typeLaw D) ∧ Integrable Prod.snd (typeLaw D) := by
  have := D.isProbabilityMeasure_law
  have h1 : Integrable (fun z : ℝ × ℝ => z.1) (D.law.prod D.law) := hD.comp_fst D.law
  have h2 : Integrable (fun z : ℝ × ℝ => z.2) (D.law.prod D.law) := hD.comp_snd D.law
  constructor
  · rw [typeLaw, integrable_map_measure measurable_fst.aestronglyMeasurable
      measurable_drawType.aemeasurable]
    exact h1.sup h2
  · rw [typeLaw, integrable_map_measure measurable_snd.aestronglyMeasurable
      measurable_drawType.aemeasurable]
    exact h1.inf h2

/-- **Problem 15.3 (a)** (Krishna, p. 225). In the sequential second-price auctions with two bidders
who want two units, bidding `β₁(x₁, x₂) = x₂` in the first auction and the marginal value in the
second one is a symmetric equilibrium. This holds for every distribution with a finite mean. -/
theorem problem_15_3_a (hD : Integrable (fun x => x) D.law) :
    IsTwoUnitEq D (truthfulSecond Prod.snd) := by
  have hi := (integrable_fst_typeLaw hD).2
  refine isTwoUnitEq_of_first measurable_snd hi (fun x h1 h2 h21 => ?_) fun x h1 h2 h21 c => ?_
  · refine integral_nonneg fun y => ?_
    unfold bestProfit bestWin bestLose
    have a1 := le_max_right (x.2 - y.1) 0
    have a2 := le_max_right (x.1 - y.2) 0
    split_ifs with h h'
    · change 0 ≤ x.1 - y.2 + _; linarith
    · change 0 ≤ (x.1 - y.2 + _ + _) / 2; linarith
    · exact a2
  · refine integral_mono_ae (integrable_bestProfit measurable_snd h1.1 h2.1 c hi)
      (integrable_bestProfit measurable_snd h1.1 h2.1 _ hi) ?_
    filter_upwards [ae_typeLaw D] with y hy
    have h := problem_15_3_a_ex_post h21 hy.1.le
      ⟨c, fun _ => x.2, fun _ => x.1⟩
    rw [twoUnitProfit_truthful] at h
    refine le_trans (le_of_eq ?_) h
    unfold bestProfit twoUnitProfit profitWin profitLose bestWin bestLose
    simp only [truthfulSecond, secondStage_truthful]

/-! ### Uniform draws -/

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev unitDist : ValueDist := uniformDist 1 one_pos

theorem unit_integrable : Integrable (fun x => x) unitDist.law := by
  have := unitDist.isProbabilityMeasure_law
  refine Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable ?_
  filter_upwards [unitDist.ae_mem_openSupport] with x hx
  rw [uniformDist_ω, openSupport_coe] at hx
  rw [Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

theorem unit_law : unitDist.law = volume.restrict (Set.Ioo 0 1) := by
  have : unitDist.law = (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [ValueDist.law, ← withDensity_indicator_one measurableSet_Ioo]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, uniformDist_f one_pos hx]
      simp
    · simp only [Set.indicator_of_notMem hx]
      have h0 : unitDist.f x = 0 := by
        change (openSupport ((1 : ℝ) : EReal)).indicator (fun _ => 1 / (1 : ℝ)) x = 0
        rw [openSupport_coe, Set.indicator_of_notMem hx]
      rw [h0]; simp
  exact this

theorem unit_ae : ∀ᵐ x ∂unitDist.law, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unit_law]; exact ae_restrict_mem measurableSet_Ioo

theorem unit_integral_Iio (g : ℝ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ u in Set.Iio t, g u ∂unitDist.law = ∫ u in (0 : ℝ)..t, g u := by
  rw [unit_law, Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le h0,
    integral_Ioc_eq_integral_Ioo]
  congr 2
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩

theorem unit_integral_Ioi (g : ℝ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ u in Set.Ioi t, g u ∂unitDist.law = ∫ u in t..1, g u := by
  rw [unit_law, Measure.restrict_restrict measurableSet_Ioi, intervalIntegral.integral_of_le h1,
    integral_Ioc_eq_integral_Ioo]
  congr 2
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.trans_lt h.1, h.2⟩⟩

/-! ### Problem 15.2 (a) -/

/-- The first bid `x₁/2` of Problem 15.2. -/
noncomputable def halfBid (x : ℝ × ℝ) : ℝ := x.1 / 2

theorem measurable_halfBid : Measurable halfBid := measurable_fst.div_const 2

/-- The expected profit from losing the first auction to a bidder with the higher value `t`, times
`t`: his lower value is uniform on `[0, t]`. -/
theorem lose_integral {x₁ t : ℝ} (hx : 0 ≤ x₁) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Iio t, max (x₁ - u) 0 ∂unitDist.law =
      if t ≤ x₁ then t * (x₁ - t / 2) else x₁ ^ 2 / 2 := by
  rw [unit_integral_Iio _ ht.1.le ht.2.le]
  split_ifs with h
  · rw [intervalIntegral.integral_congr (g := fun u => x₁ - u) fun u hu => ?_,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    · simp only [smul_eq_mul]; ring
    · rw [Set.uIcc_of_le ht.1.le] at hu
      exact max_eq_left (by linarith [hu.2])
  · have h := not_le.1 h
    have hc : Continuous fun u : ℝ => max (x₁ - u) 0 :=
      (continuous_const.sub continuous_id).max continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x₁)
      (hc.intervalIntegrable x₁ t),
      intervalIntegral.integral_congr (g := fun u => x₁ - u) fun u hu => ?_,
      intervalIntegral.integral_congr (a := x₁) (b := t) (g := fun _ => (0 : ℝ)) fun u hu => ?_,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    · simp only [smul_eq_mul, intervalIntegral.integral_zero]; ring
    · rw [Set.uIcc_of_le h.le] at hu
      exact max_eq_right (by linarith [hu.1])
    · rw [Set.uIcc_of_le hx] at hu
      exact max_eq_left (by linarith [hu.2])

/-- The expected profit from the first bid `c`, given that the other bidder's higher value is
`t`, times `t`. -/
theorem half_integral {x : ℝ × ℝ} (hx : 0 ≤ x.1) (c : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Iio t, bestProfit halfBid x c (t, u) ∂unitDist.law =
      if t / 2 < c then t * (x.1 - t / 2 + max (x.2 - t) 0)
      else if c = t / 2 then (t * (x.1 - t / 2 + max (x.2 - t) 0) +
        if t ≤ x.1 then t * (x.1 - t / 2) else x.1 ^ 2 / 2) / 2
      else if t ≤ x.1 then t * (x.1 - t / 2) else x.1 ^ 2 / 2 := by
  have hconst : ∀ a : ℝ, ∫ _ in Set.Iio t, a ∂unitDist.law = t * a := fun a => by
    rw [unit_integral_Iio _ ht.1.le ht.2.le, intervalIntegral.integral_const]; simp
  have hc : Continuous fun u : ℝ => max (x.1 - u) 0 :=
    (continuous_const.sub continuous_id).max continuous_const
  have := unitDist.isProbabilityMeasure_law
  have hci : IntegrableOn (fun u : ℝ => max (x.1 - u) 0) (Set.Iio t) unitDist.law := by
    refine Integrable.integrableOn (Integrable.of_bound (C := x.1) hc.aestronglyMeasurable ?_)
    filter_upwards [unit_ae] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hu.1]) hx
  simp only [bestProfit, halfBid, bestWin, bestLose]
  by_cases h1 : t / 2 < c
  · simp only [h1, ↓reduceIte]
    exact hconst _
  · by_cases h2 : c = t / 2
    · simp only [h2, lt_irrefl, ↓reduceIte]
      rw [integral_div, integral_add (integrable_const _).integrableOn hci, hconst,
        lose_integral hx ht]
    · simp only [h1, h2, ↓reduceIte]
      exact lose_integral hx ht

/-- **Problem 15.2 (a)**, for every value of the other bidder: given his higher value `t`, the first
bid `x₁/2` is optimal. It wins if `t < x₁`; for `t > x₁` winning is worse than losing by
`(t - x₁)²/(2t)`. -/
theorem problem_15_2_a_rival {x : ℝ × ℝ} (hx2 : 0 ≤ x.2) (hx : x.2 ≤ x.1) (c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Iio t, bestProfit halfBid x c (t, u) ∂unitDist.law ≤
      ∫ u in Set.Iio t, bestProfit halfBid x (halfBid x) (t, u) ∂unitDist.law := by
  have hx1 := hx2.trans hx
  rw [half_integral hx1 c ht, half_integral hx1 _ ht]
  have ht0 := ht.1
  have hm := le_max_right (x.2 - t) 0
  rcases lt_trichotomy t x.1 with h | h | h
  · have h1 : t / 2 < halfBid x := by unfold halfBid; linarith
    have h2 : t * (x.1 - t / 2) ≤ t * (x.1 - t / 2 + max (x.2 - t) 0) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0.le
    simp only [h1, h.le, ↓reduceIte]
    split_ifs <;> linarith
  · have h1 : halfBid x = t / 2 := by unfold halfBid; rw [h]
    have h2 : max (x.2 - t) 0 = 0 := max_eq_right (by linarith)
    simp only [h1, h.le, h2, lt_irrefl, ↓reduceIte, add_zero]
    split_ifs <;> linarith
  · have h1 : ¬ t / 2 < halfBid x := by unfold halfBid; linarith
    have h1' : halfBid x ≠ t / 2 := by unfold halfBid; intro h'; linarith
    have h2 : max (x.2 - t) 0 = 0 := max_eq_right (by linarith)
    have h3 : t * (x.1 - t / 2) ≤ x.1 ^ 2 / 2 := by nlinarith [sq_nonneg (t - x.1)]
    simp only [h1, h1', h.not_ge, h2, ↓reduceIte, add_zero]
    split_ifs <;> linarith

/-- **Problem 15.2 (a)** (Krishna, pp. 224-225). Two bidders draw two values from the uniform
distribution on `[0, 1]`. In the sequential second-price auctions, bidding `β₁(x₁, x₂) = x₁/2` in
the first auction and, in the second one, `x₂` after winning and `x₁` after losing the first auction
is a symmetric equilibrium, against all plans. -/
theorem problem_15_2_a : IsTwoUnitEq unitDist (truthfulSecond halfBid) := by
  have hβi : Integrable halfBid (typeLaw unitDist) :=
    (integrable_fst_typeLaw unit_integrable).1.div_const 2
  refine isTwoUnitEq_of_first measurable_halfBid hβi (fun x h1 h2 h21 => ?_)
    fun x h1 h2 h21 c => ?_
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_typeLaw unitDist] with y hy
    have hy1 := hy.2.1.1
    have hx1 := h1.1
    unfold bestProfit bestWin bestLose halfBid
    have a1 := le_max_right (x.2 - y.1) 0
    have a2 := le_max_right (x.1 - y.2) 0
    split_ifs with h h'
    · change 0 ≤ x.1 - y.1 / 2 + _; linarith
    · change 0 ≤ (x.1 - y.1 / 2 + _ + _) / 2; linarith
    · exact a2
  · have i1 := integrable_bestProfit measurable_halfBid h1.1 h2.1 c hβi
    have i2 := integrable_bestProfit measurable_halfBid h1.1 h2.1 (halfBid x) hβi
    have := unitDist.isProbabilityMeasure_law
    have hfub : ∀ {G : ℝ × ℝ → ℝ}, Integrable G (typeLaw unitDist) →
        Integrable (fun t => ∫ u in Set.Iio t, G (t, u) ∂unitDist.law) unitDist.law :=
      fun {G} hG => by
        refine (integral_typeLaw hG).1.integral_prod_left.congr
          (Filter.Eventually.of_forall fun t => ?_)
        simp only
        rw [← integral_indicator measurableSet_Iio]
        rfl
    rw [integral_typeLaw_high i1, integral_typeLaw_high i2]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (hfub i1) (hfub i2) ?_) (by norm_num)
    filter_upwards [unit_ae] with t ht
    exact problem_15_2_a_rival h2.1 h21 c ht

/-! ### The prices -/

theorem typeLaw_ne (a : ℝ) : ∀ᵐ x ∂(typeLaw D), x.1 ≠ a ∧ x.2 ≠ a := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 ≠ a ∧ x.2 ≠ a} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hne := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) a)
  rw [typeLaw, ae_map_iff measurable_drawType.aemeasurable hm]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := D.law) (ν := D.law)).ae hne,
    (Measure.quasiMeasurePreserving_snd (μ := D.law) (ν := D.law)).ae hne] with z h1 h2
  have h1' : z.1 ≠ a := h1
  have h2' : z.2 ≠ a := h2
  simp only [drawType]
  constructor
  · rcases max_choice z.1 z.2 with h | h <;> rw [h] <;> assumption
  · rcases min_choice z.1 z.2 with h | h <;> rw [h] <;> assumption

/-- With probability one the higher values of the two bidders are different, and also the lower
ones. -/
theorem pairLaw_ne (D : ValueDist) :
    (∀ᵐ v ∂(pairLaw D), v.1.1 ≠ v.2.1) ∧ ∀ᵐ v ∂(pairLaw D), v.1.2 ≠ v.2.2 := by
  have := isProbabilityMeasure_typeLaw D
  constructor
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).compl).2 (Filter.Eventually.of_forall fun x => ?_)
    filter_upwards [typeLaw_ne (D := D) x.1] with y hy using hy.1.symm
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)).compl).2 (Filter.Eventually.of_forall fun x => ?_)
    filter_upwards [typeLaw_ne (D := D) x.2] with y hy using hy.2.symm

/-- Almost surely the values of both bidders are in the support and ordered. -/
theorem ae_pairLaw (D : ValueDist) : ∀ᵐ v ∂(pairLaw D),
    (v.1.2 < v.1.1 ∧ v.1.1 ∈ openSupport D.ω ∧ v.1.2 ∈ openSupport D.ω) ∧
      v.2.2 < v.2.1 ∧ v.2.1 ∈ openSupport D.ω ∧ v.2.2 ∈ openSupport D.ω := by
  have := isProbabilityMeasure_typeLaw D
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := typeLaw D)
    (ν := typeLaw D)).ae (ae_typeLaw D),
    (Measure.quasiMeasurePreserving_snd (μ := typeLaw D)
    (ν := typeLaw D)).ae (ae_typeLaw D)] with v h1 h2
  exact ⟨h1, h2⟩

theorem unit_openSupport {x : ℝ} : x ∈ openSupport unitDist.ω ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uniformDist_ω, openSupport_coe]

/-- The second price is between `0` and `1` for uniform values. -/
theorem integrable_secondPrice {β : ℝ × ℝ → ℝ} (hβ : Measurable β) :
    Integrable (secondPriceOf β) (pairLaw unitDist) := by
  have := isProbabilityMeasure_typeLaw unitDist
  refine Integrable.of_bound (C := 1) (measurable_secondPriceOf hβ).aestronglyMeasurable ?_
  filter_upwards [ae_pairLaw unitDist] with v ⟨⟨_, h1, h2⟩, _, h3, h4⟩
  rw [unit_openSupport] at h1 h2 h3 h4
  have a1 : min v.1.2 v.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min h2.1.le h3.1.le, (min_le_left _ _).trans h2.2.le⟩
  have a2 : min v.2.2 v.1.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min h4.1.le h1.1.le, (min_le_left _ _).trans h4.2.le⟩
  unfold secondPriceOf
  rw [Real.norm_eq_abs, abs_le]
  split_ifs
  · exact ⟨by linarith [a1.1], a1.2⟩
  · exact ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  · exact ⟨by linarith [a2.1], a2.2⟩

/-- In Problem 15.2, given that the loser of the first auction has the higher value `t`: the
probability of the event, and the expectation of the second price on it. -/
theorem half_prices {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (typeLaw unitDist).real {x | t / 2 < halfBid x} = 1 - t ^ 2 ∧
    ∫ x, {x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => min x.2 t) x ∂(typeLaw unitDist) =
      t * (1 - t) := by
  have := isProbabilityMeasure_typeLaw unitDist
  have hm : MeasurableSet {x : ℝ × ℝ | t / 2 < halfBid x} :=
    measurableSet_lt measurable_const measurable_halfBid
  have hmem : ∀ s u : ℝ, (s, u) ∈ {x : ℝ × ℝ | t / 2 < halfBid x} ↔ s ∈ Set.Ioi t := fun s u => by
    simp only [halfBid, Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hgen : ∀ (g : ℝ → ℝ) (P : ℝ → ℝ), Integrable
      ({x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => g x.2)) (typeLaw unitDist) →
      (∀ s ∈ Set.Ioo t 1, ∫ u in (0 : ℝ)..s, g u = P s) →
      ∫ x, {x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => g x.2) x ∂(typeLaw unitDist) =
        2 * ∫ s in t..1, P s := by
    intro g P hi hP
    rw [integral_typeLaw_high hi]
    congr 1
    have h1 : ∀ᵐ s ∂unitDist.law, ∫ u in Set.Iio s,
        {x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => g x.2) (s, u) ∂unitDist.law =
          (Set.Ioi t).indicator P s := by
      filter_upwards [unit_ae] with s hs
      by_cases h : s ∈ Set.Ioi t
      · simp only [Set.indicator_of_mem ((hmem s _).2 h)]
        rw [Set.indicator_of_mem h, unit_integral_Iio _ hs.1.le hs.2.le]
        exact hP s ⟨h, hs.2⟩
      · simp only [Set.indicator_of_notMem fun h' => h ((hmem s _).1 h')]
        rw [Set.indicator_of_notMem h, integral_zero]
    rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi,
      unit_integral_Ioi _ ht.1.le ht.2.le]
  have hid : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => x) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_id
  constructor
  · have h := hgen (fun _ => 1) (fun s => s) ((integrable_const (1 : ℝ)).indicator hm)
      fun s _ => by rw [intervalIntegral.integral_const]; simp
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, integral_id] at h
    rw [h]; ring
  · have hc : Continuous fun u : ℝ => min u t := continuous_id.min continuous_const
    have hi : Integrable ({x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => min x.2 t))
        (typeLaw unitDist) := by
      refine Integrable.indicator ?_ hm
      refine Integrable.of_bound (C := 1)
        (measurable_snd.min measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_typeLaw unitDist] with x ⟨_, _, h2⟩
      rw [unit_openSupport] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h2.1.le ht.1.le)]
      exact (min_le_right _ _).trans ht.2.le
    rw [hgen (fun u => min u t) (fun s => t * s - t ^ 2 / 2) hi fun s hs => ?_]
    · rw [intervalIntegral.integral_sub ((hid _ _).const_mul t) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
        (hc.intervalIntegrable t s),
        intervalIntegral.integral_congr (g := fun u => u) fun u hu => ?_,
        intervalIntegral.integral_congr (a := t) (b := s) (g := fun _ => t) fun u hu => ?_,
        integral_id, intervalIntegral.integral_const]
      · simp only [smul_eq_mul]; ring
      · rw [Set.uIcc_of_le hs.1.le] at hu
        exact min_eq_right hu.1
      · rw [Set.uIcc_of_le ht.1.le] at hu
        exact min_eq_left hu.2

/-- **Problem 15.2 (b)** (Krishna, p. 225). In the equilibrium of part (a),
`E[P₂ given P₁] = 2P₁/(1 + 2P₁)`, and this is larger than `P₁` with probability one, since
`P₁ < 1/2`. In particular `(P₁, P₂)` is a submartingale, and the inequality is strict with positive
probability. -/
theorem problem_15_2_b :
    ((pairLaw unitDist)[secondPriceOf halfBid |
        MeasurableSpace.comap (firstPriceOf halfBid) inferInstance]
      =ᵐ[pairLaw unitDist] fun v => 2 * firstPriceOf halfBid v / (1 + 2 * firstPriceOf halfBid v)) ∧
    ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf halfBid v < (pairLaw unitDist)[secondPriceOf halfBid |
      MeasurableSpace.comap (firstPriceOf halfBid) inferInstance] v := by
  have := isProbabilityMeasure_typeLaw unitDist
  have hrange : ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf halfBid v ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [ae_pairLaw unitDist] with v ⟨⟨_, h1, _⟩, _, h3, _⟩
    rw [unit_openSupport] at h1 h3
    unfold firstPriceOf halfBid
    exact ⟨lt_min (by linarith [h1.1]) (by linarith [h3.1]),
      (min_le_left _ _).trans_lt (by linarith [h1.2])⟩
  have hhm : Measurable fun p : ℝ => 2 * p / (1 + 2 * p) :=
    (measurable_id.const_mul 2).div (measurable_const.add (measurable_id.const_mul 2))
  have hmain : (fun v => 2 * firstPriceOf halfBid v / (1 + 2 * firstPriceOf halfBid v))
      =ᵐ[pairLaw unitDist] (pairLaw unitDist)[secondPriceOf halfBid |
        MeasurableSpace.comap (firstPriceOf halfBid) inferInstance] := by
    refine condExp_secondPrice (h := fun p => 2 * p / (1 + 2 * p)) measurable_halfBid ?_ hhm
      (integrable_secondPrice measurable_halfBid) ?_ fun B hB => ?_
    · filter_upwards [(pairLaw_ne unitDist).1] with v hv h
      unfold halfBid at h
      exact hv (by linarith)
    · refine Integrable.of_bound (C := 1)
        (hhm.comp (measurable_firstPriceOf measurable_halfBid)).aestronglyMeasurable ?_
      filter_upwards [hrange] with v hv
      have h1 : 0 < 1 + 2 * firstPriceOf halfBid v := by linarith [hv.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hv.1]) h1.le),
        div_le_one h1]
      linarith
    · refine integral_congr_ae ?_
      filter_upwards [ae_typeLaw unitDist] with y ⟨_, hy, _⟩
      rw [unit_openSupport] at hy
      obtain ⟨h1, h2⟩ := half_prices hy
      have hh : halfBid y = y.1 / 2 := rfl
      have h3 : (1 : ℝ) + y.1 ≠ 0 := by linarith [hy.1]
      simp only [hh]
      rw [h1, h2, show 2 * (y.1 / 2) = y.1 by ring]
      congr 1
      field_simp
      ring
  refine ⟨hmain.symm, ?_⟩
  filter_upwards [hmain, hrange] with v hv hp
  rw [← hv, lt_div_iff₀ (by linarith [hp.1])]
  nlinarith [hp.1, hp.2]

/-! ### Problem 15.3 (b) -/

/-- **Problem 15.3 (b)** (Krishna, p. 225), first part, for all distributions: in the equilibrium of
part (a) the second price is almost surely higher than the first one. For all values it is at least
as high (`problem_15_3_b_le`). -/
theorem problem_15_3_b_lt (D : ValueDist) :
    ∀ᵐ v ∂(pairLaw D), firstPriceOf Prod.snd v < secondPriceOf Prod.snd v := by
  filter_upwards [ae_pairLaw D, (pairLaw_ne D).2] with v ⟨⟨h1, _⟩, h2, _⟩ hne
  unfold firstPriceOf secondPriceOf
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne, min_eq_left h.le]
    exact lt_min h h1
  · rw [ite_eq_left h, min_eq_right h.le]
    exact lt_min h h2

/-- **Problem 15.3 (b)**: the price never falls. -/
theorem problem_15_3_b_le {v : (ℝ × ℝ) × (ℝ × ℝ)} (h1 : v.1.2 ≤ v.1.1) (h2 : v.2.2 ≤ v.2.1) :
    firstPriceOf Prod.snd v ≤ secondPriceOf Prod.snd v := by
  unfold firstPriceOf secondPriceOf
  rcases lt_trichotomy v.1.2 v.2.2 with h | h | h
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne, min_eq_left h.le]
    exact le_min h.le h1
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_left h, h, min_self]
    have a1 := le_min le_rfl h2
    have a2 : v.2.2 ≤ min v.2.2 v.1.1 := le_min le_rfl (h ▸ h1)
    linarith
  · rw [ite_eq_left h, min_eq_right h.le]
    exact le_min h.le h2

/-- In Problem 15.3, given that the loser of the first auction has the values `t ≥ u`: the
probability of the event, and the expectation of the second price on it. -/
theorem low_prices {t u : ℝ} (hu : 0 < u) (hut : u < t) (ht : t < 1) :
    (typeLaw unitDist).real {x | u < x.2} = (1 - u) ^ 2 ∧
    ∫ x, {x : ℝ × ℝ | u < x.2}.indicator (fun x => min x.2 t) x ∂(typeLaw unitDist) =
      t - t ^ 2 + t ^ 3 / 3 - u ^ 2 + 2 * u ^ 3 / 3 := by
  have := isProbabilityMeasure_typeLaw unitDist
  have hu1 := hut.trans ht
  have hm : MeasurableSet {x : ℝ × ℝ | u < x.2} := measurableSet_lt measurable_const measurable_snd
  have hgen : ∀ g : ℝ → ℝ, Integrable
      ({x : ℝ × ℝ | u < x.2}.indicator (fun x => g x.2)) (typeLaw unitDist) →
      ∫ x, {x : ℝ × ℝ | u < x.2}.indicator (fun x => g x.2) x ∂(typeLaw unitDist) =
        2 * ∫ s in u..1, (1 - s) * g s := by
    intro g hi
    rw [integral_typeLaw_low hi]
    congr 1
    have h1 : ∀ᵐ s ∂unitDist.law, ∫ r in Set.Ioi s,
        {x : ℝ × ℝ | u < x.2}.indicator (fun x => g x.2) (r, s) ∂unitDist.law =
          (Set.Ioi u).indicator (fun s => (1 - s) * g s) s := by
      filter_upwards [unit_ae] with s hs
      by_cases h : s ∈ Set.Ioi u
      · have h' : ∀ r : ℝ, (r, s) ∈ {x : ℝ × ℝ | u < x.2} := fun r => h
        simp only [Set.indicator_of_mem (h' _)]
        rw [Set.indicator_of_mem h, unit_integral_Ioi _ hs.1.le hs.2.le,
          intervalIntegral.integral_const, smul_eq_mul]
      · have h' : ∀ r : ℝ, (r, s) ∉ {x : ℝ × ℝ | u < x.2} := fun r => h
        simp only [Set.indicator_of_notMem (h' _)]
        rw [Set.indicator_of_notMem h, integral_zero]
    rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi,
      unit_integral_Ioi _ hu.le hu1.le]
  have hpoly : ∀ (a b c₀ c₁ c₂ : ℝ), ∫ s in a..b, (c₀ + c₁ * s + c₂ * s ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
    intro a b c₀ c₁ c₂
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
    ring
  constructor
  · have h := hgen (fun _ => 1) ((integrable_const (1 : ℝ)).indicator hm)
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_congr (g := fun s => 1 + (-1) * s + 0 * s ^ 2) fun s _ => by ring,
      hpoly] at h
    rw [h]; ring
  · have hi : Integrable ({x : ℝ × ℝ | u < x.2}.indicator (fun x => min x.2 t))
        (typeLaw unitDist) := by
      refine Integrable.indicator ?_ hm
      refine Integrable.of_bound (C := 1)
        (measurable_snd.min measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_typeLaw unitDist] with x ⟨_, _, h2⟩
      rw [unit_openSupport] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h2.1.le (hu.trans hut).le)]
      exact (min_le_right _ _).trans ht.le
    have hc : Continuous fun s : ℝ => (1 - s) * min s t :=
      (continuous_const.sub continuous_id).mul (continuous_id.min continuous_const)
    rw [hgen (fun s => min s t) hi, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable u t) (hc.intervalIntegrable t 1),
      intervalIntegral.integral_congr (g := fun s => 0 + 1 * s + (-1) * s ^ 2) fun s hs => ?_,
      intervalIntegral.integral_congr (a := t) (b := 1)
        (g := fun s => t + (-t) * s + 0 * s ^ 2) fun s hs => ?_, hpoly, hpoly]
    · ring
    · rw [Set.uIcc_of_le ht.le] at hs
      simp only [min_eq_right hs.1]; ring
    · rw [Set.uIcc_of_le hut.le] at hs
      simp only [min_eq_left hs.2]; ring

/-- **Problem 15.3 (b)** (Krishna, p. 225), second part: for uniform values
`E[P₂ given P₁] = (1 + 3P₁)/4`, which exceeds `P₁` with probability one; so the prices form a
submartingale here, too. -/
theorem problem_15_3_b :
    ((pairLaw unitDist)[secondPriceOf Prod.snd |
        MeasurableSpace.comap (firstPriceOf Prod.snd) inferInstance]
      =ᵐ[pairLaw unitDist] fun v => (1 + 3 * firstPriceOf Prod.snd v) / 4) ∧
    ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf Prod.snd v < (pairLaw unitDist)[secondPriceOf Prod.snd |
      MeasurableSpace.comap (firstPriceOf Prod.snd) inferInstance] v := by
  have := isProbabilityMeasure_typeLaw unitDist
  have := unitDist.isProbabilityMeasure_law
  have hrange : ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf Prod.snd v ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_pairLaw unitDist] with v ⟨⟨_, _, h1⟩, _, _, h3⟩
    rw [unit_openSupport] at h1 h3
    exact ⟨lt_min h1.1 h3.1, (min_le_left _ _).trans_lt h1.2⟩
  have hhm : Measurable fun p : ℝ => (1 + 3 * p) / 4 :=
    (measurable_const.add (measurable_id.const_mul 3)).div_const 4
  have hmain : (fun v => (1 + 3 * firstPriceOf Prod.snd v) / 4)
      =ᵐ[pairLaw unitDist] (pairLaw unitDist)[secondPriceOf Prod.snd |
        MeasurableSpace.comap (firstPriceOf Prod.snd) inferInstance] := by
    refine condExp_secondPrice (h := fun p => (1 + 3 * p) / 4) measurable_snd
      (pairLaw_ne unitDist).2 hhm (integrable_secondPrice measurable_snd) ?_ fun B hB => ?_
    · refine Integrable.of_bound (C := 1)
        (hhm.comp (measurable_firstPriceOf measurable_snd)).aestronglyMeasurable ?_
      filter_upwards [hrange] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    · set b : ℝ → ℝ := B.indicator fun _ => 1 with hb
      have hbm : Measurable b := measurable_const.indicator hB
      have hb1 : ∀ p, b p ∈ Set.Icc (0 : ℝ) 1 := fun p => by
        by_cases hp : p ∈ B <;> simp [hb, hp]
      set G₁ : ℝ × ℝ → ℝ := fun y => b y.2 *
        (y.1 - y.1 ^ 2 + y.1 ^ 3 / 3 - y.2 ^ 2 + 2 * y.2 ^ 3 / 3) with hG₁
      set G₂ : ℝ × ℝ → ℝ := fun y => b y.2 * ((1 + 3 * y.2) / 4 * (1 - y.2) ^ 2) with hG₂
      have e1 : (fun y : ℝ × ℝ => b y.2 * ∫ x, {x : ℝ × ℝ | y.2 < x.2}.indicator
          (fun x => min x.2 y.1) x ∂(typeLaw unitDist)) =ᵐ[typeLaw unitDist] G₁ := by
        filter_upwards [ae_typeLaw unitDist] with y ⟨hy, hy1, hy2⟩
        rw [unit_openSupport] at hy1 hy2
        simp only [hG₁]
        rw [(low_prices hy2.1 hy hy1.2).2]
      have e2 : (fun y : ℝ × ℝ => b y.2 * ((1 + 3 * y.2) / 4 *
          (typeLaw unitDist).real {x | y.2 < x.2})) =ᵐ[typeLaw unitDist] G₂ := by
        filter_upwards [ae_typeLaw unitDist] with y ⟨hy, hy1, hy2⟩
        rw [unit_openSupport] at hy1 hy2
        simp only [hG₂]
        rw [(low_prices hy2.1 hy hy1.2).1]
      have hbound : ∀ {G : ℝ × ℝ → ℝ}, Measurable G → (∀ y : ℝ × ℝ, y.1 ∈ Set.Ioo (0 : ℝ) 1 →
          y.2 ∈ Set.Ioo (0 : ℝ) 1 → |G y| ≤ 4) → Integrable G (typeLaw unitDist) := by
        intro G hG hGb
        refine Integrable.of_bound (C := 4) hG.aestronglyMeasurable ?_
        filter_upwards [ae_typeLaw unitDist] with y ⟨_, hy1, hy2⟩
        rw [unit_openSupport] at hy1 hy2
        exact hGb y hy1 hy2
      have i1 : Integrable G₁ (typeLaw unitDist) := by
        refine hbound ((hbm.comp measurable_snd).mul (by fun_prop)) fun y h1 h2 => ?_
        have hq := hb1 y.2
        have p1 := pow_le_one₀ (n := 2) h1.1.le h1.2.le
        have p2 := pow_le_one₀ (n := 3) h1.1.le h1.2.le
        have p3 := pow_le_one₀ (n := 2) h2.1.le h2.2.le
        have p4 := pow_le_one₀ (n := 3) h2.1.le h2.2.le
        have q1 := pow_nonneg h1.1.le 2
        have q2 := pow_nonneg h1.1.le 3
        have q3 := pow_nonneg h2.1.le 2
        have q4 := pow_nonneg h2.1.le 3
        simp only [hG₁]
        rw [abs_mul, abs_of_nonneg hq.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [h1.1, h1.2]
      have i2 : Integrable G₂ (typeLaw unitDist) := by
        refine hbound ((hbm.comp measurable_snd).mul (by fun_prop)) fun y h1 h2 => ?_
        have hq := hb1 y.2
        have p1 := pow_le_one₀ (n := 2) (show 0 ≤ 1 - y.2 by linarith [h2.2])
          (show 1 - y.2 ≤ 1 by linarith [h2.1])
        have q1 := sq_nonneg (1 - y.2)
        simp only [hG₂]
        rw [abs_mul, abs_of_nonneg hq.1, abs_mul, abs_of_nonneg q1,
          abs_of_nonneg (show 0 ≤ (1 + 3 * y.2) / 4 by linarith [h2.1])]
        have h3 : (1 + 3 * y.2) / 4 ≤ 1 := by linarith [h2.2]
        have h4 : (1 + 3 * y.2) / 4 * (1 - y.2) ^ 2 ≤ 1 := by nlinarith
        have h5 : 0 ≤ (1 + 3 * y.2) / 4 * (1 - y.2) ^ 2 :=
          mul_nonneg (by linarith [h2.1]) q1
        nlinarith [hq.1, hq.2]
      change ∫ y : ℝ × ℝ, b y.2 * ∫ x, {x : ℝ × ℝ | y.2 < x.2}.indicator
          (fun x => min x.2 y.1) x ∂(typeLaw unitDist) ∂(typeLaw unitDist) =
        ∫ y : ℝ × ℝ, b y.2 * ((1 + 3 * y.2) / 4 *
          (typeLaw unitDist).real {x | y.2 < x.2}) ∂(typeLaw unitDist)
      rw [integral_congr_ae e1, integral_congr_ae e2, integral_typeLaw_low i1,
        integral_typeLaw_low i2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [unit_ae] with u hu
      simp only [hG₁, hG₂]
      rw [unit_integral_Ioi _ hu.1.le hu.2.le, unit_integral_Ioi _ hu.1.le hu.2.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hp : ∫ t in u..1, (t - t ^ 2 + t ^ 3 / 3 - u ^ 2 + 2 * u ^ 3 / 3) =
          (1 + 3 * u) / 4 * (1 - u) ^ 3 := by
        rw [intervalIntegral.integral_congr (g := fun t => (t - t ^ 2 + (1 / 3) * t ^ 3) +
          (2 * u ^ 3 / 3 - u ^ 2)) fun t _ => by ring,
          intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
          integral_pow, integral_pow]
        norm_num
        ring
      rw [hp]; ring
  refine ⟨hmain.symm, ?_⟩
  filter_upwards [hmain, hrange] with v hv hp
  rw [← hv]
  linarith [hp.2]

end Krishna.SequentialSales
