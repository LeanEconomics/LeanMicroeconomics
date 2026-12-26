/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.FirstPriceAuction

/-!
# Auctions in which the winner pays a personal price

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.2 and 3.6, Problem (d).

In `thresholdMechanism p` buyer `i` gets the good if his report exceeds the price `p θ i`, which
depends on the reports of the others only, and then he pays this price. Telling the truth is
optimal whatever the others report (`thresholdMechanism_dominant`), and the mechanism is a feasible
auction in which the lowest types have utility zero (`thresholdMechanism_isFeasible`). It maximises
expected revenue if it follows the rule (3.7) (`thresholdMechanism_isRevenueOptimal`). The
second-price auction is the case in which `p θ i` is the highest report of the others; with prices
from the virtual valuations this gives an indirect implementation for asymmetric buyers.

`exists_mem_rectangle`: an event of probability one meets every open rectangle of types.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

/-- Buyer `i` gets the good at the price `p θ i` if his report is above it. -/
noncomputable def thresholdMechanism (p : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  q θ i := if p θ i < θ i then 1 else 0
  t θ i := if p θ i < θ i then p θ i else 0

/-- The conditions on the prices: the price of buyer `i` does not depend on his report, is bounded,
and is not below his lowest type; at most one buyer reports more than his price. -/
structure IsThreshold [DecidableEq ι] (D : ι → TypeDensity) (p : (ι → ℝ) → ι → ℝ) : Prop where
  measurable : ∀ i, Measurable fun θ => p θ i
  own : ∀ θ i z, p (Function.update θ i z) i = p θ i
  lowest_le : ∀ θ, IsProfile D θ → ∀ i, (D i).lo ≤ p θ i
  bounded : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |p θ i| ≤ B
  single : ∀ θ, IsProfile D θ → ∀ i j, i ≠ j → p θ i < θ i → ¬p θ j < θ j

variable [DecidableEq ι] {D : ι → TypeDensity} {p : (ι → ℝ) → ι → ℝ}

/-- The utility of value `x` from the report `z`. -/
theorem thresholdMechanism_utility (hp : IsThreshold D p) (θ : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (thresholdMechanism p).q (Function.update θ i z) i -
        (thresholdMechanism p).t (Function.update θ i z) i =
      if p θ i < z then x - p θ i else 0 := by
  simp only [thresholdMechanism, hp.own, Function.update_self]
  split_ifs <;> ring

/-- Whatever the others report, no report is better than the true value, whose utility is
`max (x - p, 0)`. -/
theorem thresholdMechanism_dominant (hp : IsThreshold D p) (θ : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (thresholdMechanism p).q (Function.update θ i z) i -
        (thresholdMechanism p).t (Function.update θ i z) i ≤
      x * (thresholdMechanism p).q (Function.update θ i x) i -
        (thresholdMechanism p).t (Function.update θ i x) i ∧
    0 ≤ x * (thresholdMechanism p).q (Function.update θ i x) i -
        (thresholdMechanism p).t (Function.update θ i x) i := by
  rw [thresholdMechanism_utility hp, thresholdMechanism_utility hp]
  constructor <;> split_ifs <;> linarith

variable [Fintype ι]

theorem thresholdMechanism_isAdmissible (hp : IsThreshold D p) :
    (thresholdMechanism p).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hs : ∀ i, MeasurableSet {θ : ι → ℝ | p θ i < θ i} := fun i =>
    measurableSet_lt (hp.measurable i) (measurable_pi_apply i)
  have hm : ∀ i, Measurable fun θ => (thresholdMechanism p).t θ i := fun i =>
    Measurable.ite (hs i) (hp.measurable i) measurable_const
  have hb : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |(thresholdMechanism p).t θ i| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hp.bounded i
    refine ⟨B, fun θ hθ => ?_⟩
    simp only [thresholdMechanism]
    split_ifs
    · exact hB θ hθ
    · rw [abs_zero]; exact (abs_nonneg _).trans (hB θ hθ)
  refine ⟨⟨fun i => Measurable.ite (hs i) measurable_const measurable_const, fun i =>
    ⟨1, fun θ _ => ?_⟩⟩, hm, fun i => ?_, fun i z hz => ?_⟩
  · simp only [thresholdMechanism]; split_ifs <;> simp
  · obtain ⟨B, hB⟩ := hb i
    exact Integrable.of_bound (hm i).aestronglyMeasurable B ((ae_isProfile D).mono hB)
  · obtain ⟨B, hB⟩ := hb i
    exact Integrable.of_bound ((hm i).comp ((measurable_replace i).comp
      measurable_prodMk_left)).aestronglyMeasurable B
      ((ae_isProfile_update D hz).mono fun y hy => hB _ hy)

/-- The mechanism is a feasible auction, and the lowest types have utility zero. -/
theorem thresholdMechanism_isFeasible (hp : IsThreshold D p) :
    IsFeasibleAuction D (thresholdMechanism p) ∧
      ∀ i, (thresholdMechanism p).U D i (D i).lo = 0 := by
  have hA := thresholdMechanism_isAdmissible hp
  have hU : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, (thresholdMechanism p).U D i x =
      (thresholdMechanism p).expectedUtility D i x x := fun i x hx =>
    (DirectMechanism.expectedUtility_eq hA x hx).symm
  have hi : ∀ i x, ∀ z ∈ Set.Icc (D i).lo (D i).hi, Integrable (fun y =>
      x * (thresholdMechanism p).q (Function.update y i z) i -
        (thresholdMechanism p).t (Function.update y i z) i) (prior D) := fun i x z hz =>
    ((hA.rule.integrable_interim hz).const_mul x).sub (hA.interim_t i z hz)
  refine ⟨⟨hA, fun θ hθ => ⟨fun i => ?_, ?_⟩, ?_, ?_⟩, fun i => ?_⟩
  · simp only [thresholdMechanism]; split_ifs <;> simp
  · change ∑ i, (if p θ i < θ i then (1 : ℝ) else 0) ≤ 1
    by_cases h : ∃ i, p θ i < θ i
    · obtain ⟨i, h1⟩ := h
      rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (hp.single θ hθ i j hj.symm h1))
        (by simp)]
      rw [ite_eq_left h1]
    · push Not at h
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (h i).not_gt]
      exact zero_le_one
  · refine (DirectMechanism.isIC_iff_equilibrium hA).2 fun i x hx z hz => ?_
    exact integral_mono (hi i x z hz) (hi i x x hx) fun y =>
      (thresholdMechanism_dominant hp y i x z).1
  · refine DirectMechanism.isIR_iff_forall.2 fun i x hx => ?_
    rw [hU i x hx]
    exact integral_nonneg fun y => (thresholdMechanism_dominant hp y i x x).2
  · rw [hU i _ (lo_mem _)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_isProfile D] with y hy
    exact (thresholdMechanism_utility hp y i _ _).trans
      (ite_eq_right (hp.lowest_le y hy i).not_gt)

/-- If the good goes to the buyer with the highest positive virtual valuation, the mechanism
maximises expected revenue. -/
theorem thresholdMechanism_isRevenueOptimal (hD : IsRegular D) (hp : IsThreshold D p)
    (hq : ∀ᵐ θ ∂prior D, (thresholdMechanism p).q θ = revenueRule D θ) :
    IsRevenueOptimal D (thresholdMechanism p) := by
  obtain ⟨hK, h0⟩ := thresholdMechanism_isFeasible hp
  refine (proposition_3_4_iff hD hK).2 ⟨hq, fun i x hx => ?_⟩
  rw [hK.payment_le i hx, h0 i, sub_zero]

omit [DecidableEq ι] in
/-- An event of probability one contains a point of every open rectangle of types. -/
theorem exists_mem_rectangle (D : ι → TypeDensity) {a b : ι → ℝ} (ha : ∀ i, (D i).lo ≤ a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ (D i).hi) {P : (ι → ℝ) → Prop}
    (hP : ∀ᵐ θ ∂prior D, P θ) : ∃ θ, (∀ i, θ i ∈ Set.Ioo (a i) (b i)) ∧ IsProfile D θ ∧ P θ := by
  have := fun j => (D j).isProbabilityMeasure
  by_contra hc
  push Not at hc
  have h1 : prior D (Set.univ.pi fun i => Set.Ioo (a i) (b i)) = 0 := by
    refine measure_mono_null (fun θ hθ => ?_) hP
    have h2 : ∀ i, θ i ∈ Set.Ioo (a i) (b i) := fun i => hθ i (Set.mem_univ i)
    exact hc θ h2 fun i => ⟨(ha i).trans (h2 i).1.le, (h2 i).2.le.trans (hb i)⟩
  rw [prior, Measure.pi_pi, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, _, h2⟩ := h1
  exact ((D i).measure_Ioo_pos (ha i) (hab i) (hb i)).ne' h2

end Borgers.BayesianExamples
