/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.ProblemOffers

/-!
# Two agents with values uniform on the unit interval

Tools for the Problems 5.3 and 5.4 of Krishna, *Auction Theory* (p. 81).

* `pick b i`: the probability that agent `i` is chosen if the higher of two numbers is chosen and a
  tie is broken with equal chances. In contrast to `winProb` somebody is chosen at all real bids.
* `uniformPair`: the environment. `integral_pick`: expected payoffs as functions of the report, for
  payoffs that are linear in the other agent's value.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The higher of two bids is chosen; a tie is broken with equal chances. -/
noncomputable def pick (b : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if b i.rev < b i then 1 else if b i < b i.rev then 0 else 1 / 2

theorem pick_mem (b : Fin 2 → ℝ) (i : Fin 2) : pick b i ∈ Set.Icc 0 1 := by
  unfold pick
  split_ifs <;> constructor <;> norm_num

theorem pick_rev (b : Fin 2 → ℝ) (i : Fin 2) : pick b i.rev = 1 - pick b i := by
  unfold pick
  rw [Fin.rev_rev]
  split_ifs with h1 h2 h2 <;> first | exact absurd h1 (not_lt.2 h2.le) | norm_num

/-- Choosing the higher number maximises the sum. -/
theorem pick_mul_sub (b : Fin 2 → ℝ) (i : Fin 2) :
    pick b i * (b i - b i.rev) = max (b i - b i.rev) 0 := by
  unfold pick
  split_ifs with h1 h2
  · rw [one_mul, max_eq_left (by linarith)]
  · rw [zero_mul, max_eq_right (by linarith)]
  · rw [le_antisymm (not_lt.1 h1) (not_lt.1 h2)]; simp

theorem pick_mul_max (b : Fin 2 → ℝ) (i : Fin 2) :
    pick b i * b i + (1 - pick b i) * b i.rev = max (b i) (b i.rev) := by
  have h := pick_mul_sub b i
  rcases max_cases (b i) (b i.rev) with h1 | h1 <;>
    rcases max_cases (b i - b i.rev) 0 with h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Strategies that are a positive multiple of the value do not change who is chosen. -/
theorem pick_scale {κ : ℝ} (hκ : 0 < κ) (b : Fin 2 → ℝ) (i : Fin 2) :
    pick (fun j => κ * b j) i = pick b i := by
  simp only [pick, mul_lt_mul_iff_right₀ hκ]

theorem measurable_pick (i : Fin 2) : Measurable fun b : Fin 2 → ℝ => pick b i :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
    measurable_const (Measurable.ite
      (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
      measurable_const measurable_const)

theorem sum_two (i : Fin 2) (g : Fin 2 → ℝ) : ∑ j, g j = g i + g i.rev := by
  fin_cases i
  · exact Fin.sum_univ_two g
  · exact (Fin.sum_univ_two g).trans (add_comm _ _)

theorem erase_two (i : Fin 2) : (Finset.univ.erase i : Finset (Fin 2)) = {i.rev} := by
  revert i; decide

/-- Two agents whose values are independent and uniform on `[0, 1]`. -/
noncomputable def uniformPair : Env (Fin 2) := Env.ofDists fun _ => unif

theorem uniformPair_mem {i : Fin 2} {x : ℝ} : x ∈ uniformPair.X i ↔ x ∈ Set.Icc 0 1 :=
  uniformDist_mem_closedSupport one_pos

theorem uniformPair_lo (i : Fin 2) : uniformPair.lo i = 0 := rfl

theorem uniformPair_finiteMeans : uniformPair.FiniteMeans := fun _ => uniformDist_integrable one_pos

/-- An expectation of a function of one agent's value. -/
theorem integral_uniformPair (i : Fin 2) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g unif.law) :
    ∫ y : Fin 2 → ℝ, g (y i) ∂uniformPair.prior = ∫ t in (0 : ℝ)..1, g t := by
  have := uniformPair.prob
  have h : ∫ y : Fin 2 → ℝ, g (y i) ∂uniformPair.prior = ∫ t, g t ∂unif.law :=
    integral_comp_eval (μ := uniformPair.μ) (i := i) hg
  rw [h, integral_uniform, div_one]

/-- The integral of a function that is linear on both sides of `w`. -/
theorem integral_two_pieces {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (a b c d : ℝ) :
    ∫ t in (0 : ℝ)..1, (if t < w then a + b * t else c + d * t) =
      a * w + b * w ^ 2 / 2 + c * (1 - w) + d * (1 - w ^ 2) / 2 := by
  have hlin : ∀ s t a b : ℝ, ∫ z in s..t, (a + b * z) = a * (t - s) + b * (t ^ 2 - s ^ 2) / 2 :=
    fun s t a b => by
      have h := integral_quadratic 0 b a s t
      have h2 : (fun z : ℝ => 0 * z ^ 2 + b * z + a) = fun z => a + b * z := by funext z; ring
      rw [h2] at h
      rw [h]; ring
  have h1 : ∫ t in (0 : ℝ)..w, (if t < w then a + b * t else c + d * t) =
      ∫ t in (0 : ℝ)..w, (a + b * t) := by
    rw [intervalIntegral.integral_of_le hw.1, intervalIntegral.integral_of_le hw.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      simp only [ht.2, ↓reduceIte]
  have h2 : ∫ t in w..1, (if t < w then a + b * t else c + d * t) = ∫ t in w..1, (c + d * t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hw.2] at ht
      simp only [not_lt.2 ht.1, ↓reduceIte]
  have hi : ∀ s t : ℝ, IntervalIntegrable (fun t => if t < w then a + b * t else c + d * t)
      volume s t := fun s t => by
    have h3 : (fun t => if t < w then a + b * t else c + d * t) =
        fun t => (Set.Iio w).indicator (fun t => (a + b * t) - (c + d * t)) t + (c + d * t) := by
      funext t; by_cases ht : t < w <;> simp [ht]
    have hc1 : Continuous fun t : ℝ => (a + b * t) - (c + d * t) := by fun_prop
    have hc2 : Continuous fun t : ℝ => c + d * t := by fun_prop
    rw [h3]
    refine IntervalIntegrable.add ?_ (hc2.intervalIntegrable s t)
    rw [intervalIntegrable_iff]
    exact ((hc1.intervalIntegrable s t).def').indicator measurableSet_Iio
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 w) (hi w 1), h1, h2, hlin, hlin]
  ring

/-- The expected payoff from the report `z`, if it is `a + b X_j` when agent `i` is chosen and
`c + d X_j` when he is not. The number `w` is `z` moved to the interval `[0, 1]`; a report outside
the interval has the same chances as an end point. -/
theorem integral_pick (i : Fin 2) {z w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < z ↔ t < w) (a b c d : ℝ) :
    Integrable (fun y : Fin 2 → ℝ => pick (Function.update y i z) i * (a + b * y i.rev) +
        (1 - pick (Function.update y i z) i) * (c + d * y i.rev)) uniformPair.prior ∧
      ∫ y, (pick (Function.update y i z) i * (a + b * y i.rev) +
          (1 - pick (Function.update y i z) i) * (c + d * y i.rev)) ∂uniformPair.prior =
        a * w + b * w ^ 2 / 2 + c * (1 - w) + d * (1 - w ^ 2) / 2 := by
  have := uniformPair.prob
  have := uniformPair.isProbabilityMeasure_prior
  have hna := unif.noAtoms_law
  have hae : ∀ᵐ y ∂uniformPair.prior, y i.rev ∈ Set.Ioo (0 : ℝ) 1 ∧ y i.rev ≠ z := by
    refine uniformPair.ae_prior (i := i.rev) (p := fun t => t ∈ Set.Ioo (0 : ℝ) 1 ∧ t ≠ z) ?_
    have h1 : ∀ᵐ t ∂unif.law, t ∈ Set.Ioo (0 : ℝ) 1 := by
      have h := unif.ae_mem_openSupport
      rwa [ValueDist.uniformDist_ω, openSupport_coe] at h
    exact h1.and (measure_eq_zero_iff_ae_notMem.1 (measure_singleton z : unif.law {z} = 0))
  have hpick : ∀ y : Fin 2 → ℝ, pick (Function.update y i z) i =
      if y i.rev < z then 1 else if z < y i.rev then 0 else 1 / 2 := fun y => by
    simp only [pick, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
  have heq : (fun y : Fin 2 → ℝ => pick (Function.update y i z) i * (a + b * y i.rev) +
      (1 - pick (Function.update y i z) i) * (c + d * y i.rev)) =ᵐ[uniformPair.prior]
        fun y => if y i.rev < w then a + b * y i.rev else c + d * y i.rev := by
    filter_upwards [hae] with y hy
    rw [hpick]
    by_cases h : y i.rev < z
    · simp only [h, (hzw _ hy.1).1 h, ↓reduceIte]; ring
    · have h2 : ¬ y i.rev < w := fun h' => h ((hzw _ hy.1).2 h')
      simp only [h, h2, lt_of_le_of_ne (not_lt.1 h) (Ne.symm hy.2), ↓reduceIte]; ring
  have hgm : Measurable fun t : ℝ => if t < w then a + b * t else c + d * t :=
    Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  refine ⟨?_, ?_⟩
  · refine (Integrable.of_bound (C := (|a| + |b|) + (|c| + |d|))
      (hgm.comp (measurable_pi_apply i.rev)).aestronglyMeasurable ?_).congr heq.symm
    filter_upwards [hae] with y hy
    have h1 : |y i.rev| ≤ 1 := abs_le.2 ⟨by linarith [hy.1.1], hy.1.2.le⟩
    have h2 : ∀ p q : ℝ, |p + q * y i.rev| ≤ |p| + |q| := fun p q => by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg q) h1
    change |if y i.rev < w then a + b * y i.rev else c + d * y i.rev| ≤ _
    split_ifs
    · linarith [h2 a b, abs_nonneg c, abs_nonneg d]
    · linarith [h2 c d, abs_nonneg a, abs_nonneg b]
  · rw [integral_congr_ae heq, integral_uniformPair i.rev hgm.aestronglyMeasurable,
      integral_two_pieces hw]

/-- Every report can be moved to the unit interval without changing the chances. -/
theorem exists_clamp (z : ℝ) : ∃ w ∈ Set.Icc (0 : ℝ) 1,
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t < z ↔ t < w) ∧ (0 ≤ z → w ≤ z) ∧ (z < 0 → w = 0) := by
  rcases lt_or_ge z 0 with h | h
  · refine ⟨0, by simp, fun t ht => ⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_, fun _ => rfl⟩
    · linarith [ht.1]
    · linarith [ht.1]
    · linarith
  · rcases le_total z 1 with h' | h'
    · exact ⟨z, ⟨h, h'⟩, fun t _ => Iff.rfl, fun _ => le_rfl, fun h2 => by linarith⟩
    · refine ⟨1, by simp, fun t ht => ⟨fun _ => ht.2, fun _ => ht.2.trans_le h'⟩, fun _ => h',
        fun h2 => by linarith⟩

/-- The version of `integral_pick` in terms of the bids, when the other agent bids `κ X_j`. -/
theorem pick_bid {κ : ℝ} (hκ : 0 < κ) (y : Fin 2 → ℝ) (i : Fin 2) (b : ℝ) :
    pick (Function.update (fun j => κ * y j) i b) i = pick (Function.update y i (b / κ)) i := by
  rw [← pick_scale hκ (Function.update y i (b / κ)) i]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    field_simp
  · simp only [Function.update_of_ne h]

end Krishna.MechanismDesign
