/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.LogitModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import StrzaleckiConsiderationDynamic.DecisionTrees

/-!
# Uniform shocks: Recursivity is specific to the extreme value distribution

Strzalecki, *Stochastic Choice Theory*, Section 12.5 (p. 162): Axiom 12.4 does not hold for all
i.i.d. models. The book gives no example. Here the shocks are uniform on `[0, 1]`, and in the last
period there are three payoffs `0`, `0` and `21/125`. The expected maximum of the menu with the two
payoffs zero is `2/3`, which is below the expected utility `21/125 + 1/2` of the third payoff; but
the third payoff is chosen from all three with a probability below one half.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def uniformLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_uniformLaw : IsProbabilityMeasure uniformLaw := by
  refine ⟨?_⟩
  rw [uniformLaw, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem nullSingletonClass_uniformLaw : NullSingletonClass uniformLaw :=
  inferInstanceAs (NullSingletonClass (volume.restrict _))

theorem integrable_uniformLaw : Integrable id uniformLaw :=
  (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)

theorem integral_uniformLaw (f : ℝ → ℝ) : ∫ t, f t ∂uniformLaw = ∫ t in (0 : ℝ)..1, f t := by
  rw [uniformLaw, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- The expected gain is `1/6` for two alternatives with the same utility. -/
theorem gain_uniform_zero : gain uniformLaw 0 = 1 / 6 := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      ∫ t, max (0 + (s - t)) 0 ∂uniformLaw = s ^ 2 / 2 := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hc : Continuous fun t : ℝ => max (0 + (s - t)) 0 := by fun_prop
    rw [integral_uniformLaw, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s 1)]
    have h2 : ∫ t in (0 : ℝ)..s, max (0 + (s - t)) 0 = ∫ t in (0 : ℝ)..s, (s - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs.1] at ht
      rw [max_eq_left (by linarith [ht.2]), zero_add]
    have h3 : ∫ t in s..1, max (0 + (s - t)) 0 = ∫ _ in s..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs.2] at ht
      rw [max_eq_right (by linarith [ht.1])]
    rw [h2, h3, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_sub
      (by simp) (by simp), intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [gain, integral_prod _ (integrable_gain integrable_uniformLaw 0), integral_uniformLaw,
    intervalIntegral.integral_congr h1, intervalIntegral.integral_div, integral_pow]
  norm_num

/-- For an advantage of at least one the shocks do not matter. -/
theorem gain_uniform_of_one_le {a : ℝ} (ha : 1 ≤ a) : gain uniformLaw a = a := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h1 : ∀ᵐ p ∂uniformLaw.prod uniformLaw, max (a + (p.1 - p.2)) 0 = a + (p.1 - p.2) := by
    have h2 : ∀ᵐ t ∂uniformLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
      Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4
    exact max_eq_left (by linarith [h3.1, h4.2])
  rw [gain, integral_congr_ae h1, integral_add (integrable_const a)
    (integrable_diff integrable_uniformLaw), integral_diff, integral_const, probReal_univ,
    one_smul, add_zero]

/-- A disadvantage of more than one cannot be made up by the shocks. -/
theorem diffProb_uniform_of_lt {t : ℝ} (ht : t < -1) : diffProb uniformLaw t = 0 := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h2 : ∀ᵐ t ∂uniformLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  refine (measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
    Measure.quasiMeasurePreserving_snd.ae h2] with p h3 h4 h5
  have h6 : p.2 - p.1 ≤ t := h5
  linarith [h3.2, h4.1]

theorem uniformLaw_real_Iic {t : ℝ} (ht : 0 ≤ t) : uniformLaw.real (Set.Iic t) = min t 1 := by
  rw [uniformLaw, measureReal_restrict_apply measurableSet_Iic]
  have h1 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [h1, Real.volume_real_Icc_of_le (le_min ht zero_le_one), sub_zero]

/-- The payoffs of the counterexample to Recursivity: `0`, `0` and `21/125` in the last period and
zero before. -/
noncomputable def recursivityPayoff (n : ℕ) (z : Fin 3) : ℝ :=
  if n = 0 ∧ z = 2 then 21 / 125 else 0

/-- **Recursivity does not hold for all i.i.d. models** (Strzalecki, p. 162): it fails for shocks
that are uniform on `[0, 1]`, the discount factor one, and three payoffs. -/
theorem claim_12_5_recursivity_not_iid :
    letI := isProbabilityMeasure_uniformLaw
    ∃ ρ : ∀ n, SCF (Node (Fin 3) n), IIDRep uniformLaw recursivityPayoff 1 ρ ∧
      ¬ Recursivity ρ := by
  classical
  have h0 := isProbabilityMeasure_uniformLaw
  have ha := nullSingletonClass_uniformLaw
  obtain ⟨ρ, hρ⟩ := exists_iidRep uniformLaw recursivityPayoff 1
  refine ⟨ρ, hρ, fun hr => ?_⟩
  let x : Node (Fin 3) 0 := (0 : Fin 3)
  let y : Node (Fin 3) 0 := (1 : Fin 3)
  let t : Node (Fin 3) 0 := (2 : Fin 3)
  have hxy : x ≠ y := show (0 : Fin 3) ≠ 1 by decide
  have hxt : x ≠ t := show (0 : Fin 3) ≠ 2 by decide
  have hyt : y ≠ t := show (1 : Fin 3) ≠ 2 by decide
  let A : Menu (Node (Fin 3) 0) := ⟨{x, y}, Finset.insert_nonempty _ _⟩
  let B : Menu (Node (Fin 3) 0) := ⟨{t}, Finset.singleton_nonempty _⟩
  let w := treeValue recursivityPayoff 1 fun n => iidShocks uniformLaw (Node (Fin 3) n)
  have hwx : w 0 x = 0 := by
    change recursivityPayoff 0 0 = 0
    simp [recursivityPayoff]
  have hwy : w 0 y = 0 := by
    change recursivityPayoff 0 1 = 0
    simp [recursivityPayoff]
  have hwt : w 0 t = 21 / 125 := by
    change recursivityPayoff 0 2 = 21 / 125
    simp [recursivityPayoff]
  have hne : act 0 A ≠ act 0 B := by
    intro he
    have h1 : x ∈ B.1 := by
      rw [← (act_injective he).2]
      exact Finset.mem_insert_self _ _
    exact hxt (Finset.mem_singleton.1 h1)
  have hlt : w 1 (act 0 A) < w 1 (act 0 B) := by
    simp only [w, treeValue_act, A, B]
    rw [surplus_single integrable_uniformLaw, surplus_pair integrable_uniformLaw _ hxy]
    change _ + 1 * (w 0 y + _ + gain uniformLaw (w 0 x - w 0 y)) < _ + 1 * (w 0 t + _)
    rw [hwx, hwy, hwt, sub_self, gain_uniform_zero]
    linarith
  -- the third payoff is chosen from all three with probability below one half
  have hthird : (ρ 0).P {x, y, t} t < 1 / 2 := by
    obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := Node (Fin 3) 0) uniformLaw
    have h1 : (ρ 0).P {x, y, t} t = ∫ s, ∏ z ∈ ({x, y, t} : Finset (Node (Fin 3) 0)).erase t,
        uniformLaw.real (Set.Iic (w 0 t - w 0 z + s)) ∂uniformLaw := by
      rw [(hρ 0).prob_eq _ t (by simp)]
      exact CE.StochasticChoice.weak_choice_eq_integral hind (fun z => measurable_pi_apply z) hlaw
        (w 0) {x, y, t} t
    have h2 : ({x, y, t} : Finset (Node (Fin 3) 0)).erase t = {x, y} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨hxt, Or.inl rfl⟩
        · exact ⟨hyt, Or.inr (Or.inl rfl)⟩
    have h3 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∏ z ∈ ({x, y} : Finset (Node (Fin 3) 0)),
        uniformLaw.real (Set.Iic (w 0 t - w 0 z + s)) = min (21 / 125 + s) 1 ^ 2 := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [Finset.prod_pair hxy, hwx, hwy, hwt, sub_zero,
        uniformLaw_real_Iic (by linarith [hs.1]), sq]
    have hc : Continuous fun s : ℝ => min (21 / 125 + s) 1 ^ 2 := by fun_prop
    rw [h1, h2, integral_uniformLaw, intervalIntegral.integral_congr h3,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 104 / 125)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h4 : ∫ s in (0 : ℝ)..104 / 125, min (21 / 125 + s) 1 ^ 2 =
        ∫ s in (0 : ℝ)..104 / 125, (21 / 125 + s) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [min_eq_left (by linarith [hs.2])]
    have h5 : ∫ s in (104 / 125 : ℝ)..1, min (21 / 125 + s) 1 ^ 2 =
        ∫ _ in (104 / 125 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [min_eq_right (by linarith [hs.1]), one_pow]
    rw [h4, h5, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_add_left (fun s => s ^ 2), integral_pow]
    norm_num
  have h1 := (hr 0 0 A B {act 0 A, act 0 B} {x, y, t} (fun s => by
    rw [Finset.mem_insert, Finset.mem_singleton, or_comm]) (fun s => by
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
      tauto)).2 (by
        have h2 := (ρ 0).sum_eq_one {x, y, t} (Finset.insert_nonempty _ _)
        rw [Finset.sum_insert (by simp [hxy, hxt]), Finset.sum_pair hyt] at h2
        simp only [A, B, Finset.sum_singleton, Finset.sum_pair hxy]
        linarith)
  have h2 := (half_lt_choice_pair (hρ 1) hne.symm).2 hlt
  have h3 := (ρ 1).pair_add hne
  rw [Finset.pair_comm] at h2
  linarith

end Strzalecki.ConsiderationDynamic
