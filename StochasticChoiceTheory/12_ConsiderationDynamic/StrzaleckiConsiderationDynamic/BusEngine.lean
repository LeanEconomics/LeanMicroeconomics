/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Kernel.Composition.Prod
import StrzaleckiConsiderationDynamic.MarkovDecision

/-!
# Bus engine replacement

Strzalecki, *Stochastic Choice Theory*, Example 12.1 (p. 159), after Rust (1987): the state is the
mileage `ξ ≥ 0` of a bus. The action `1` replaces the engine, the action `0` keeps it. The mileage
of the next period is `ξ (1 - x) + η` with a random increment `η`.

* The maintenance cost `c` is measurable and bounded below; it may be unbounded above. The mileage
  is finite.
* The two equations of the example have exactly one solution with a bounded value function for
  `0 ≤ δ < 1` (`example_12_1`). This is also the instance of the assumptions on Markov decision
  problems in `MarkovDecision`.
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility NNReal

/-- Independent TIEV shocks for all alternatives. -/
noncomputable def gumbelShocks (X : Type*) : Measure (X → ℝ) :=
  letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  iidShocks (CE.StochasticChoice.gumbelMeasure 1) X

theorem isProbabilityMeasure_gumbelShocks (X : Type*) : IsProbabilityMeasure (gumbelShocks X) :=
  letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  isProbabilityMeasure_iidShocks (CE.StochasticChoice.gumbelMeasure 1) X

/-- The transition of the mileage (Strzalecki, p. 159): `ξ (1 - x) + η`, where `η` has the
distribution `μ`. -/
noncomputable def busTransition (μ : Measure ℝ≥0) (x : Fin 2) : Kernel ℝ≥0 ℝ≥0 :=
  if x = 1 then Kernel.const _ μ else (Kernel.id ×ₖ Kernel.const _ μ).map fun p => p.1 + p.2

theorem busTransition_one (μ : Measure ℝ≥0) (ξ : ℝ≥0) : busTransition μ 1 ξ = μ := by
  rw [busTransition, ite_eq_left rfl, Kernel.const_apply]

theorem busTransition_zero (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (ξ : ℝ≥0) :
    busTransition μ 0 ξ = μ.map fun η => ξ + η := by
  rw [busTransition, ite_eq_right (by decide), Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The Markov decision problem of **Example 12.1** (Strzalecki, p. 159). -/
noncomputable def busMDP (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : MDP (Fin 2) ℝ≥0 where
  menu _ := ⟨Finset.univ, Finset.univ_nonempty⟩
  measurable_menu x := by simp
  trans := busTransition μ
  trans_markov x := by
    refine ⟨fun ξ => ?_⟩
    rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with h | h
    · rw [h, busTransition_zero]
      infer_instance
    · rw [h, busTransition_one]
      infer_instance
  shock := Kernel.const _ (gumbelShocks (Fin 2))
  shock_markov := by
    have := isProbabilityMeasure_gumbelShocks (Fin 2)
    infer_instance

/-- The payoffs of **Example 12.1**: `-c(ξ)` if the engine is kept, `-c(0) - RC` if it is
replaced. -/
noncomputable def busPayoff (c : ℝ≥0 → ℝ) (RC : ℝ) (x : Fin 2) (ξ : ℝ≥0) : ℝ :=
  if x = 1 then -c 0 - RC else -c ξ

theorem isLogitMDP_bus (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : IsLogitMDP (busMDP μ) :=
  fun _ => rfl

theorem isPayoff_bus (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {c : ℝ≥0 → ℝ} (hc : Measurable c)
    {b : ℝ} (hb : ∀ ξ, b ≤ c ξ) (RC : ℝ) : IsPayoff (busMDP μ) (busPayoff c RC) := by
  refine ⟨fun x => ?_, max (-b) |(-c 0 - RC)|, fun ξ x _ => ?_, fun ξ =>
    ⟨1, Finset.mem_univ _, ?_⟩⟩
  · unfold busPayoff
    split_ifs
    · exact measurable_const
    · exact hc.neg
  · simp only [busPayoff]
    split_ifs
    · exact (le_abs_self _).trans (le_max_right _ _)
    · exact (neg_le_neg (hb ξ)).trans (le_max_left _ _)
  · simp only [busPayoff, ↓reduceIte]
    exact (neg_le_neg (le_max_right _ _)).trans (neg_abs_le _)

/-- **Example 12.1 (Bus engine replacement)** (Strzalecki, p. 159; Rust, 1987). For a discount
factor `0 ≤ δ < 1` and a measurable maintenance cost that is bounded below, there is exactly one
bounded measurable value function. The utilities of keeping and of replacing the engine satisfy the
two equations of the example, and the probability of replacing the engine is given by the logit
formula. -/
theorem example_12_1 (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {c : ℝ≥0 → ℝ} (hc : Measurable c)
    {b : ℝ} (hb : ∀ ξ, b ≤ c ξ) (RC : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ V, Solves (busMDP μ) (busPayoff c RC) δ V ∧
      (∀ W, Solves (busMDP μ) (busPayoff c RC) δ W → W = V) ∧
      let u : Fin 2 → ℝ≥0 → ℝ := meanUtility (busMDP μ) (busPayoff c RC) δ V
      let U : Fin 2 → ℝ≥0 → (Fin 2 → ℝ) → ℝ := fun x ξ e => u x ξ + e x
      (∀ ξ e, U 0 ξ e = -c ξ + e 0 +
        δ * ∫ η, ∫ e', max (U 0 (ξ + η) e') (U 1 (ξ + η) e') ∂gumbelShocks (Fin 2) ∂μ) ∧
      (∀ ξ e, U 1 ξ e = -c 0 - RC + e 1 +
        δ * ∫ η, ∫ e', max (U 0 η e') (U 1 η e') ∂gumbelShocks (Fin 2) ∂μ) ∧
      ∀ ξ, mdpChoice (busMDP μ) (busPayoff c RC) δ V 1 ξ =
        Real.exp (u 1 ξ) / (Real.exp (u 0 ξ) + Real.exp (u 1 ξ)) := by
  have hL := isLogitMDP_bus μ
  obtain ⟨V, hV, hu, -⟩ := claim_12_2_value hL.shockMean (isPayoff_bus μ hc hb RC) h0 h1
  refine ⟨V, hV, hu, ?_⟩
  intro u U
  have h2 : ∀ ζ, ∫ e', max (U 0 ζ e') (U 1 ζ e') ∂gumbelShocks (Fin 2) = V ζ := by
    intro ζ
    refine Eq.trans ?_ (congrFun hV.2 ζ)
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    refine le_antisymm (max_le ?_ ?_) (Finset.sup'_le _ _ fun x _ => ?_)
    · exact Finset.le_sup' (fun x => U x ζ e) (Finset.mem_univ 0)
    · exact Finset.le_sup' (fun x => U x ζ e) (Finset.mem_univ 1)
    · rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with h | h
      · subst h
        exact le_max_left (U 0 ζ e) (U 1 ζ e)
      · subst h
        exact le_max_right (U 0 ζ e) (U 1 ζ e)
  refine ⟨fun ξ e => ?_, fun ξ e => ?_, fun ξ => ?_⟩
  · simp only [h2]
    have h3 : ∫ ζ, V ζ ∂busTransition μ 0 ξ = ∫ η, V (ξ + η) ∂μ := by
      rw [busTransition_zero, integral_map (by fun_prop) hV.1.1.aestronglyMeasurable]
    change busPayoff c RC 0 ξ + δ * ∫ ζ, V ζ ∂busTransition μ 0 ξ + e 0 = _
    rw [h3, busPayoff, ite_eq_right (by decide)]
    ring
  · simp only [h2]
    change busPayoff c RC 1 ξ + δ * ∫ ζ, V ζ ∂busTransition μ 1 ξ + e 1 = _
    rw [busTransition_one, busPayoff, ite_eq_left rfl]
    ring
  · rw [claim_12_2_logit_formula hL _ δ V (Finset.mem_univ 1)]
    congr 1
    exact Fin.sum_univ_two _

end Strzalecki.ConsiderationDynamic
