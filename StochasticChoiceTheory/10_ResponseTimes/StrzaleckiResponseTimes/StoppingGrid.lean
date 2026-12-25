/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.StoppingValue
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Process.Filtration

/-!
# Optimal stopping on a grid: verification

The value function of `StoppingValue` is the value of the stopping problem. For a process `ξ` with
independent Gaussian steps (`IsGaussWalk`), the value along the process, less the cost paid so far,
falls on average (`integral_stopped_le`), and stays constant on average as long as waiting is
strictly better than stopping (`integral_stopped_eq`). Used in the proof of Strzalecki, *Stochastic
Choice Theory*, Proposition 9.10 (p. 130).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The process `ξ` is adapted to the information `G`, starts from an integrable variable, and step
`j` adds an `N(0, u j)` variable that is independent of the information at `j`. -/
def IsGaussWalk (G : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (u : ℕ → ℝ≥0) (P : Measure Ω) : Prop :=
  (∀ j, Measurable[G j] (ξ j)) ∧ Integrable (ξ 0) P ∧
    ∀ j, HasLaw (fun ω => ξ (j + 1) ω - ξ j ω) (gaussianReal 0 (u j)) P ∧
      Indep (MeasurableSpace.comap (fun ω => ξ (j + 1) ω - ξ j ω) inferInstance) (G j) P

variable {G : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {u : ℕ → ℝ≥0}

/-- The walk is a random variable at every step. -/
theorem IsGaussWalk.measurable (h : IsGaussWalk G ξ u P) (j : ℕ) : Measurable (ξ j) :=
  (h.1 j).mono (G.le j) le_rfl

/-- The walk is integrable at every step. -/
theorem IsGaussWalk.integrable (h : IsGaussWalk G ξ u P) (j : ℕ) : Integrable (ξ j) P := by
  induction j with
  | zero => exact h.2.1
  | succ j ih =>
    have h1 : Integrable (fun ω => ξ (j + 1) ω - ξ j ω) P := by
      have h2 : Integrable (fun y : ℝ => y) (gaussianReal 0 (u j)) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      rw [← (h.2.2 j).1.map_eq] at h2
      exact (integrable_map_measure (by fun_prop) (h.2.2 j).1.aemeasurable).1 h2
    refine (ih.add h1).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, add_sub_cancel]

/-- Functions with bounded slope are integrable along an integrable variable. -/
theorem NiceFn.integrable_comp [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : NiceFn f) {Z : Ω → ℝ}
    (hZ : Integrable Z P) : Integrable (fun ω => f (Z ω)) P := by
  refine ((integrable_const |f 0|).add (hZ.abs.div_const 2)).mono'
    (hf.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have h1 := hf.1 (Z ω) 0
  rw [sub_zero] at h1
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h2 := abs_sub_abs_le_abs_sub (f (Z ω)) (f 0)
  linarith

/-- **One step**: on an event known at step `j`, the average of `f` at step `j + 1` is the average
of the Gaussian average of `f` at step `j`. -/
theorem IsGaussWalk.setIntegral_succ [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P)
    {f : ℝ → ℝ} (hf : NiceFn f) {j : ℕ} {A : Set Ω} (hA : MeasurableSet[G j] A) :
    ∫ ω in A, f (ξ (j + 1) ω) ∂P = ∫ ω in A, gaussAvg (u j) f (ξ j ω) ∂P := by
  have hAm : MeasurableSet A := G.le j _ hA
  set D : Ω → ℝ := fun ω => ξ (j + 1) ω - ξ j ω with hD
  set Z : Ω → ℝ × ℝ := fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, ξ j ω) with hZ
  have hDm : Measurable D := (h.measurable (j + 1)).sub (h.measurable j)
  have hAi : Measurable[G j] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hZG : Measurable[G j] Z := hAi.prodMk (h.1 j)
  have hZm : Measurable Z := hZG.mono (G.le j) le_rfl
  have hind : IndepFun D Z P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (h.2.2 j).2 (measurable_iff_comap_le.1 hZG)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hDm.aemeasurable hZm.aemeasurable).1 hind
  rw [(h.2.2 j).1.map_eq] at hprod
  have hPZ : IsProbabilityMeasure (P.map Z) := ⟨by
    rw [Measure.map_apply hZm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set Φ : ℝ × (ℝ × ℝ) → ℝ := fun p => p.2.1 * f (p.2.2 + p.1) with hΦ
  have hΦc : Continuous Φ := by
    have := hf.continuous
    fun_prop
  have hΦe : ∀ ω, Φ (D ω, Z ω) = A.indicator (fun ω => f (ξ (j + 1) ω)) ω := fun ω => by
    simp only [hΦ, hD, hZ, add_sub_cancel]
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  have hint : Integrable Φ ((gaussianReal 0 (u j)).prod (P.map Z)) := by
    rw [← hprod, integrable_map_measure hΦc.aestronglyMeasurable (hDm.prodMk hZm).aemeasurable]
    refine ((hf.integrable_comp (h.integrable (j + 1))).indicator hAm).congr
      (Eventually.of_forall fun ω => ?_)
    exact (hΦe ω).symm
  have h1 : ∫ ω, Φ (D ω, Z ω) ∂P = ∫ p, Φ p ∂((gaussianReal 0 (u j)).prod (P.map Z)) := by
    rw [← hprod, integral_map (hDm.prodMk hZm).aemeasurable hΦc.aestronglyMeasurable]
  rw [integral_prod_symm _ hint, integral_map hZm.aemeasurable
    hint.integral_prod_right.aestronglyMeasurable] at h1
  simp only [hΦe] at h1
  rw [integral_indicator hAm] at h1
  rw [h1, ← integral_indicator hAm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [hΦ, hZ, integral_const_mul]
  by_cases hω : ω ∈ A
  · simp [hω, gaussAvg]
  · simp [hω]

/-- The value along the process less the cost paid so far. -/
noncomputable def netValue (u : ℕ → ℝ≥0) (κ : ℝ) (N : ℕ) (ξ : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  gridValue u κ (N - j) j (ξ j ω) - κ * j

/-- The change of the net value in one step, on an event known before the step. -/
theorem setIntegral_netValue_succ [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    (N : ℕ) {j : ℕ} {A : Set Ω} (hA : MeasurableSet[G j] A) :
    Integrable (netValue u κ N ξ (j + 1)) P ∧ Integrable (netValue u κ N ξ j) P ∧
    ∫ ω in A, (netValue u κ N ξ (j + 1) ω - netValue u κ N ξ j ω) ∂P
      = ∫ ω in A, (gaussAvg (u j) (gridValue u κ (N - (j + 1)) (j + 1)) (ξ j ω) - κ
        - gridValue u κ (N - j) j (ξ j ω)) ∂P := by
  have n1 := niceFn_gridValue u κ (N - (j + 1)) (j + 1)
  have n2 := niceFn_gridValue u κ (N - j) j
  have i1 := n1.integrable_comp (h.integrable (j + 1))
  have i2 := n2.integrable_comp (h.integrable j)
  have i3 := (niceFn_gaussAvg n1 (u j)).integrable_comp (h.integrable j)
  have j1 : Integrable (netValue u κ N ξ (j + 1)) P := i1.sub (integrable_const _)
  have j2 : Integrable (netValue u κ N ξ j) P := i2.sub (integrable_const _)
  refine ⟨j1, j2, ?_⟩
  have h1 := h.setIntegral_succ n1 hA
  have hc : IntegrableOn (fun _ : Ω => κ) A P := (integrable_const κ).integrableOn
  have e1 : ∫ ω in A, (netValue u κ N ξ (j + 1) ω - netValue u κ N ξ j ω) ∂P
      = ∫ ω in A, (gridValue u κ (N - (j + 1)) (j + 1) (ξ (j + 1) ω)
        - (gridValue u κ (N - j) j (ξ j ω) + κ)) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [netValue]
    push_cast
    ring
  have e2 : ∫ ω in A, (gaussAvg (u j) (gridValue u κ (N - (j + 1)) (j + 1)) (ξ j ω) - κ
        - gridValue u κ (N - j) j (ξ j ω)) ∂P
      = ∫ ω in A, (gaussAvg (u j) (gridValue u κ (N - (j + 1)) (j + 1)) (ξ j ω)
        - (gridValue u κ (N - j) j (ξ j ω) + κ)) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    ring
  have hs : IntegrableOn (fun ω => gridValue u κ (N - j) j (ξ j ω) + κ) A P :=
    i2.integrableOn.add hc
  rw [e1, e2, integral_sub i1.integrableOn hs, integral_sub i3.integrableOn hs, h1]

/-- The net value stopped at `min ν k`: it is integrable, and the change from `k` to `k + 1` is
the change on the event `k < ν`. -/
theorem integral_netValue_min [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    {N : ℕ} {ν : Ω → ℕ} (hν : ∀ j, MeasurableSet[G j] {ω | ν ω ≤ j}) (k : ℕ) (hk : k ≤ N) :
    Integrable (fun ω => netValue u κ N ξ (min (ν ω) k) ω) P ∧ (k < N →
      ∫ ω, netValue u κ N ξ (min (ν ω) (k + 1)) ω ∂P = ∫ ω, netValue u κ N ξ (min (ν ω) k) ω ∂P
        + ∫ ω in {ω | ν ω ≤ k}ᶜ, (netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) ∂P) := by
  have hA : ∀ k, MeasurableSet[G k] {ω | ν ω ≤ k}ᶜ := fun k => (hν k).compl
  have e : ∀ k ω, netValue u κ N ξ (min (ν ω) (k + 1)) ω = netValue u κ N ξ (min (ν ω) k) ω
      + ({ω | ν ω ≤ k}ᶜ).indicator
        (fun ω => netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) ω := fun k ω => by
    by_cases hω : ν ω ≤ k
    · rw [Set.indicator_of_notMem (by simpa using hω), min_eq_left hω, min_eq_left (by omega),
        add_zero]
    · rw [Set.indicator_of_mem (by simpa using hω), min_eq_right (by omega),
        min_eq_right (by omega)]
      ring
  have hD : ∀ k, Integrable (({ω | ν ω ≤ k}ᶜ).indicator
      fun ω => netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) P := fun k => by
    obtain ⟨h1, h2, -⟩ := setIntegral_netValue_succ h κ N (hA k)
    exact (h1.sub h2).indicator (G.le k _ (hA k))
  have hI : ∀ k ≤ N, Integrable (fun ω => netValue u κ N ξ (min (ν ω) k) ω) P := fun k => by
    induction k with
    | zero =>
      intro _
      simp only [Nat.min_zero]
      exact ((niceFn_gridValue u κ _ _).integrable_comp (h.integrable 0)).sub (integrable_const _)
    | succ k ih =>
      intro hk
      simp only [e]
      exact (ih (by omega)).add (hD k)
  refine ⟨hI k hk, fun _ => ?_⟩
  simp only [e]
  rw [integral_add (hI k hk) (hD k), integral_indicator (G.le k _ (hA k))]

/-- **No stopping rule does better than the value function.** -/
theorem integral_stopped_le [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    {N : ℕ} {ν : Ω → ℕ} (hν : ∀ j, MeasurableSet[G j] {ω | ν ω ≤ j}) (hN : ∀ ω, ν ω ≤ N) :
    Integrable (fun ω => netValue u κ N ξ (ν ω) ω) P ∧
      ∫ ω, netValue u κ N ξ (ν ω) ω ∂P ≤ ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := by
  have key : ∀ k ≤ N, ∫ ω, netValue u κ N ξ (min (ν ω) k) ω ∂P
      ≤ ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := fun k => by
    induction k with
    | zero => intro _; simp [netValue]
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      rw [(integral_netValue_min h κ hν k (by omega)).2 hkN]
      have h1 := (setIntegral_netValue_succ h κ N (hν k).compl).2.2
      have h2 : ∫ ω in {ω | ν ω ≤ k}ᶜ, (netValue u κ N ξ (k + 1) ω - netValue u κ N ξ k ω) ∂P
          ≤ 0 := by
        rw [h1]
        refine integral_nonpos fun ω => ?_
        have h3 := continue_le_gridValue u κ (N - (k + 1)) k (ξ k ω)
        rw [show N - (k + 1) + 1 = N - k by omega] at h3
        change _ ≤ (0 : ℝ)
        linarith
      linarith [ih (by omega)]
  have h1 := (integral_netValue_min h κ hν N le_rfl).1
  have h2 := key N le_rfl
  simp only [min_eq_left (hN _)] at h1 h2
  exact ⟨h1, h2⟩

/-- **Waiting while it is strictly better loses nothing.** -/
theorem integral_stopped_eq [IsProbabilityMeasure P] (h : IsGaussWalk G ξ u P) (κ : ℝ)
    {N : ℕ} {ν : Ω → ℕ} (hν : ∀ j, MeasurableSet[G j] {ω | ν ω ≤ j}) (hN : ∀ ω, ν ω ≤ N)
    (hw : ∀ ω, ∀ j < ν ω, |ξ j ω| / 2 < gridValue u κ (N - j) j (ξ j ω)) :
    ∫ ω, netValue u κ N ξ (ν ω) ω ∂P = ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := by
  have key : ∀ k ≤ N, ∫ ω, netValue u κ N ξ (min (ν ω) k) ω ∂P
      = ∫ ω, gridValue u κ N 0 (ξ 0 ω) ∂P := fun k => by
    induction k with
    | zero => intro _; simp [netValue]
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      rw [(integral_netValue_min h κ hν k (by omega)).2 hkN, ih (by omega),
        (setIntegral_netValue_succ h κ N (hν k).compl).2.2]
      have h2 : ∫ ω in {ω | ν ω ≤ k}ᶜ, (gaussAvg (u k) (gridValue u κ (N - (k + 1)) (k + 1)) (ξ k ω)
          - κ - gridValue u κ (N - k) k (ξ k ω)) ∂P = 0 := by
        refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) (G.le k _ (hν k).compl)
          fun ω hω => ?_).trans (by simp)
        have h3 := hw ω k (not_le.1 hω)
        have h4 : N - k = N - (k + 1) + 1 := by omega
        beta_reduce
        rw [h4] at h3 ⊢
        rw [gridValue_eq_continue h3, sub_self]
      rw [h2, add_zero]
  have h2 := key N le_rfl
  simp only [min_eq_left (hN _)] at h2
  exact h2

end Strzalecki.ResponseTimes
