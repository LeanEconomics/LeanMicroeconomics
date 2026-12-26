/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqExamples
import BorgersScreening.PostedPriceOptimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sequential against static screening

Börgers, *An Introduction to the Theory of Mechanism Design*, p. 204 ("a revenue-maximizing seller
benefits from screening an agent sequentially") and Section 11.2.1.

In static screening the seller meets the buyer when she already knows `θ`, and he offers a
mechanism of Section 2.2, which does not ask for the ex ante type.

* `claim_11_1_static_feasible`, `claim_11_1_sequential_ge_static`: every static mechanism is a
  feasible sequential one, so the optimal sequential mechanism earns at least as much.
* `claim_11_1_sequential_gt_static`: in the model `linModel a` it earns strictly more: `1/2`,
  against at most `3/8` for every static mechanism.
* `linModel_continuousOn_virt_joint`: an instance of the hypotheses of `claim_11_2_psi_continuous`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Screening

/-- A static mechanism as a sequential one: it ignores the report of `τ`. -/
def staticMechanism (K : DirectMechanism) : SeqMechanism := ⟨fun _ => K.q, fun _ => K.t⟩

/-- Every static mechanism that satisfies the constraints of Section 2.2 satisfies those of
Section 11.2.1. -/
theorem claim_11_1_static_feasible {M : SeqModel} {K : DirectMechanism}
    (hK : K.IsFeasible M.postSet) : (staticMechanism K).IsFeasible M := by
  obtain ⟨h1, h2, h3⟩ := hK
  refine ⟨fun _ _ => h1, M.aestronglyMeasurable_of_monotone (fun _ _ => h2.monotoneOn_q)
    (fun _ _ _ _ _ _ _ => le_rfl), proposition_11_2.2 ⟨fun _ _ => h2, fun _ _ _ _ => le_rfl⟩,
    fun τ _ => ?_⟩
  exact intervalIntegral.integral_nonneg M.lo_lt_hi.le fun θ hθ =>
    mul_nonneg (h3 θ hθ) (M.dens_nonneg τ θ)

/-- **Sequential screening is at least as good as static screening** (Börgers, p. 204). -/
theorem claim_11_1_sequential_ge_static {M : SeqModel} {K : SeqMechanism} {c : ℝ}
    (hK : K.IsProfitMax M c) {K' : DirectMechanism} (hK' : K'.IsFeasible M.postSet) :
    (staticMechanism K').profit M c ≤ K.profit M c :=
  hK.2 _ (claim_11_1_static_feasible hK')

/-- In the model `linModel a` the expected revenue of a static mechanism is the one for the
distribution of `θ` given the mean ex ante type `1/2`. -/
theorem linModel_static_profit {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {K : DirectMechanism}
    (hK : K.IsFeasible (Set.Icc 0 1)) : (staticMechanism K).profit (linModel a ha) 0 =
      K.revenue ((linModel a ha).post (1 / 2)).measure := by
  have hF : (staticMechanism K).IsFeasible (linModel a ha) := claim_11_1_static_feasible hK
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hi : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable
      (fun θ => K.t θ * (linModel a ha).dens τ θ) volume 0 1 := fun τ hτ =>
    (hF.ic.1.integral_t hF.unit hτ).2.1
  set D : ℝ → ℝ := fun τ => ∫ θ in (0 : ℝ)..1, K.t θ * (linModel a ha).dens τ θ with hD
  have hdens : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      (linModel a ha).dens τ θ = 1 + a * τ * (2 * θ - 1) := fun τ hτ θ hθ => by
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact linModel_dens ha hτ (Set.Ioc_subset_Icc_self hθ) (Or.inr hθ.1)
  have haff : ∀ τ ∈ Set.Icc (0 : ℝ) 1, D τ = D 0 + 2 * τ * (D (1 / 2) - D 0) := by
    intro τ hτ
    rw [hD]
    beta_reduce
    rw [← intervalIntegral.integral_sub (hi _ hh) (hi _ h0), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi _ h0) (((hi _ hh).sub (hi _ h0)).const_mul _)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
    rw [hdens τ hτ θ hθ, hdens _ hh θ hθ, hdens 0 h0 θ hθ]
    ring
  have e1 : (staticMechanism K).profit (linModel a ha) 0 = ∫ τ in (0 : ℝ)..1, D τ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    change τ ∈ Set.uIcc (0 : ℝ) 1 at hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have hg : (linModel a ha).ante.dens τ = 1 := by
      change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) τ = 1
      rw [Set.indicator_of_mem hτ]
      norm_num
    simp only [hg, mul_one, zero_mul, sub_zero]
    rfl
  have e2 : ∫ τ in (0 : ℝ)..1, D τ = ∫ τ in (0 : ℝ)..1, (D 0 + τ * (2 * (D (1 / 2) - D 0))) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [haff τ hτ]
    ring
  rw [e1, e2, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id, DirectMechanism.revenue,
    MWG.MechanismDesign.TypeDensity.integral_eq]
  change _ = D (1 / 2)
  rw [smul_eq_mul]
  ring

/-- **Sequential screening is strictly better than static screening** (Börgers, p. 204), in every
model `linModel a` with `a ∈ [0, 1]`, which includes the one of Problem (a). An optimal sequential
mechanism exists and earns `1/2`; no static mechanism earns more than `3/8`. -/
theorem claim_11_1_sequential_gt_static {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∃ K : SeqMechanism, K.IsProfitMax (linModel a ha) 0) ∧
    (∀ K : SeqMechanism, K.IsProfitMax (linModel a ha) 0 →
      K.profit (linModel a ha) 0 = 1 / 2) ∧
    ∀ K : DirectMechanism, K.IsFeasible (Set.Icc 0 1) →
      (staticMechanism K).profit (linModel a ha) 0 ≤ 3 / 8 := by
  obtain ⟨h1, h2⟩ := linModel_advanceSale ha (x := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨_, h1⟩, fun K hK => ?_, fun K hK => ?_⟩
  · rw [← h2]
    exact le_antisymm (h1.2 K hK.1) (hK.2 _ h1.1)
  · rw [linModel_static_profit ha hK]
    obtain ⟨p, hp, -, hopt, hrev⟩ :=
      proposition_2_5_exists ((linModel a ha).post (1 / 2)) (linModel a ha).lo_nonneg
    refine (hopt.2 K hK).trans ?_
    change p ∈ Set.Icc (0 : ℝ) 1 at hp
    rw [hrev, SeqModel.post_cdf, linModel_F ha ⟨by norm_num, by norm_num⟩ hp]
    have h3 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.2 hp.2)
    have h4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h5 : a * p ≤ 1 := (mul_le_of_le_one_left hp.1 ha.2).trans hp.2
    have h6 := mul_nonneg h3 (sub_nonneg.2 h5)
    nlinarith

/-- For `a < 1` the model `linModel a` has continuous densities, and `ψ` is jointly continuous. -/
theorem linModel_continuousOn_virt_joint {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < a)
    (h1 : a < 1) : ContinuousOn (fun z : ℝ × ℝ => (linModel a ha).virt z.1 z.2)
      ((linModel a ha).anteSet ×ˢ (linModel a ha).postSet) := by
  refine claim_11_2_psi_continuous (linModel_isPrinted ha h0 h1) ?_ ?_
  · have : ContinuousOn (fun _ : ℝ => (1 - 0 : ℝ)⁻¹) (Set.Icc 0 1) := continuousOn_const
    exact this.congr fun τ hτ => Set.indicator_of_mem hτ (fun _ : ℝ => (1 - 0 : ℝ)⁻¹)
  · intro τ hτ
    have : ContinuousOn (fun θ : ℝ => 1 + a * τ * (2 * θ - 1)) (Set.Icc 0 1) := by fun_prop
    exact this.congr fun θ hθ => linModel_dens ha hτ hθ (Or.inl h1)

end Borgers.DynamicDesign
