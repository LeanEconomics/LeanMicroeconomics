/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.InformationQuantile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Problem (c) of Chapter 11: two ex ante types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.5, Problem (c)
(pp. 233-234).

The ex ante type is `τ_L` or `τ_H`, equally likely, and `γ = F(θ|τ)` is the part of the second
signal that is independent of `τ`. The book prints `F(θ|τ_H) = θ` and `F(θ|τ_L) = θ`. The results it
asks for belong to `F(θ|τ_L) = √θ`, so that type `τ_H` has the valuation `γ` and type `τ_L` the
valuation `γ²`; with the printed distributions they are false (`problem_11_c_printed_false`).

* `problem_11_c_i`: `γ` is uniform and independent of `τ`.
* `problem_11_c_ii`, `problem_11_c_iii`: the optimal mechanism if the seller observes `γ`.
* `problem_11_c_iv`, `problem_11_c_v`, `problem_11_c_vi`: what the allocation of (ii) implies if the
  buyer observes `γ` privately.
* `problem_11_c_vii`: the rent of type `τ_H` rises from `1/12` to at least `11/96`, and no mechanism
  with a private `γ` attains the profit of (ii). So the conclusion of Proposition 11.10 fails with
  two ex ante types.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-! ### Part (i) -/

/-- **Problem 11 (c)(i)** (Börgers, p. 233), with `F(θ|τ_L) = √θ`. Let `τ` (`true` for `τ_H`)
and `θ` be random variables such that both ex ante types are equally likely and `θ` has the
conditional distribution functions `θ` and `√θ` on `[0, 1]`. Then `γ`, which is `θ` for `τ_H` and
`√θ` for `τ_L`, is uniformly distributed on `[0, 1]` and independent of `τ`. -/
theorem problem_11_c_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : Ω → Bool} {θ : Ω → ℝ} (hτ : Measurable τ) (hθ : Measurable θ)
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | τ ω = true ∧ θ ω ≤ x} = x / 2)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | τ ω = false ∧ θ ω ≤ x} = √x / 2) :
    P.map (fun ω => if τ ω = true then θ ω else √(θ ω)) = unitLaw ∧
      ProbabilityTheory.IndepFun τ (fun ω => if τ ω = true then θ ω else √(θ ω)) P := by
  have := isProbabilityMeasure_unitLaw
  set g : Ω → ℝ := fun ω => if τ ω = true then θ ω else √(θ ω) with hg
  have hA : ∀ b, MeasurableSet {ω | τ ω = b} := fun b => hτ (measurableSet_singleton b)
  have hgm : Measurable g := Measurable.ite (hA true) hθ hθ.sqrt
  -- the probability of `τ = b` and `γ ≤ x`
  have h1 : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | τ ω = b ∧ g ω ≤ x} = x / 2 := by
    intro b x hx
    cases b
    · have e : {ω | τ ω = false ∧ g ω ≤ x} = {ω | τ ω = false ∧ θ ω ≤ x ^ 2} := by
        ext ω
        refine and_congr_right fun h => ?_
        simp only [hg, h, Bool.false_eq_true, ↓reduceIte]
        exact Real.sqrt_le_left hx.1
      rw [e, hL _ ⟨sq_nonneg x, pow_le_one₀ hx.1 hx.2⟩, Real.sqrt_sq hx.1]
    · have e : {ω | τ ω = true ∧ g ω ≤ x} = {ω | τ ω = true ∧ θ ω ≤ x} := by
        ext ω
        refine and_congr_right fun h => ?_
        simp only [hg, h, ↓reduceIte]
      rw [e, hH x hx]
  have hle : ∀ b x, P.real {ω | τ ω = b ∧ g ω ≤ x} ≤ P.real {ω | τ ω = b} := fun b x =>
    measureReal_mono fun ω h => h.1
  have hsum : P.real {ω | τ ω = true} + P.real {ω | τ ω = false} = 1 := by
    have e : {ω | τ ω = false} = {ω | τ ω = true}ᶜ := by
      ext ω
      simp
    rw [e, probReal_compl_eq_one_sub (hA true)]
    ring
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hhalf : ∀ b, P.real {ω | τ ω = b} = 1 / 2 := by
    have a1 := (h1 true 1 h01).symm.trans_le (hle true 1)
    have a2 := (h1 false 1 h01).symm.trans_le (hle false 1)
    intro b
    cases b <;> linarith
  have hunit : ∀ x : ℝ, unitLaw.real (Set.Iic x) = max 0 (min x 1) := by
    intro x
    have e : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min x 1) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      tauto
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal', max_comm]
  have h2 : ∀ b x, P.real {ω | τ ω = b ∧ g ω ≤ x} = 1 / 2 * unitLaw.real (Set.Iic x) := by
    intro b x
    rw [hunit]
    rcases lt_or_ge x 0 with hx | hx
    · rw [max_eq_left ((min_le_left _ _).trans hx.le), mul_zero]
      refine le_antisymm ?_ measureReal_nonneg
      have hs : {ω | τ ω = b ∧ g ω ≤ x} ⊆ {ω | τ ω = b ∧ g ω ≤ 0} := fun ω h =>
        ⟨h.1, h.2.trans hx.le⟩
      exact (measureReal_mono hs).trans_eq ((h1 b 0 h00).trans (zero_div _))
    · rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_left hx1, max_eq_right hx, h1 b x ⟨hx, hx1⟩]
        ring
      · rw [min_eq_right hx1, max_eq_right zero_le_one]
        refine le_antisymm ((hle b x).trans_eq ((hhalf b).trans (mul_one _).symm)) ?_
        refine (((h1 b 1 h01).trans (mul_one (1 / 2 : ℝ)).symm).symm).trans_le ?_
        exact measureReal_mono fun ω h => ⟨h.1, h.2.trans hx1⟩
  have h3 : ∀ b, (P.restrict {ω | τ ω = b}).map g = (2⁻¹ : ENNReal) • unitLaw := by
    intro b
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hgm measurableSet_Iic, Measure.restrict_apply (hgm measurableSet_Iic),
      Measure.smul_apply, smul_eq_mul]
    have e : g ⁻¹' Set.Iic x ∩ {ω | τ ω = b} = {ω | τ ω = b ∧ g ω ≤ x} := by
      ext ω
      exact and_comm
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)), ENNReal.toReal_mul]
    refine (h2 b x).trans ?_
    norm_num [measureReal_def]
  have h4 : ∀ b (A : Set ℝ), MeasurableSet A →
      P (τ ⁻¹' {b} ∩ g ⁻¹' A) = 2⁻¹ * unitLaw A := by
    intro b A hAm
    have h5 := congrArg (fun m => m A) (h3 b)
    simp only [Measure.map_apply hgm hAm, Measure.restrict_apply (hgm hAm), Measure.smul_apply,
      smul_eq_mul] at h5
    rw [Set.inter_comm]
    exact h5
  have hsplit : ∀ B : Set Ω, MeasurableSet B →
      P B = P (τ ⁻¹' {true} ∩ B) + P (τ ⁻¹' {false} ∩ B) := by
    intro B hB
    rw [← measure_inter_add_sdiff B (hA true)]
    congr 1
    · rw [Set.inter_comm]
      rfl
    · congr 1
      ext ω
      simp [Set.mem_sdiff, and_comm]
  have h6 : ∀ A : Set ℝ, MeasurableSet A → P (g ⁻¹' A) = unitLaw A := by
    intro A hAm
    rw [hsplit _ (hgm hAm), h4 _ _ hAm, h4 _ _ hAm, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h7 : ∀ b, P (τ ⁻¹' {b}) = 2⁻¹ := by
    intro b
    have := h4 b Set.univ MeasurableSet.univ
    rwa [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at this
  refine ⟨Measure.ext fun A hAm => by rw [Measure.map_apply hgm hAm, h6 A hAm], ?_⟩
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.2 fun s A hs hAm => ?_
  rw [h6 A hAm]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have e : s = Set.univ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, Set.preimage_univ, Set.univ_inter, h6 A hAm, measure_univ, one_mul]
  · have e : s = {true} := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, h4 _ _ hAm, h7]
  · have e : s = {false} := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, h4 _ _ hAm, h7]
  · have e : s = ∅ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [e, Set.preimage_empty, Set.empty_inter, measure_empty, zero_mul]

/-- Random variables as in part (i) exist. -/
theorem problem_11_c_i_instance : ∃ (P : Measure (Bool × ℝ)) (θ : Bool × ℝ → ℝ),
    IsProbabilityMeasure P ∧ Measurable θ ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | ω.1 = true ∧ θ ω ≤ x} = x / 2) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, P.real {ω | ω.1 = false ∧ θ ω ≤ x} = √x / 2 := by
  have := isProbabilityMeasure_unitLaw
  set c : Measure Bool := (2⁻¹ : ENNReal) • Measure.count with hc
  have hc1 : ∀ b, c {b} = 2⁻¹ := fun b => by
    rw [hc, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  have hcu : IsProbabilityMeasure c := by
    refine ⟨?_⟩
    have e : (Set.univ : Set Bool) = {true} ∪ {false} := by
      ext b
      cases b <;> simp
    rw [e, measure_union (by simp) (measurableSet_singleton _), hc1, hc1,
      ENNReal.inv_two_add_inv_two]
  have hP : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, (c.prod unitLaw).real ({b} ×ˢ Set.Iic x) = x / 2 := by
    intro b x hx
    have e : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
    rw [measureReal_def, Measure.prod_prod, hc1, Measure.restrict_apply measurableSet_Iic, e,
      Real.volume_Icc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.1]
    norm_num
    ring
  refine ⟨c.prod unitLaw, fun ω => if ω.1 = true then ω.2 else (max ω.2 0) ^ 2, inferInstance,
    ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
      ((measurable_snd.max measurable_const).pow_const 2)
  · rw [← hP true x hx]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic]
    exact and_congr_right fun h => by simp only [h, ↓reduceIte]
  · rw [← hP false (√x) ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.2 hx.2⟩]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic]
    refine and_congr_right fun h => ?_
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [← Real.le_sqrt (le_max_right _ _) hx.1, max_le_iff]
    exact and_iff_left (Real.sqrt_nonneg x)

/-! ### The mechanisms -/

/-- A direct mechanism `(q_L, q_H, t_L, t_H)` of Problem (c) as a function of the report `τ` and of
`γ`. -/
structure TwoScheme where
  qH : ℝ → ℝ
  qL : ℝ → ℝ
  tH : ℝ → ℝ
  tL : ℝ → ℝ

/-- The step function that is `1` from `a` on. -/
noncomputable def stepAt (a γ : ℝ) : ℝ := if a ≤ γ then 1 else 0

theorem stepAt_mem (a γ : ℝ) : stepAt a γ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stepAt
  split_ifs <;> norm_num

theorem measurable_stepAt (a : ℝ) : Measurable (stepAt a) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem integrable_unit_of_continuous {h : ℝ → ℝ} (hh : Continuous h) : Integrable h unitLaw :=
  hh.continuousOn.integrableOn_compact isCompact_Icc

theorem integral_stepAt {h : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ γ, h γ * stepAt a γ ∂unitLaw = ∫ γ in a..1, h γ := by
  have e : (fun γ => h γ * stepAt a γ) = (Set.Ici a).indicator h := by
    funext γ
    by_cases h1 : a ≤ γ
    · rw [stepAt, ite_eq_left h1, mul_one, Set.indicator_of_mem (show γ ∈ Set.Ici a from h1)]
    · rw [stepAt, ite_eq_right h1, mul_zero,
        Set.indicator_of_notMem (show γ ∉ Set.Ici a from h1)]
  have e2 : Set.Ici a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a 1 := by
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.1.trans h.1, h.2⟩⟩
  rw [e, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, e2,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2]

/-- The integral of a quadratic function over `[a, 1]`. -/
theorem integral_quadratic (a b c d : ℝ) : ∫ γ in a..1, (b * γ ^ 2 + c * γ + d) =
    b * (1 - a ^ 3) / 3 + c * (1 - a ^ 2) / 2 + d * (1 - a) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem integral_quadratic_step {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (b c d : ℝ) :
    ∫ γ, (b * γ ^ 2 + c * γ + d) * stepAt a γ ∂unitLaw =
      b * (1 - a ^ 3) / 3 + c * (1 - a ^ 2) / 2 + d * (1 - a) := by
  rw [integral_stepAt ha, integral_quadratic]

namespace TwoScheme

variable (K : TwoScheme) (v : ℝ → ℝ)

/-- The expected utility of type `τ_H`, whose valuation is `γ`. -/
noncomputable def rentH : ℝ := ∫ γ, (γ * K.qH γ - K.tH γ) ∂unitLaw

/-- The expected utility of type `τ_L`, whose valuation is `v γ`. -/
noncomputable def rentL : ℝ := ∫ γ, (v γ * K.qL γ - K.tL γ) ∂unitLaw

/-- **Incentive compatibility and individual rationality if the seller observes `γ`**. The type
`τ_L` has the valuation `v γ`; the corrected problem has `v γ = γ²`. -/
def IsFeasibleObs : Prop :=
  ((∀ γ ∈ Set.Icc (0 : ℝ) 1, K.qH γ ∈ Set.Icc (0 : ℝ) 1 ∧ K.qL γ ∈ Set.Icc (0 : ℝ) 1) ∧
    AEStronglyMeasurable K.qH unitLaw ∧ AEStronglyMeasurable K.qL unitLaw ∧
    Integrable K.tH unitLaw ∧ Integrable K.tL unitLaw) ∧
  (∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw ≤ K.rentH ∧
    ∫ γ, (v γ * K.qH γ - K.tH γ) ∂unitLaw ≤ K.rentL v) ∧ 0 ≤ K.rentH ∧ 0 ≤ K.rentL v

/-- The seller's expected profit. -/
noncomputable def profit : ℝ := ((∫ γ, K.tH γ ∂unitLaw) + ∫ γ, K.tL γ ∂unitLaw) / 2

/-- The mechanism is optimal among the feasible mechanisms with observable `γ`. -/
def IsOptimalObs : Prop :=
  K.IsFeasibleObs v ∧ ∀ K' : TwoScheme, K'.IsFeasibleObs v → K'.profit ≤ K.profit

/-- **Incentive compatibility and individual rationality if the buyer observes `γ` privately**
(for the corrected problem, `v γ = γ²`): in addition `γ` is reported truthfully after a truthful
report of `τ`, and no misreport of `τ` followed by any reports `r γ` is profitable. -/
def IsFeasiblePriv : Prop :=
  K.IsFeasibleObs (fun γ => γ ^ 2) ∧
  (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
    γ * K.qH γ' - K.tH γ' ≤ γ * K.qH γ - K.tH γ ∧
      γ ^ 2 * K.qL γ' - K.tL γ' ≤ γ ^ 2 * K.qL γ - K.tL γ) ∧
  ∀ r : ℝ → ℝ, Measurable r → (∀ γ ∈ Set.Icc (0 : ℝ) 1, r γ ∈ Set.Icc (0 : ℝ) 1) →
    (Integrable (fun γ => γ * K.qL (r γ) - K.tL (r γ)) unitLaw →
      ∫ γ, (γ * K.qL (r γ) - K.tL (r γ)) ∂unitLaw ≤ K.rentH) ∧
    (Integrable (fun γ => γ ^ 2 * K.qH (r γ) - K.tH (r γ)) unitLaw →
      ∫ γ, (γ ^ 2 * K.qH (r γ) - K.tH (r γ)) ∂unitLaw ≤ K.rentL fun γ => γ ^ 2)

variable {K v}

theorem integrable_mul_q {q : ℝ → ℝ} (hq : ∀ γ ∈ Set.Icc (0 : ℝ) 1, q γ ∈ Set.Icc (0 : ℝ) 1)
    (hqm : AEStronglyMeasurable q unitLaw) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun γ => h γ * q γ) unitLaw := by
  refine (integrable_unit_of_continuous hh).mul_bdd (c := 1) hqm ?_
  filter_upwards [ae_unitLaw_mem] with γ hγ
  exact (abs_of_nonneg (hq γ hγ).1).trans_le (hq γ hγ).2

/-- The profit is the virtual surplus minus the rents that are not needed. -/
theorem profit_eq (hv : Continuous v) (hK : K.IsFeasibleObs v) : 2 * K.profit =
    (∫ γ, γ * K.qH γ ∂unitLaw) + (∫ γ, (2 * v γ - γ) * K.qL γ ∂unitLaw) - 2 * K.rentL v -
      (K.rentH - ∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw) := by
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
  have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
  have a2 : Integrable (fun γ => γ * K.qL γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).2) m2 continuous_id
  have a3 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hv
  have e1 : K.rentH = (∫ γ, γ * K.qH γ ∂unitLaw) - ∫ γ, K.tH γ ∂unitLaw := integral_sub a1 i1
  have e2 : K.rentL v = (∫ γ, v γ * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw := integral_sub a3 i2
  have e3 : ∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw =
      (∫ γ, γ * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw := integral_sub a2 i2
  have e4 : ∫ γ, (2 * v γ - γ) * K.qL γ ∂unitLaw =
      2 * (∫ γ, v γ * K.qL γ ∂unitLaw) - ∫ γ, γ * K.qL γ ∂unitLaw := by
    rw [← integral_const_mul, ← integral_sub (a3.const_mul 2) a2]
    congr 1
    funext γ
    ring
  rw [profit, e1, e2, e3, e4]
  ring

theorem surplusH_le (hK : K.IsFeasibleObs v) : ∫ γ, γ * K.qH γ ∂unitLaw ≤ 1 / 2 ∧
    (∫ γ, γ * K.qH γ ∂unitLaw = 1 / 2 → ∀ᵐ γ ∂unitLaw, K.qH γ = 1) := by
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
  have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
  have e0 : ∫ γ, γ ∂unitLaw = 1 / 2 := by
    rw [integral_unitLaw, integral_id]
    norm_num
  have e : ∫ γ, γ * (1 - K.qH γ) ∂unitLaw = 1 / 2 - ∫ γ, γ * K.qH γ ∂unitLaw := by
    have i0 : Integrable (fun γ : ℝ => γ) unitLaw := integrable_unit_of_continuous continuous_id
    rw [← e0, ← integral_sub i0 a1]
    congr 1
    funext γ
    ring
  have hn : ∀ᵐ γ ∂unitLaw, 0 ≤ γ * (1 - K.qH γ) := by
    filter_upwards [ae_unitLaw_mem] with γ hγ
    exact mul_nonneg hγ.1 (sub_nonneg.2 (hq γ hγ).1.2)
  have hi : Integrable (fun γ => γ * (1 - K.qH γ)) unitLaw := by
    refine ((integrable_unit_of_continuous continuous_id).sub a1).congr
      (Filter.Eventually.of_forall fun γ => ?_)
    change γ - γ * K.qH γ = γ * (1 - K.qH γ)
    ring
  refine ⟨by linarith [integral_nonneg_of_ae hn], fun h => ?_⟩
  rw [h, sub_self] at e
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).1 e, ae_unitLaw_mem_Ioo] with γ h1 h2
  linarith [(mul_eq_zero.1 h1).resolve_left h2.1.ne']

/-- For any allocation the virtual surplus `2γ² - γ` of type `τ_L` is at most `5/24`, and only the
allocation of part (ii) attains it. -/
theorem surplusL_le (hK : K.IsFeasibleObs v) :
    ∫ γ, (2 * γ ^ 2 - γ) * K.qL γ ∂unitLaw ≤ 5 / 24 ∧
    (∫ γ, (2 * γ ^ 2 - γ) * K.qL γ ∂unitLaw = 5 / 24 →
      ∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) := by
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
  have hc : Continuous fun γ : ℝ => 2 * γ ^ 2 - γ := by fun_prop
  have a1 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hc
  have a2 := integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
    (measurable_stepAt (1 / 2)).aestronglyMeasurable hc
  have e0 : ∫ γ, (2 * γ ^ 2 - γ) * stepAt (1 / 2) γ ∂unitLaw = 5 / 24 := by
    have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 2 (-1) 0
    rw [show (5 / 24 : ℝ) = 2 * (1 - (1 / 2) ^ 3) / 3 + (-1) * (1 - (1 / 2) ^ 2) / 2 +
      0 * (1 - 1 / 2) by norm_num, ← h]
    congr 1
    funext γ
    ring
  have e : ∫ γ, (2 * γ ^ 2 - γ) * (stepAt (1 / 2) γ - K.qL γ) ∂unitLaw =
      5 / 24 - ∫ γ, (2 * γ ^ 2 - γ) * K.qL γ ∂unitLaw := by
    rw [← e0, ← integral_sub a2 a1]
    congr 1
    funext γ
    ring
  have hn : ∀ᵐ γ ∂unitLaw, 0 ≤ (2 * γ ^ 2 - γ) * (stepAt (1 / 2) γ - K.qL γ) := by
    filter_upwards [ae_unitLaw_mem] with γ hγ
    have h1 := (hq γ hγ).2
    by_cases h : 1 / 2 ≤ γ
    · rw [stepAt, ite_eq_left h]
      refine mul_nonneg ?_ (sub_nonneg.2 h1.2)
      nlinarith
    · rw [stepAt, ite_eq_right h]
      refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith [h1.1])
      nlinarith [hγ.1, not_le.1 h]
  have hi : Integrable (fun γ => (2 * γ ^ 2 - γ) * (stepAt (1 / 2) γ - K.qL γ)) unitLaw := by
    refine (a2.sub a1).congr (Filter.Eventually.of_forall fun γ => ?_)
    change (2 * γ ^ 2 - γ) * stepAt (1 / 2) γ - (2 * γ ^ 2 - γ) * K.qL γ = _
    ring
  refine ⟨by linarith [integral_nonneg_of_ae hn], fun h => ?_⟩
  rw [h, sub_self] at e
  have hne : ∀ᵐ γ ∂unitLaw, γ ≠ 1 / 2 :=
    ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).1 e, ae_unitLaw_mem_Ioo, hne]
    with γ h1 h2 h3
  have h4 : 2 * γ ^ 2 - γ ≠ 0 := by
    have : 2 * γ ^ 2 - γ = 2 * (γ * (γ - 1 / 2)) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero (mul_ne_zero h2.1.ne' (sub_ne_zero.2 h3))
  linarith [(mul_eq_zero.1 h1).resolve_left h4]

end TwoScheme

open TwoScheme

/-- The expected utility of type `τ_L` from an allocation that equals the one of part (ii) and the
payments `t̄` for `γ < 1/2` and `t̄ + 1/4` for `γ ≥ 1/2` is `1/6 - t̄`. -/
theorem stepRent_low (s : ℝ) :
    ∫ γ, (γ ^ 2 * stepAt (1 / 2) γ - (s + stepAt (1 / 2) γ / 4)) ∂unitLaw = 1 / 6 - s := by
  have := isProbabilityMeasure_unitLaw
  have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 1 0 (-(1 / 4))
  have hi := integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
    (measurable_stepAt (1 / 2)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => 1 * γ ^ 2 + 0 * γ + -(1 / 4) by fun_prop)
  have e : (fun γ => γ ^ 2 * stepAt (1 / 2) γ - (s + stepAt (1 / 2) γ / 4)) =
      fun γ => (1 * γ ^ 2 + 0 * γ + -(1 / 4)) * stepAt (1 / 2) γ - s := by
    funext γ
    ring
  rw [e, integral_sub hi (integrable_const s), h, integral_const, probReal_univ]
  norm_num

/-- The expected utility of type `τ_H` who reports `τ_L` with these payments, and then `1` if
`γ ≥ 1/4` and `0` otherwise, is `9/32 - t̄`. -/
theorem stepRent_high (s : ℝ) :
    ∫ γ, ((γ - 1 / 4) * stepAt (1 / 4) γ - s) ∂unitLaw = 9 / 32 - s := by
  have := isProbabilityMeasure_unitLaw
  have h := integral_quadratic_step (a := 1 / 4) (by norm_num) 0 1 (-(1 / 4))
  have hi := integrable_mul_q (fun γ _ => stepAt_mem (1 / 4) γ)
    (measurable_stepAt (1 / 4)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => 0 * γ ^ 2 + 1 * γ + -(1 / 4) by fun_prop)
  have e : (fun γ => (γ - 1 / 4) * stepAt (1 / 4) γ - s) =
      fun γ => (0 * γ ^ 2 + 1 * γ + -(1 / 4)) * stepAt (1 / 4) γ - s := by
    funext γ
    ring
  rw [e, integral_sub hi (integrable_const s), h, integral_const, probReal_univ]
  norm_num

/-! ### Parts (ii) and (iii) -/

/-- An optimal mechanism with observable `γ`: type `τ_H` always gets the good for `5/12`, and type
`τ_L` gets it for `γ ≥ 1/2` and pays the valuation `γ²`. -/
noncomputable def obsScheme : TwoScheme where
  qH _ := 1
  qL := stepAt (1 / 2)
  tH _ := 5 / 12
  tL γ := γ ^ 2 * stepAt (1 / 2) γ

theorem obsScheme_facts : obsScheme.IsFeasibleObs (fun γ => γ ^ 2) ∧
    obsScheme.profit = 17 / 48 := by
  have := isProbabilityMeasure_unitLaw
  have hs2 := integral_quadratic_step (a := 1 / 2) (by norm_num) 1 0 0
  have hs3 := integral_quadratic_step (a := 1 / 2) (by norm_num) (-1) 1 0
  have hi := integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
    (measurable_stepAt (1 / 2)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => γ ^ 2 by fun_prop)
  have e1 : obsScheme.rentH = 1 / 12 := by
    have h := integral_quadratic 0 0 1 (-(5 / 12))
    rw [rentH, integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  have e2 : obsScheme.rentL (fun γ => γ ^ 2) = 0 := by
    simp only [rentL, obsScheme, sub_self, integral_zero]
  have e3 : ∫ γ, (γ * obsScheme.qL γ - obsScheme.tL γ) ∂unitLaw = 1 / 12 := by
    refine Eq.trans ?_ (hs3.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  have e4 : ∫ γ, (γ ^ 2 * obsScheme.qH γ - obsScheme.tH γ) ∂unitLaw = -(1 / 12) := by
    have h := integral_quadratic 0 1 0 (-(5 / 12))
    rw [integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  have e5 : ∫ γ, obsScheme.tL γ ∂unitLaw = 7 / 24 := by
    refine Eq.trans ?_ (hs2.trans (by norm_num))
    congr 1
    funext γ
    simp only [obsScheme]
    ring
  refine ⟨⟨⟨fun γ _ => ⟨?_, stepAt_mem _ _⟩, aestronglyMeasurable_const,
    (measurable_stepAt _).aestronglyMeasurable, integrable_const _, hi⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · norm_num [obsScheme]
  · rw [e3, e1]
  · rw [e4, e2]
    norm_num
  · rw [e1]
    norm_num
  · rw [e2]
  · rw [profit, e5]
    simp only [obsScheme, integral_const, probReal_univ, smul_eq_mul]
    norm_num

/-- **Problem 11 (c)(ii)** (Börgers, p. 233), with `F(θ|τ_L) = √θ`. If the seller observes `γ`, then
the maximal profit is `17/48`, it is attained, and in every optimal mechanism, up to probability
zero, `q_H(γ) = 1` for all `γ`, and `q_L(γ) = 0` for `γ < 1/2` and `q_L(γ) = 1` for `γ ≥ 1/2`. -/
theorem problem_11_c_ii : obsScheme.IsOptimalObs (fun γ => γ ^ 2) ∧ obsScheme.profit = 17 / 48 ∧
    ∀ K : TwoScheme, K.IsOptimalObs (fun γ => γ ^ 2) →
      ∀ᵐ γ ∂unitLaw, K.qH γ = 1 ∧ K.qL γ = if γ < 1 / 2 then 0 else 1 := by
  obtain ⟨h1, h2⟩ := obsScheme_facts
  have hv : Continuous fun γ : ℝ => γ ^ 2 := by fun_prop
  refine ⟨⟨h1, fun K hK => ?_⟩, h2, fun K hK => ?_⟩
  · rw [h2]
    linarith [profit_eq hv hK, (surplusH_le hK).1, (surplusL_le hK).1, hK.2.1.1, hK.2.2.2]
  · have h3 := hK.2 _ h1
    rw [h2] at h3
    have g0 := profit_eq hv hK.1
    have g1 := surplusH_le hK.1
    have g2 := surplusL_le hK.1
    have g3 := hK.1.2.1.1
    have g4 := hK.1.2.2.2
    filter_upwards [g1.2 (by linarith [g1.1, g2.1]), g2.2 (by linarith [g1.1, g2.1])] with γ h4 h5
    refine ⟨h4, h5.trans ?_⟩
    unfold stepAt
    by_cases h : γ < 1 / 2
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]

/-- **Problem 11 (c)(iii)** (Börgers, p. 233). In every optimal mechanism with observable `γ` type
`τ_H` has the expected utility `1/12`, and type `τ_L` the expected utility zero. -/
theorem problem_11_c_iii {K : TwoScheme} (hK : K.IsOptimalObs fun γ => γ ^ 2) :
    K.rentH = 1 / 12 ∧ K.rentL (fun γ => γ ^ 2) = 0 := by
  obtain ⟨h1, h2⟩ := obsScheme_facts
  have hv : Continuous fun γ : ℝ => γ ^ 2 := by fun_prop
  have h3 := hK.2 _ h1
  rw [h2] at h3
  have g0 := profit_eq hv hK.1
  have g1 := surplusH_le hK.1
  have g2 := surplusL_le hK.1
  have g3 := hK.1.2.1.1
  have g4 := hK.1.2.2.2
  have g5 : K.rentL (fun γ => γ ^ 2) = 0 := by linarith [g1.1, g2.1]
  have g6 := g2.2 (by linarith [g1.1, g2.1])
  refine ⟨?_, g5⟩
  obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK.1
  have a2 : Integrable (fun γ => γ * K.qL γ) unitLaw :=
    integrable_mul_q (fun γ h => (hq γ h).2) m2 continuous_id
  have a3 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hv
  -- the utility of `τ_H` after the report `τ_L` exceeds that of `τ_L` by `∫ (γ - γ²) q_L`
  have e1 : ∫ γ, (γ * K.qL γ - K.tL γ) ∂unitLaw - K.rentL (fun γ => γ ^ 2) =
      ∫ γ, (γ - γ ^ 2) * K.qL γ ∂unitLaw := by
    have b : ∫ γ, (γ - γ ^ 2) * K.qL γ ∂unitLaw =
        ∫ γ, γ * K.qL γ ∂unitLaw - ∫ γ, γ ^ 2 * K.qL γ ∂unitLaw := by
      rw [← integral_sub a2 a3]
      congr 1
      funext γ
      ring
    rw [rentL, integral_sub a2 i2, integral_sub a3 i2, b]
    ring
  have e2 : ∫ γ, (γ - γ ^ 2) * K.qL γ ∂unitLaw = 1 / 12 := by
    have h := integral_quadratic_step (a := 1 / 2) (by norm_num) (-1) 1 0
    refine Eq.trans (integral_congr_ae ?_) (h.trans (by norm_num))
    filter_upwards [g6] with γ h5
    rw [h5]
    ring
  linarith [g1.1, g2.1]

/-! ### Parts (iv) to (vi) -/

/-- **Problem 11 (c)(iv)** (Börgers, p. 234). Let the buyer observe `γ` privately. The payments
`t_L` induce type `τ_L`, with the valuation `γ²`, to report `γ` truthfully with the allocation of
part (ii) iff there is a number `t̄` with `t_L(γ) = t̄` for `γ < 1/2` and `t_L(γ) = t̄ + 1/4` for
`γ ≥ 1/2`. -/
theorem problem_11_c_iv (t : ℝ → ℝ) :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      γ ^ 2 * stepAt (1 / 2) γ' - t γ' ≤ γ ^ 2 * stepAt (1 / 2) γ - t γ) ↔
    ∃ s : ℝ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, t γ = if γ < 1 / 2 then s else s + 1 / 4 := by
  have hlo : ∀ γ : ℝ, γ < 1 / 2 → stepAt (1 / 2) γ = 0 := fun γ h => ite_eq_right (not_le.2 h)
  have hhi : ∀ γ : ℝ, 1 / 2 ≤ γ → stepAt (1 / 2) γ = 1 := fun γ h => ite_eq_left h
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have c1 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, γ < 1 / 2 → t γ = t 0 := by
      intro γ hγ hlt
      have a1 := h γ hγ 0 h0
      have a2 := h 0 h0 γ hγ
      rw [hlo γ hlt, hlo 0 (by norm_num)] at a1 a2
      linarith
    have c2 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ γ → t γ = t (1 / 2) := by
      intro γ hγ hle
      have a1 := h γ hγ _ hm
      have a2 := h _ hm γ hγ
      rw [hhi γ hle, hhi _ le_rfl] at a1 a2
      linarith
    have a1 := h _ hm 0 h0
    rw [hhi _ le_rfl, hlo 0 (by norm_num)] at a1
    -- the types just below `1/2` do not want to buy
    have a2 : 1 / 4 ≤ t (1 / 2) - t 0 := by
      by_contra hlt
      push Not at hlt
      have b1 := h 0 h0 _ hm
      rw [hhi _ le_rfl, hlo 0 (by norm_num)] at b1
      have hd : 0 ≤ t (1 / 2) - t 0 := by linarith
      have b2 : √(t (1 / 2) - t 0) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      have b3 := Real.sqrt_nonneg (t (1 / 2) - t 0)
      set x := (√(t (1 / 2) - t 0) + 1 / 2) / 2 with hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx2 : x < 1 / 2 := by linarith
      have b4 := h x hx1 _ hm
      rw [hhi _ le_rfl, hlo x hx2, c1 x hx1 hx2] at b4
      have b5 : x ≤ √(t (1 / 2) - t 0) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    refine ⟨t 0, fun γ hγ => ?_⟩
    by_cases hlt : γ < 1 / 2
    · rw [ite_eq_left hlt, c1 γ hγ hlt]
    · rw [ite_eq_right hlt, c2 γ hγ (not_lt.1 hlt)]
      linarith
  · rintro ⟨s, hs⟩ γ hγ γ' hγ'
    rw [hs γ hγ, hs γ' hγ']
    by_cases h1 : γ < 1 / 2 <;> by_cases h2 : γ' < 1 / 2
    · rw [hlo γ h1, hlo γ' h2, ite_eq_left h1, ite_eq_left h2]
    · rw [hlo γ h1, hhi γ' (not_lt.1 h2), ite_eq_left h1, ite_eq_right h2]
      nlinarith [hγ.1]
    · rw [hhi γ (not_lt.1 h1), hlo γ' h2, ite_eq_right h1, ite_eq_left h2]
      nlinarith [not_lt.1 h1]
    · rw [hhi γ (not_lt.1 h1), hhi γ' (not_lt.1 h2), ite_eq_right h1, ite_eq_right h2]

/-- With the payments of part (iv) type `τ_H`, after the report `τ_L`, gets at most
`max (γ - 1/4) 0 - t̄`, and exactly this from the report `1` if `γ ≥ 1/4` and `0` otherwise. -/
theorem problem_11_c_best {t : ℝ → ℝ} {s : ℝ}
    (hs : ∀ γ ∈ Set.Icc (0 : ℝ) 1, t γ = if γ < 1 / 2 then s else s + 1 / 4) (γ : ℝ) :
    (∀ γ' ∈ Set.Icc (0 : ℝ) 1, γ * stepAt (1 / 2) γ' - t γ' ≤
      (γ - 1 / 4) * stepAt (1 / 4) γ - s) ∧
    γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ) =
      (γ - 1 / 4) * stepAt (1 / 4) γ - s := by
  constructor
  · intro γ' h'
    rw [hs γ' h']
    unfold stepAt
    by_cases h2 : γ' < 1 / 2 <;> by_cases h3 : 1 / 4 ≤ γ
    · rw [ite_eq_right (not_le.2 h2), ite_eq_left h2, ite_eq_left h3]
      linarith
    · rw [ite_eq_right (not_le.2 h2), ite_eq_left h2, ite_eq_right h3]
      linarith
    · rw [ite_eq_left (not_lt.1 h2), ite_eq_right h2, ite_eq_left h3]
      linarith
    · rw [ite_eq_left (not_lt.1 h2), ite_eq_right h2, ite_eq_right h3]
      linarith [not_le.1 h3]
  · by_cases h3 : 1 / 4 ≤ γ
    · have e : stepAt (1 / 4) γ = 1 := ite_eq_left h3
      rw [e, hs 1 (by norm_num), stepAt, ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      ring
    · have e : stepAt (1 / 4) γ = 0 := ite_eq_right h3
      rw [e, hs 0 (by norm_num), stepAt]
      norm_num

/-- **Problem 11 (c)(v)** (Börgers, p. 234). If the payments induce type `τ_L` to report `γ`
truthfully, then type `τ_H`, after the report `τ_L`, does not report `γ ∈ (1/4, 1/2)` truthfully:
every report `γ' ≥ 1/2` is better than the truth and than every other report below `1/2`. -/
theorem problem_11_c_v {t : ℝ → ℝ} (ht : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      γ ^ 2 * stepAt (1 / 2) γ' - t γ' ≤ γ ^ 2 * stepAt (1 / 2) γ - t γ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) {γ' : ℝ} (hγ' : γ' ∈ Set.Icc (1 / 2 : ℝ) 1) :
    γ * stepAt (1 / 2) γ - t γ < γ * stepAt (1 / 2) γ' - t γ' ∧
      ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
        γ * stepAt (1 / 2) x - t x < γ * stepAt (1 / 2) γ' - t γ' := by
  obtain ⟨s, hs⟩ := (problem_11_c_iv t).1 ht
  have key : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
      γ * stepAt (1 / 2) x - t x < γ * stepAt (1 / 2) γ' - t γ' := by
    intro x hx
    rw [hs x ⟨hx.1, by linarith [hx.2]⟩, hs γ' ⟨by linarith [hγ'.1], hγ'.2⟩, stepAt, stepAt,
      ite_eq_right (not_le.2 hx.2), ite_eq_left hx.2, ite_eq_left hγ'.1,
      ite_eq_right (not_lt.2 hγ'.1)]
    linarith [hγ.1]
  exact ⟨key γ ⟨by linarith [hγ.1], hγ.2⟩, key⟩

/-- **Problem 11 (c)(vi)** (Börgers, p. 234). If the payments induce type `τ_L` to report `γ`
truthfully, then type `τ_H` who reports `τ_L` and then chooses the best report of `γ` has an
expected utility that exceeds the expected utility of `τ_L` by `11/96 > 1/12`. (The best report is
`1` for `γ ≥ 1/4` and `0` for `γ < 1/4`.) -/
theorem problem_11_c_vi {t : ℝ → ℝ} (ht : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      γ ^ 2 * stepAt (1 / 2) γ' - t γ' ≤ γ ^ 2 * stepAt (1 / 2) γ - t γ) :
    (∀ γ, ∀ γ' ∈ Set.Icc (0 : ℝ) 1, γ * stepAt (1 / 2) γ' - t γ' ≤
      γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ)) ∧
    ∫ γ, (γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ)) ∂unitLaw -
      ∫ γ, (γ ^ 2 * stepAt (1 / 2) γ - t γ) ∂unitLaw = 11 / 96 ∧ (1 / 12 : ℝ) < 11 / 96 := by
  obtain ⟨s, hs⟩ := (problem_11_c_iv t).1 ht
  refine ⟨fun γ γ' h' => ?_, ?_, by norm_num⟩
  · rw [(problem_11_c_best hs γ).2]
    exact (problem_11_c_best hs γ).1 γ' h'
  · have e1 : ∫ γ, (γ * stepAt (1 / 2) (stepAt (1 / 4) γ) - t (stepAt (1 / 4) γ)) ∂unitLaw =
        9 / 32 - s := by
      simp_rw [fun γ => (problem_11_c_best hs γ).2]
      exact stepRent_high s
    have e2 : ∫ γ, (γ ^ 2 * stepAt (1 / 2) γ - t γ) ∂unitLaw = 1 / 6 - s := by
      refine Eq.trans (integral_congr_ae ?_) (stepRent_low s)
      filter_upwards [ae_unitLaw_mem] with γ hγ
      rw [hs γ hγ, stepAt]
      by_cases h : γ < 1 / 2
      · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
        ring
      · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
    rw [e1, e2]
    ring

/-! ### Part (vii) -/

/-- In every interval there are points at which an almost sure property holds. -/
theorem exists_mem_Ioo_of_ae {p : ℝ → Prop} (h : ∀ᵐ γ ∂unitLaw, p γ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : ∃ x ∈ Set.Ioo a b, p x := by
  by_contra hne
  push Not at hne
  have h1 : unitLaw (Set.Ioo a b) = 0 := measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h)
  have h2 : Set.Ioo a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo a b :=
    Set.inter_eq_left.2 fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Measure.restrict_apply measurableSet_Ioo, h2, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- If a mechanism is feasible with a private `γ`, and type `τ_L` gets the allocation of part (ii)
up to probability zero, then the rent of type `τ_H` exceeds that of `τ_L` by at least `11/96`. -/
theorem TwoScheme.IsFeasiblePriv.rent_ge {K : TwoScheme} (hK : K.IsFeasiblePriv)
    (hL : ∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) :
    K.rentL (fun γ => γ ^ 2) + 11 / 96 ≤ K.rentH := by
  obtain ⟨⟨⟨hq, -⟩, -⟩, hIC, hdev⟩ := hK
  have hic := fun γ hγ γ' hγ' => (hIC γ hγ γ' hγ').2
  have hmono : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x < y → K.qL x ≤ K.qL y := by
    intro x hx y hy hxy
    have a1 := hic x hx y hy
    have a2 := hic y hy x hx
    have a3 : 0 < y ^ 2 - x ^ 2 := by nlinarith [hx.1]
    by_contra hlt
    push Not at hlt
    nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have q0 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, γ < 1 / 2 → K.qL γ = 0 := by
    intro γ hγ hlt
    obtain ⟨x, hx, hpx⟩ := exists_mem_Ioo_of_ae hL hγ.1 hlt (by norm_num)
    have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1.trans hx.1.le, by linarith [hx.2]⟩
    have := hmono γ hγ x hx1 hx.1
    rw [hpx, stepAt, ite_eq_right (not_le.2 hx.2)] at this
    exact le_antisymm this (hq γ hγ).2.1
  have q1 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < γ → K.qL γ = 1 := by
    intro γ hγ hlt
    obtain ⟨x, hx, hpx⟩ := exists_mem_Ioo_of_ae hL (by norm_num) hlt hγ.2
    have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le.trans hγ.2⟩
    have := hmono x hx1 γ hγ hx.2
    rw [hpx, stepAt, ite_eq_left hx.1.le] at this
    exact le_antisymm (hq γ hγ).2.2 this
  have t0 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, γ < 1 / 2 → K.tL γ = K.tL 0 := by
    intro γ hγ hlt
    have a1 := hic γ hγ 0 h0
    have a2 := hic 0 h0 γ hγ
    rw [q0 γ hγ hlt, q0 0 h0 (by norm_num)] at a1 a2
    linarith
  have t1 : ∀ γ ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < γ → K.tL γ = K.tL 1 := by
    intro γ hγ hlt
    have a1 := hic γ hγ 1 h1
    have a2 := hic 1 h1 γ hγ
    rw [q1 γ hγ hlt, q1 1 h1 (by norm_num)] at a1 a2
    linarith
  set d := K.tL 1 - K.tL 0 with hd
  have d0 : 0 ≤ d := by
    have a := hic 0 h0 1 h1
    rw [q0 0 h0 (by norm_num), q1 1 h1 (by norm_num)] at a
    linarith
  have d1 : d ≤ 1 := by
    have a := hic 1 h1 0 h0
    rw [q0 0 h0 (by norm_num), q1 1 h1 (by norm_num)] at a
    linarith
  have hsq : √d = 1 / 2 := by
    have b3 := Real.sqrt_nonneg d
    have b4 : √d ≤ 1 := Real.sqrt_le_one.2 d1
    rcases lt_trichotomy (√d) (1 / 2) with hlt | heq | hgt
    · exfalso
      set x := (√d + 1 / 2) / 2 with hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx2 : x < 1 / 2 := by linarith
      have a := hic x hx1 1 h1
      rw [q0 x hx1 hx2, q1 1 h1 (by norm_num), t0 x hx1 hx2] at a
      have : x ≤ √d := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · exact heq
    · exfalso
      set x := (√d + 1 / 2) / 2 with hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx2 : 1 / 2 < x := by linarith
      have a := hic x hx1 0 h0
      rw [q1 x hx1 hx2, q0 0 h0 (by norm_num), t1 x hx1 hx2] at a
      have : √d ≤ x := Real.sqrt_le_iff.2 ⟨hx1.1, by linarith⟩
      linarith
  have hd4 : K.tL 1 = K.tL 0 + 1 / 4 := by
    have := Real.sq_sqrt d0
    rw [hsq] at this
    linarith
  have e2 : K.rentL (fun γ => γ ^ 2) = 1 / 6 - K.tL 0 := by
    refine Eq.trans (integral_congr_ae ?_) (stepRent_low (K.tL 0))
    have hne : ∀ᵐ γ ∂unitLaw, γ ≠ 1 / 2 :=
      ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))
    filter_upwards [ae_unitLaw_mem, hne] with γ hγ h2
    rcases lt_or_gt_of_ne h2 with h | h
    · rw [q0 γ hγ h, t0 γ hγ h, stepAt, ite_eq_right (not_le.2 h)]
      ring
    · rw [q1 γ hγ h, t1 γ hγ h, stepAt, ite_eq_left h.le, hd4]
  have e3 : (fun γ => γ * K.qL (stepAt (1 / 4) γ) - K.tL (stepAt (1 / 4) γ)) =
      fun γ => (γ - 1 / 4) * stepAt (1 / 4) γ - K.tL 0 := by
    funext γ
    by_cases h : 1 / 4 ≤ γ
    · have e : stepAt (1 / 4) γ = 1 := ite_eq_left h
      rw [e, q1 1 h1 (by norm_num), hd4]
      ring
    · have e : stepAt (1 / 4) γ = 0 := ite_eq_right h
      rw [e, q0 0 h0 (by norm_num)]
      ring
  have h3 := (hdev (stepAt (1 / 4)) (measurable_stepAt _) fun γ _ => stepAt_mem _ _).1
  rw [e3, stepRent_high] at h3
  have := isProbabilityMeasure_unitLaw
  have h4 := h3 ((integrable_mul_q (fun γ _ => stepAt_mem (1 / 4) γ)
    (measurable_stepAt (1 / 4)).aestronglyMeasurable
    (show Continuous fun γ : ℝ => γ - 1 / 4 by fun_prop)).sub (integrable_const _))
  rw [e2]
  linarith

/-- The cheapest way to implement the allocation of part (ii) if `γ` is private: `τ_H` always gets
the good for `37/96`; `τ_L` pays `1/6` for an option to buy at the price `1/4`. -/
noncomputable def privScheme : TwoScheme where
  qH _ := 1
  qL := stepAt (1 / 2)
  tH _ := 37 / 96
  tL γ := 1 / 6 + stepAt (1 / 2) γ / 4

theorem privScheme_facts : privScheme.IsFeasiblePriv ∧ privScheme.rentH = 11 / 96 ∧
    privScheme.rentL (fun γ => γ ^ 2) = 0 ∧ privScheme.profit = 65 / 192 := by
  have := isProbabilityMeasure_unitLaw
  have hi : Integrable (stepAt (1 / 2)) unitLaw :=
    Integrable.of_bound (measurable_stepAt _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun γ =>
        (abs_of_nonneg (stepAt_mem _ γ).1).trans_le (stepAt_mem _ γ).2)
  have hs : ∀ γ ∈ Set.Icc (0 : ℝ) 1, privScheme.tL γ =
      if γ < 1 / 2 then 1 / 6 else 1 / 6 + 1 / 4 := by
    intro γ _
    simp only [privScheme, stepAt]
    by_cases h : γ < 1 / 2
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
      ring
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
  have hic := (problem_11_c_iv privScheme.tL).2 ⟨_, hs⟩
  have e1 : privScheme.rentH = 11 / 96 := by
    have h := integral_quadratic 0 0 1 (-(37 / 96))
    rw [rentH, integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    simp only [privScheme]
    ring
  have e2 : privScheme.rentL (fun γ => γ ^ 2) = 0 := (stepRent_low (1 / 6)).trans (by norm_num)
  have e4 : ∫ γ, (γ ^ 2 * (1 : ℝ) - 37 / 96) ∂unitLaw = -(5 / 96) := by
    have h := integral_quadratic 0 1 0 (-(37 / 96))
    rw [integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    ring
  have e5 : ∫ γ, stepAt (1 / 2) γ ∂unitLaw = 1 / 2 := by
    have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 0 0 1
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    ring
  have hibest : Integrable (fun γ => (γ - 1 / 4) * stepAt (1 / 4) γ - 1 / 6) unitLaw :=
    (integrable_mul_q (fun γ _ => stepAt_mem (1 / 4) γ)
      (measurable_stepAt (1 / 4)).aestronglyMeasurable
      (show Continuous fun γ : ℝ => γ - 1 / 4 by fun_prop)).sub (integrable_const _)
  -- misreports of `τ`
  have hd1 : ∀ r : ℝ → ℝ, (∀ γ ∈ Set.Icc (0 : ℝ) 1, r γ ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun γ => γ * privScheme.qL (r γ) - privScheme.tL (r γ)) unitLaw →
      ∫ γ, (γ * privScheme.qL (r γ) - privScheme.tL (r γ)) ∂unitLaw ≤ privScheme.rentH := by
    intro r hr hir
    have h5 : ∫ γ, ((γ - 1 / 4) * stepAt (1 / 4) γ - 1 / 6) ∂unitLaw = privScheme.rentH := by
      rw [stepRent_high, e1]
      norm_num
    rw [← h5]
    refine integral_mono_ae hir hibest ?_
    filter_upwards [ae_unitLaw_mem] with γ hγ
    exact (problem_11_c_best hs γ).1 (r γ) (hr γ hγ)
  have hd2 : ∫ γ, (γ ^ 2 * (1 : ℝ) - 37 / 96) ∂unitLaw ≤ privScheme.rentL fun γ => γ ^ 2 := by
    rw [e4, e2]
    norm_num
  have hitL : Integrable privScheme.tL unitLaw := (integrable_const _).add (hi.div_const 4)
  refine ⟨⟨⟨⟨fun γ _ => ⟨?_, stepAt_mem _ _⟩, aestronglyMeasurable_const,
    (measurable_stepAt _).aestronglyMeasurable, integrable_const _, hitL⟩, ⟨?_, hd2⟩, ?_, ?_⟩,
    fun γ hγ γ' hγ' => ⟨le_rfl, hic γ hγ γ' hγ'⟩, fun r _ hr => ⟨hd1 r hr, fun _ => hd2⟩⟩,
    e1, e2, ?_⟩
  · norm_num [privScheme]
  · refine hd1 id (fun γ h => h) ?_
    exact (integrable_mul_q (fun γ _ => stepAt_mem (1 / 2) γ)
      (measurable_stepAt (1 / 2)).aestronglyMeasurable continuous_id).sub hitL
  · rw [e1]
    norm_num
  · rw [e2]
  · have e6 : ∫ γ, privScheme.tL γ ∂unitLaw = 7 / 24 := by
      have b : ∫ γ, privScheme.tL γ ∂unitLaw =
          ∫ _, (1 / 6 : ℝ) ∂unitLaw + ∫ γ, stepAt (1 / 2) γ / 4 ∂unitLaw :=
        integral_add (integrable_const _) (hi.div_const 4)
      rw [b, integral_div (4 : ℝ) (stepAt (1 / 2)), e5, integral_const, probReal_univ]
      norm_num
    rw [profit, e6]
    simp only [privScheme, integral_const, probReal_univ, smul_eq_mul]
    norm_num

/-- **Problem 11 (c)(vii)** (Börgers, p. 234). If the buyer observes `γ` privately, then the seller
must concede a higher rent for the allocation of part (ii): in every feasible mechanism with this
allocation (up to probability zero) type `τ_H` gets at least `11/96` instead of `1/12`, and the
profit is at most `65/192` instead of `17/48 = 68/192`; `privScheme` attains both. Moreover every
feasible mechanism with a private `γ` earns less than `17/48`. So the private observation of
`γ` costs the seller something, and the conclusion of Proposition 11.10 fails with two ex ante
types. -/
theorem problem_11_c_vii :
    (∀ K : TwoScheme, K.IsFeasiblePriv → (∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) →
      11 / 96 ≤ K.rentH ∧ K.profit ≤ 65 / 192) ∧
    (privScheme.IsFeasiblePriv ∧ privScheme.qH = (fun _ => 1) ∧
      privScheme.qL = stepAt (1 / 2) ∧ privScheme.rentH = 11 / 96 ∧
      privScheme.profit = 65 / 192) ∧
    (∀ K : TwoScheme, K.IsFeasiblePriv → K.profit < 17 / 48) ∧ (65 / 192 : ℝ) < 17 / 48 := by
  have hv : Continuous fun γ : ℝ => γ ^ 2 := by fun_prop
  have key : ∀ K : TwoScheme, K.IsFeasiblePriv → (∀ᵐ γ ∂unitLaw, K.qL γ = stepAt (1 / 2) γ) →
      11 / 96 ≤ K.rentH ∧ K.profit ≤ 65 / 192 := by
    intro K hK hL
    have h1 := hK.rent_ge hL
    have h2 := hK.1.2.2.2
    refine ⟨by linarith, ?_⟩
    obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK.1
    have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
      integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
    have a3 := integrable_mul_q (fun γ h => (hq γ h).2) m2 hv
    have e1 : K.rentH = (∫ γ, γ * K.qH γ ∂unitLaw) - ∫ γ, K.tH γ ∂unitLaw := integral_sub a1 i1
    have e2 : K.rentL (fun γ => γ ^ 2) = (∫ γ, γ ^ 2 * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw :=
      integral_sub a3 i2
    have e3 : ∫ γ, γ ^ 2 * K.qL γ ∂unitLaw = 7 / 24 := by
      have h := integral_quadratic_step (a := 1 / 2) (by norm_num) 1 0 0
      refine Eq.trans (integral_congr_ae ?_) (h.trans (by norm_num))
      filter_upwards [hL] with γ h5
      rw [h5]
      ring
    rw [profit]
    linarith [(surplusH_le hK.1).1]
  obtain ⟨p1, p2, -, p4⟩ := privScheme_facts
  refine ⟨key, ⟨p1, rfl, rfl, p2, p4⟩, fun K hK => ?_, by norm_num⟩
  by_contra hge
  push Not at hge
  have g0 := profit_eq hv hK.1
  have g1 := surplusH_le hK.1
  have g2 := surplusL_le hK.1
  have g3 := hK.1.2.1.1
  have g4 := hK.1.2.2.2
  linarith [(key K hK (g2.2 (by linarith [g1.1, g2.1]))).2]

/-- **Problem 11 (c) as printed is false** (Börgers, p. 233). With the printed `F(θ|τ_L) = θ` the
type `τ_L` has the valuation `γ` as well. Then in every optimal mechanism with observable `γ` type
`τ_L` gets the good for almost all `γ`, not only for `γ ≥ 1/2`, and the expected utility of `τ_H` is
zero and not `1/12`. An optimal mechanism is to sell always at the price `1/2`. -/
theorem problem_11_c_printed_false :
    (⟨fun _ => 1, fun _ => 1, fun _ => 1 / 2, fun _ => 1 / 2⟩ : TwoScheme).IsOptimalObs id ∧
    ∀ K : TwoScheme, K.IsOptimalObs id →
      (∀ᵐ γ ∂unitLaw, K.qH γ = 1 ∧ K.qL γ = 1) ∧ K.rentH = 0 ∧
      ¬∀ᵐ γ ∂unitLaw, K.qL γ = if γ < 1 / 2 then 0 else 1 := by
  have := isProbabilityMeasure_unitLaw
  have e0 : ∫ γ : ℝ, (γ * 1 - 1 / 2) ∂unitLaw = 0 := by
    have h := integral_quadratic 0 0 1 (-(1 / 2))
    rw [integral_unitLaw]
    refine Eq.trans ?_ (h.trans (by norm_num))
    congr 1
    funext γ
    ring
  set N : TwoScheme := ⟨fun _ => 1, fun _ => 1, fun _ => 1 / 2, fun _ => 1 / 2⟩ with hN
  have hNf : N.IsFeasibleObs id := by
    refine ⟨⟨fun γ _ => ⟨?_, ?_⟩, aestronglyMeasurable_const, aestronglyMeasurable_const,
      integrable_const _, integrable_const _⟩, ⟨le_rfl, le_rfl⟩, e0.ge, e0.ge⟩
    · norm_num [hN]
    · norm_num [hN]
  have hNp : N.profit = 1 / 2 := by
    simp only [profit, hN, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  -- the valuations are the same, so the bound for `q_H` holds for `q_L` as well
  have hswap : ∀ K : TwoScheme, K.IsFeasibleObs id →
      (∫ γ, γ * K.qL γ ∂unitLaw ≤ 1 / 2 ∧
        (∫ γ, γ * K.qL γ ∂unitLaw = 1 / 2 → ∀ᵐ γ ∂unitLaw, K.qL γ = 1)) := by
    intro K hK
    obtain ⟨⟨hq, m1, m2, i1, i2⟩, ⟨c1, c2⟩, c3, c4⟩ := hK
    exact surplusH_le (K := ⟨K.qL, K.qH, K.tL, K.tH⟩) (v := id)
      ⟨⟨fun γ h => ⟨(hq γ h).2, (hq γ h).1⟩, m2, m1, i2, i1⟩, ⟨c2, c1⟩, c4, c3⟩
  have hform : ∀ K : TwoScheme, K.IsFeasibleObs id → 2 * K.profit =
      (∫ γ, γ * K.qH γ ∂unitLaw) + (∫ γ, γ * K.qL γ ∂unitLaw) - K.rentH - K.rentL id := by
    intro K hK
    obtain ⟨⟨hq, m1, m2, i1, i2⟩, -⟩ := hK
    have a1 : Integrable (fun γ => γ * K.qH γ) unitLaw :=
      integrable_mul_q (fun γ h => (hq γ h).1) m1 continuous_id
    have a2 : Integrable (fun γ => γ * K.qL γ) unitLaw :=
      integrable_mul_q (fun γ h => (hq γ h).2) m2 continuous_id
    have e1 : K.rentH = (∫ γ, γ * K.qH γ ∂unitLaw) - ∫ γ, K.tH γ ∂unitLaw := integral_sub a1 i1
    have e2 : K.rentL id = (∫ γ, γ * K.qL γ ∂unitLaw) - ∫ γ, K.tL γ ∂unitLaw := integral_sub a2 i2
    rw [profit, e1, e2]
    ring
  refine ⟨⟨hNf, fun K hK => ?_⟩, fun K hK => ?_⟩
  · rw [hNp]
    linarith [hform K hK, (surplusH_le hK).1, (hswap K hK).1, hK.2.2.1, hK.2.2.2]
  · have h1 := hK.2 _ hNf
    rw [hNp] at h1
    have g0 := hform K hK.1
    have g1 := surplusH_le hK.1
    have g2 := hswap K hK.1
    have g3 := hK.1.2.2.1
    have g4 := hK.1.2.2.2
    have hall : ∀ᵐ γ ∂unitLaw, K.qH γ = 1 ∧ K.qL γ = 1 :=
      (g1.2 (by linarith [g1.1, g2.1])).and (g2.2 (by linarith [g1.1, g2.1]))
    refine ⟨hall, by linarith [g1.1, g2.1], fun h => ?_⟩
    obtain ⟨x, hx, h2, h3⟩ := exists_mem_Ioo_of_ae (hall.and h) le_rfl
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    rw [h2.2, ite_eq_left hx.2] at h3
    exact one_ne_zero h3

end Borgers.DynamicDesign
