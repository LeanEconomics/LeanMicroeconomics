/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProductionProperties
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The literal square-root technology

Kreps, Problem 9.10(c), p. 232. The domain, exact profit formula and
relative boundary discontinuity are proved for the displayed technology.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- The literal Problem 9.10(c) technology: nonpositive input and output below its square root. -/
def SqrtTechnology : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0 ∧ z 1 ≤ Real.sqrt |z 0|}

/-- The square-root technology is closed. -/
theorem sqrtTechnology_closed : IsClosed SqrtTechnology :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_le (continuous_apply 1) ((continuous_apply 0).abs.sqrt))

/-- Shutdown is feasible in the square-root technology. -/
theorem sqrtTechnology_zero : (0 : Fin 2 → ℝ) ∈ SqrtTechnology := by
  norm_num [SqrtTechnology]

/-- The parabola parametrizes feasible boundary plans. -/
theorem sqrtTechnology_plan (t : ℝ) : (![-t^2, t] : Fin 2 → ℝ) ∈ SqrtTechnology := by
  simp only [SqrtTechnology, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · nlinarith [sq_nonneg t]
  · simpa only [abs_neg, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq_eq_abs] using le_abs_self t

/-- Completing the square bounds profit at positive input and nonnegative output prices. -/
theorem sqrtTechnology_profit_bound {p z : Fin 2 → ℝ} (hp : 0 < p 0) (hq : 0 ≤ p 1)
    (hz : z ∈ SqrtTechnology) : p ⬝ᵥ z ≤ (p 1)^2 / (4 * p 0) := by
  have hz0 : 0 ≤ -z 0 := neg_nonneg.mpr hz.1
  have ht := Real.sq_sqrt hz0
  have hz1 : z 1 ≤ Real.sqrt (-z 0) := by
    simpa only [abs_of_nonpos hz.1] using hz.2
  have hm := mul_le_mul_of_nonneg_left hz1 hq
  have hs := sq_nonneg (2 * p 0 * Real.sqrt (-z 0) - p 1)
  have he := congrArg (fun t : ℝ => 4 * (p 0)^2 * t) ht
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * p 0 by positivity)
  simp only [dotProduct, Fin.sum_univ_two]
  apply (le_div_iff₀ (show 0 < 4 * p 0 by positivity)).mpr
  nlinarith

/-- The explicit maximizing boundary plan attains the profit bound. -/
theorem sqrtTechnology_profit_attained {p : Fin 2 → ℝ} (hp : 0 < p 0) (hq : 0 ≤ p 1) :
    ∃ z ∈ supply SqrtTechnology p, p ⬝ᵥ z = (p 1)^2 / (4 * p 0) := by
  let t := p 1 / (2 * p 0)
  let z : Fin 2 → ℝ := ![-t^2, t]
  have hz := sqrtTechnology_plan t
  have he : p ⬝ᵥ z = (p 1)^2 / (4 * p 0) := by
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [t]
    field_simp
    ring
  refine ⟨z, ⟨hz, fun y hy => ?_⟩, he⟩
  rw [he]
  exact sqrtTechnology_profit_bound hp hq hy

/-- Problem 9.10(c): exact real and extended finite-profit formulas. -/
theorem sqrtTechnology_profit_formula {p : Fin 2 → ℝ} (hp : 0 < p 0) (hq : 0 ≤ p 1) :
    profit SqrtTechnology p = (p 1)^2 / (4 * p 0) ∧
      profitFn SqrtTechnology p = (((p 1)^2 / (4 * p 0) : ℝ) : EReal) := by
  obtain ⟨z, hz, he⟩ := sqrtTechnology_profit_attained hp hq
  exact ⟨(profit_eq_of_mem_supply hz).trans he,
    (profitFn_eq_of_mem_supply hz).trans (congrArg _ he)⟩

/-- A negative input price yields infinite profit. -/
theorem sqrtTechnology_profit_top_input {p : Fin 2 → ℝ} (hp : p 0 < 0) :
    profitFn SqrtTechnology p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let t := (max R 0 + 1) / (-p 0)
  have ht : 0 < t := div_pos (by linarith [le_max_right R 0]) (neg_pos.mpr hp)
  let z : Fin 2 → ℝ := ![-t, 0]
  have hz : z ∈ SqrtTechnology := by
    exact ⟨ht.le |> neg_nonpos.mpr, Real.sqrt_nonneg _⟩
  refine ⟨p ⬝ᵥ z, ⟨z, hz, rfl⟩, ?_⟩
  have he : p ⬝ᵥ z = max R 0 + 1 := by
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, mul_neg]
    dsimp [t]
    field_simp [hp.ne]
  rw [he]
  linarith [le_max_left R 0]

/-- A negative output price yields infinite profit through free output disposal. -/
theorem sqrtTechnology_profit_top_output {p : Fin 2 → ℝ} (hq : p 1 < 0) :
    profitFn SqrtTechnology p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let t := (max R 0 + 1) / (-p 1)
  have ht : 0 < t := div_pos (by linarith [le_max_right R 0]) (neg_pos.mpr hq)
  let z : Fin 2 → ℝ := ![0, -t]
  have hz : z ∈ SqrtTechnology := by
    refine ⟨le_rfl, ?_⟩
    simpa only [z, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, Real.sqrt_zero]
      using neg_nonpos.mpr ht.le
  refine ⟨p ⬝ᵥ z, ⟨z, hz, rfl⟩, ?_⟩
  have he : p ⬝ᵥ z = max R 0 + 1 := by
    simp only [dotProduct, Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, mul_neg]
    dsimp [t]
    field_simp [hq.ne]
  rw [he]
  linarith [le_max_left R 0]

/-- Free input and a positive output price yield infinite profit. -/
theorem sqrtTechnology_profit_top_zero_input {p : Fin 2 → ℝ} (hp : p 0 = 0) (hq : 0 < p 1) :
    profitFn SqrtTechnology p = ⊤ := by
  apply profitFn_eq_top
  rw [not_bddAbove_iff]
  intro R
  let t := (R + 1) / p 1
  have hz := sqrtTechnology_plan t
  refine ⟨p ⬝ᵥ ![-t^2, t], ⟨_, hz, rfl⟩, ?_⟩
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hp, zero_mul, zero_add]
  dsimp [t]
  rw [mul_div_cancel₀ _ hq.ne']
  linarith

/-- Problem 9.10(c): the exact finite-profit domain, including the isolated boundary origin. -/
theorem sqrtTechnology_finite_domain (p : Fin 2 → ℝ) :
    profitFn SqrtTechnology p < ⊤ ↔ (0 < p 0 ∧ 0 ≤ p 1) ∨ p = 0 := by
  constructor
  · intro h
    have hp : 0 ≤ p 0 := by
      by_contra hn
      rw [sqrtTechnology_profit_top_input (lt_of_not_ge hn)] at h
      exact lt_irrefl _ h
    have hq : 0 ≤ p 1 := by
      by_contra hn
      rw [sqrtTechnology_profit_top_output (lt_of_not_ge hn)] at h
      exact lt_irrefl _ h
    rcases hp.eq_or_lt with hp | hp
    · right
      have hq0 : p 1 = 0 := by
        by_contra hn
        have hq' := lt_of_le_of_ne hq (Ne.symm hn)
        rw [sqrtTechnology_profit_top_zero_input hp.symm hq'] at h
        exact lt_irrefl _ h
      funext i
      fin_cases i <;> simp [hp, hq0]
    · exact Or.inl ⟨hp, hq⟩
  · rintro (⟨hp, hq⟩ | rfl)
    · rw [(sqrtTechnology_profit_formula hp hq).2]
      exact EReal.coe_lt_top _
    · rw [profitFn_zero ⟨0, sqrtTechnology_zero⟩]
      exact EReal.coe_lt_top 0

/-- Zero prices give zero real profit. -/
theorem sqrtTechnology_profit_zero : profit SqrtTechnology 0 = 0 := by
  have hz : (0 : Fin 2 → ℝ) ∈ supply SqrtTechnology 0 :=
    ⟨sqrtTechnology_zero, fun _ _ => by simp⟩
  simpa using profit_eq_of_mem_supply hz

/-- Profit fails continuity at zero even relative to its finite-profit domain. -/
theorem sqrtTechnology_boundary_discontinuous :
    ¬ContinuousWithinAt (profit SqrtTechnology) {p | profitFn SqrtTechnology p < ⊤} 0 := by
  intro h
  have hc : Continuous (fun t : ℝ => (![t^2, t] : Fin 2 → ℝ)) := by fun_prop
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => (![t^2, t] : Fin 2 → ℝ)) (𝓝[>] 0)
      (𝓝[{p | profitFn SqrtTechnology p < ⊤}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h0 : (![0^2, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> norm_num
      simpa only [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hpos] with t ht
      exact (sqrtTechnology_finite_domain _).mpr (Or.inl ⟨sq_pos_of_pos ht, ht.le⟩)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      profit SqrtTechnology (![t^2, t] : Fin 2 → ℝ) = 1 / 4 := by
    filter_upwards [hpos] with t ht
    rw [(sqrtTechnology_profit_formula (p := ![t^2, t]) (sq_pos_of_pos ht) ht.le).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  have hl := h.tendsto.comp ht
  rw [sqrtTechnology_profit_zero] at hl
  have heq : (0 : ℝ) = 1 / 4 := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  norm_num at heq

end Kreps.CompetitiveFirms
