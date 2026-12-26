/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import BorgersScreening.NonlinearReduction

/-!
# Nonlinear pricing with exponential types: Problem (d)

Börgers, Section 2.6, p. 30: the model of Section 2.3 with `ν(q) = q^α`, `0 < α < 1`, and types on
`[0, ∞)` with the exponential distribution. The virtual value is `θ - 1/lam`. The optimal schedule
is found for every `α`, and in closed form without powers for `α = 1/2`.

The problem asks whether the unbounded support causes a difficulty. It does not: the largest
surplus of each type grows like a power of `θ`, so its expectation exists. Hence the
positive part of the profit of any individually rational mechanism has a finite expectation
(`problem_2_d_profit_bound`), expected profit is a number or `-∞`, and among the mechanisms for
which it is a number the schedule found by the analysis of Section 2.3 is the best.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The power utility `q^α`, `0 < α < 1`, has the properties of `ν` used in Section 2.3. -/
theorem nonlinearUtility_rpow {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    NonlinearUtility (fun q => q ^ α) where
  zero := Real.zero_rpow h0.ne'
  cont := (Real.continuous_rpow_const h0.le).continuousOn
  strictMono _ hx _ _ hxy := Real.rpow_lt_rpow hx hxy h0
  strictConcave := Real.strictConcaveOn_rpow h0 h1
  diff _ hq := (Real.hasDerivAt_rpow_const (Or.inl hq.ne')).differentiableAt

/-- The quantity `(α w / c)^(1/(1-α))` that maximises `w q^α - c q` for a weight `w ≥ 0`. -/
noncomputable def nonlinearPowerQuantity (α c w : ℝ) : ℝ := (α * w / c) ^ (1 / (1 - α))

/-- The utility `q^α` of the pointwise optimal quantity. -/
theorem nonlinearPowerQuantity_utility {α c w : ℝ} (hα : 0 < α) (hc : 0 < c) (hw : 0 ≤ w) :
    nonlinearPowerQuantity α c w ^ α = (α / c) ^ (α / (1 - α)) * w ^ (α / (1 - α)) := by
  rw [nonlinearPowerQuantity, ← Real.rpow_mul (by positivity),
    ← Real.mul_rpow (by positivity) hw]
  congr 1 <;> ring

/-- The quantity `nonlinearPowerQuantity` solves the first-order condition. -/
theorem nonlinearPowerQuantity_foc {α c : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 0 < c) (w : ℝ) :
    NonlinearFOC (fun q => q ^ α) c w (nonlinearPowerQuantity α c (max w 0)) := by
  have hr : 0 < 1 - α := by linarith
  rcases le_or_gt w 0 with hw | hw
  · refine Or.inl ⟨?_, fun x hx => ?_⟩
    · rw [max_eq_right hw, nonlinearPowerQuantity, mul_zero, zero_div,
        Real.zero_rpow (by positivity)]
    · have := mul_nonpos_of_nonpos_of_nonneg hw
        (nonlinear_deriv_nonneg (nonlinearUtility_rpow h0 h1) hx)
      linarith
  · rw [max_eq_left hw.le]
    have hb : 0 < α * w / c := by positivity
    have hq : 0 < nonlinearPowerQuantity α c w := Real.rpow_pos_of_pos hb _
    refine Or.inr ⟨hq, ?_⟩
    rw [(Real.hasDerivAt_rpow_const (Or.inl hq.ne')).deriv, nonlinearPowerQuantity,
      ← Real.rpow_mul hb.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
    field_simp

/-- The exponential density `lam e^(-lam θ)`. -/
noncomputable def nonlinearExpDensity (lam θ : ℝ) : ℝ := lam * Real.exp (-lam * θ)

/-- The probability of the types above `a`. -/
theorem nonlinearExp_tail {lam : ℝ} (h : 0 < lam) (a : ℝ) :
    ∫ x in Set.Ici a, nonlinearExpDensity lam x = Real.exp (-lam * a) := by
  unfold nonlinearExpDensity
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- The exponential density is a density on `[0, ∞)`. -/
theorem nonlinearDensity_exp {lam : ℝ} (h : 0 < lam) :
    NonlinearDensity (nonlinearExpDensity lam) (Set.Ici 0) 0 where
  typeSet := nonlinearTypeSet_Ici 0
  integrable := (integrableOn_Ici_iff_integrableOn_Ioi).2
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul lam)
  pos _ _ := mul_pos h (Real.exp_pos _)
  mass := by rw [nonlinearExp_tail h, mul_zero, Real.exp_zero]

/-- (Börgers, p. 30.) `F(θ) = 1 - e^(-lam θ)` for `θ ≥ 0`. -/
theorem nonlinearCDF_exp {lam θ : ℝ} (h : 0 < lam) (hθ : 0 ≤ θ) :
    nonlinearCDF (nonlinearExpDensity lam) (Set.Ici 0) θ = 1 - Real.exp (-lam * θ) := by
  have h1 := nonlinear_survival (nonlinearDensity_exp h) θ
  rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.2 (Set.Ici_subset_Ici.2 hθ),
    nonlinearExp_tail h] at h1
  linarith

/-- The virtual value of the exponential distribution is `θ - 1/lam`; in particular Assumption 2.1
holds. -/
theorem nonlinearVirtual_exp {lam θ : ℝ} (h : 0 < lam) (hθ : 0 ≤ θ) :
    nonlinearVirtual (nonlinearExpDensity lam) (Set.Ici 0) θ = θ - 1 / lam := by
  rw [nonlinearVirtual, nonlinearCDF_exp h hθ, nonlinearExpDensity]
  have := (Real.exp_pos (-lam * θ)).ne'
  field_simp
  ring

/-- The integral of `max(x - a, 0)^r` from `0` to `θ`. -/
theorem nonlinear_integral_max_rpow {a r θ : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫ x in (0 : ℝ)..θ, max (x - a) 0 ^ r = max (θ - a) 0 ^ (r + 1) / (r + 1) := by
  have hz : ∀ b, 0 ≤ b → b ≤ a → ∫ x in (0 : ℝ)..b, max (x - a) 0 ^ r = 0 := by
    intro b hb0 hb
    have h0 : ∫ x in (0 : ℝ)..b, max (x - a) 0 ^ r = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hb0] at hx
      rw [max_eq_right (by linarith [hx.2]), Real.zero_rpow hr.ne']
    rw [h0, intervalIntegral.integral_zero]
  rcases le_or_gt θ a with h | h
  · rw [hz θ hθ h, max_eq_right (by linarith), Real.zero_rpow (by linarith), zero_div]
  · have hc : Continuous fun x : ℝ => max (x - a) 0 ^ r :=
      (Real.continuous_rpow_const hr.le).comp (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a θ), hz a ha le_rfl, zero_add]
    have h1 : ∫ x in a..θ, max (x - a) 0 ^ r = ∫ x in a..θ, (x - a) ^ r := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h.le] at hx
      rw [max_eq_left (by linarith [hx.1])]
    rw [h1, intervalIntegral.integral_comp_sub_right (fun x => x ^ r), sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      max_eq_left (by linarith)]

/-- The optimal mechanism of Problem (d). Types up to `1/lam` buy nothing. -/
noncomputable def nonlinearExpMechanism (lam c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    NonlinearMechanism (Set.Ici 0) where
  q θ := nonlinearPowerQuantity α c (max (θ - 1 / lam) 0)
  t θ := θ * nonlinearPowerQuantity α c (max (θ - 1 / lam) 0) ^ α -
    (1 - α) * (α / c) ^ (α / (1 - α)) * max (θ - 1 / lam) 0 ^ (1 / (1 - α))
  q_nonneg _ _ := Real.rpow_nonneg
    (div_nonneg (mul_nonneg hα.le (le_max_right _ _)) hc.le) _

/-- **Problem 2.6 (d), the role of the unbounded support** (Börgers, p. 30). There is a function
`B`, with a finite expectation under the exponential distribution, that bounds the profit from
type `θ` in every individually rational mechanism. So expected profit is a number or `-∞`. -/
theorem problem_2_d_profit_bound {lam c α : ℝ} (hlam : 0 < lam) (hc : 0 < c) (h0 : 0 < α)
    (h1 : α < 1) :
    ∃ B : ℝ → ℝ, IntegrableOn (fun θ => B θ * nonlinearExpDensity lam θ) (Set.Ici 0) ∧
      (∀ θ ∈ Set.Ici (0 : ℝ), ∀ q, 0 ≤ q → nonlinearSurplus (fun q => q ^ α) c θ q ≤ B θ) ∧
      ∀ m : NonlinearMechanism (Set.Ici 0), NonlinearIR (fun q => q ^ α) m →
        ∀ θ ∈ Set.Ici (0 : ℝ), m.t θ - c * m.q θ ≤ B θ := by
  have hr : 0 < α / (1 - α) := div_pos h0 (by linarith)
  have hb : ∀ θ ∈ Set.Ici (0 : ℝ), ∀ q, 0 ≤ q → nonlinearSurplus (fun q => q ^ α) c θ q ≤
      (α / c) ^ (α / (1 - α)) * θ ^ (α / (1 - α) + 1) := by
    intro θ hθ q hq
    have hθ' : (0 : ℝ) ≤ θ := hθ
    have hf := nonlinearPowerQuantity_foc h0 h1 hc θ
    rw [max_eq_left hθ'] at hf
    have hq0 : 0 ≤ nonlinearPowerQuantity α c θ := Real.rpow_nonneg (by positivity) _
    have h2 : nonlinearSurplus (fun q => q ^ α) c θ q ≤
        nonlinearSurplus (fun q => q ^ α) c θ (nonlinearPowerQuantity α c θ) :=
      (claim_2_3_foc_iff_max (nonlinearUtility_rpow h0 h1) hc hq0).1 hf (Set.mem_Ici.2 hq)
    refine h2.trans ?_
    simp only [nonlinearSurplus]
    rw [nonlinearPowerQuantity_utility h0 hc hθ', Real.rpow_add_one' hθ' (by linarith)]
    have := mul_nonneg hc.le hq0
    linarith
  refine ⟨_, ?_, hb, fun m hm θ hθ => ?_⟩
  · have h2 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := α / (1 - α) + 1) (p := 1) (b := lam)
      (by linarith) one_pos hlam).const_mul ((α / c) ^ (α / (1 - α)) * lam)
    refine (integrableOn_Ici_iff_integrableOn_Ioi).2 
      (IntegrableOn.congr_fun h2 (fun x _ => ?_) measurableSet_Ioi)
    simp only [Real.rpow_one, nonlinearExpDensity]
    ring
  · have h2 := hb θ hθ (m.q θ) (m.q_nonneg θ hθ)
    have h3 := hm θ hθ
    simp only [nonlinearSurplus] at h2
    linarith

/-- **Problem 2.6 (d)** (Börgers, p. 30). With exponential types on `[0, ∞)`, `ν(q) = q^α` and cost
`c q`, the schedule `q(θ) = (α (θ - 1/lam) / c)^(1/(1-α))` for `θ > 1/lam`, `q(θ) = 0` for
`θ ≤ 1/lam`, with `t(θ) = θ q(θ)^α - (1-α) (α/c)^(α/(1-α)) (θ - 1/lam)^(1/(1-α))` (and `0` for
`θ ≤ 1/lam`), is incentive compatible, individually rational and has a finite expected profit. It
maximises expected profit among all such direct mechanisms, and every maximiser agrees with it
for almost every type. -/
theorem problem_2_d {lam c α : ℝ} (hlam : 0 < lam) (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1) :
    NonlinearIC (fun q => q ^ α) (nonlinearExpMechanism lam c α hc h0) ∧
    NonlinearIR (fun q => q ^ α) (nonlinearExpMechanism lam c α hc h0) ∧
    NonlinearProfitIntegrable (nonlinearExpDensity lam) c (nonlinearExpMechanism lam c α hc h0) ∧
    ∀ m : NonlinearMechanism (Set.Ici 0), NonlinearIC (fun q => q ^ α) m →
      NonlinearIR (fun q => q ^ α) m → NonlinearProfitIntegrable (nonlinearExpDensity lam) c m →
      nonlinearProfit (nonlinearExpDensity lam) c m ≤
        nonlinearProfit (nonlinearExpDensity lam) c (nonlinearExpMechanism lam c α hc h0) ∧
      (nonlinearProfit (nonlinearExpDensity lam) c m =
          nonlinearProfit (nonlinearExpDensity lam) c (nonlinearExpMechanism lam c α hc h0) →
        ∀ᵐ θ ∂(volume.restrict (Set.Ici 0)),
          m.q θ = (nonlinearExpMechanism lam c α hc h0).q θ ∧
          m.t θ = (nonlinearExpMechanism lam c α hc h0).t θ) := by
  have hν := nonlinearUtility_rpow h0 h1
  have hr : 0 < 1 - α := by linarith
  obtain ⟨B, hB, hBb, -⟩ := problem_2_d_profit_bound hlam hc h0 h1
  have hfoc : ∀ θ, NonlinearFOC (fun q => q ^ α) c (θ - 1 / lam)
      ((nonlinearExpMechanism lam c α hc h0).q θ) := fun θ =>
    nonlinearPowerQuantity_foc h0 h1 hc (θ - 1 / lam)
  refine nonlinear_optimal (nonlinearDensity_exp hlam) hν hc hB hBb _ (fun x hx y hy hxy => ?_)
    (fun θ hθ => ?_) fun θ hθ => ?_
  · exact claim_2_3_monotone_in_weight hν hc ((nonlinearExpMechanism lam c α hc h0).q_nonneg x hx)
      ((nonlinearExpMechanism lam c α hc h0).q_nonneg y hy) (hfoc x) (hfoc y)
      (sub_le_sub_right hxy _)
  · rw [nonlinearVirtual_exp hlam hθ]
    exact hfoc θ
  · have he : ∀ x, (nonlinearExpMechanism lam c α hc h0).q x ^ α =
        (α / c) ^ (α / (1 - α)) * max (x - 1 / lam) 0 ^ (α / (1 - α)) := fun x =>
      nonlinearPowerQuantity_utility h0 hc (le_max_right _ _)
    simp only [he]
    rw [intervalIntegral.integral_const_mul,
      nonlinear_integral_max_rpow (by positivity) (div_pos h0 hr) hθ, ← he]
    simp only [nonlinearExpMechanism]
    rw [show α / (1 - α) + 1 = 1 / (1 - α) by field_simp; ring]
    field_simp

/-- Types up to `1/lam` buy nothing and pay nothing. -/
theorem problem_2_d_excluded {lam c α θ : ℝ} (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1)
    (hθ : θ ≤ 1 / lam) : (nonlinearExpMechanism lam c α hc h0).q θ = 0 ∧
      (nonlinearExpMechanism lam c α hc h0).t θ = 0 := by
  have hr : 1 / (1 - α) ≠ 0 := one_div_ne_zero (by linarith)
  have hq : nonlinearPowerQuantity α c 0 = 0 := by
    rw [nonlinearPowerQuantity, mul_zero, zero_div, Real.zero_rpow hr]
  simp only [nonlinearExpMechanism]
  rw [max_eq_right (by linarith), hq, Real.zero_rpow hr, Real.zero_rpow h0.ne']
  simp

/-- **Problem 2.6 (d) for `α = 1/2`** (Börgers, p. 30): types `θ ≥ 1/lam` buy
`(θ - 1/lam)² / (4c²)` and pay `(θ² - 1/lam²) / (4c)`. -/
theorem problem_2_d_half {lam c θ : ℝ} (hc : 0 < c) (hθ : 1 / lam ≤ θ) :
    (nonlinearExpMechanism lam c (1 / 2) hc one_half_pos).q θ =
        (θ - 1 / lam) ^ 2 / (4 * c ^ 2) ∧
      (nonlinearExpMechanism lam c (1 / 2) hc one_half_pos).t θ =
        (θ ^ 2 - (1 / lam) ^ 2) / (4 * c) := by
  have hw : 0 ≤ θ - 1 / lam := by linarith
  have e1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  have e2 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  constructor
  · simp only [nonlinearExpMechanism, nonlinearPowerQuantity]
    rw [max_eq_left hw, e1, Real.rpow_two]
    field_simp
    norm_num
    ring
  · simp only [nonlinearExpMechanism]
    rw [max_eq_left hw, nonlinearPowerQuantity_utility one_half_pos hc hw, e1, e2, Real.rpow_two,
      Real.rpow_one, Real.rpow_one]
    field_simp
    ring

end Borgers.Screening
