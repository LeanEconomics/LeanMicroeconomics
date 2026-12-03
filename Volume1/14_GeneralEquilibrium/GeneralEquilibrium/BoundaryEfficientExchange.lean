/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExponentialUtility
import GeneralEquilibrium.UnitEdgeworthBox

/-!
# Strictly convex preferences with only boundary-efficient divisions

Kreps I, Problem 14.1(a), first request, p. 355. Consumers have strictly increasing,
strictly concave negative-exponential utility and opposite favored goods. Every
efficient no-waste division lies on the south or east edge of the unit box. The
southeast corner is proved efficient, so the example is not vacuous.
-/

namespace Kreps.GeneralEquilibrium

/-- Two consumers with opposite favored goods and a strictly positive lesser-good weight. -/
noncomputable def boundaryOnlyUtility (h : Fin 2) : (Fin 2 → ℝ) → ℝ :=
  if h = 0 then twoExpUtility ![1, 0] ![0, 1] (Real.exp (-2))
  else twoExpUtility ![0, 1] ![1, 0] (Real.exp (-2))

/-- Both preferences in the boundary example are strictly concave on the full space. -/
theorem boundaryOnly_strictConcave (h : Fin 2) :
    StrictConcaveOn ℝ Set.univ (boundaryOnlyUtility h) := by
  fin_cases h
  · apply twoExpUtility_strictConcave _ _ (Real.exp_pos _)
    intro x y h0 h1
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · apply twoExpUtility_strictConcave _ _ (Real.exp_pos _)
    intro x y h1 h0
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1

/-- Both preferences are strictly increasing for the coordinatewise bundle order. -/
theorem boundaryOnly_strictMono (h : Fin 2) : StrictMono (boundaryOnlyUtility h) := by
  fin_cases h <;> apply twoExpUtility_strictMono
  all_goals first
    | exact Real.exp_pos _
    | intro i; fin_cases i <;> norm_num

/-- Both utilities are continuous on the full nonnegative consumption domain. -/
theorem boundaryOnly_continuous (h : Fin 2) : Continuous (boundaryOnlyUtility h) := by
  fin_cases h <;> exact twoExpUtility_continuous _ _ _

/-- The southeast corner is a globally efficient allocation in the boundary example. -/
theorem boundaryOnly_corner_efficient :
    ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation ![1, 0]) := by
  have hc : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
  apply unitBox_efficiency_of_common_support (a := 1) (p := fun _ => Real.exp (-1))
    (by norm_num) (by constructor <;> intro i <;> fin_cases i <;> norm_num)
    (fun _ => (Real.exp_pos _).le)
  · intro y hy
    have hh := twoExpUtility_support (![1, 0] : Fin 2 → ℝ) ![0, 1]
      (Real.exp_pos (-2)).le ![1, 0] y
    have hm := mul_le_mul_of_nonneg_right hc (hy 1)
    norm_num [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two] at hh ⊢
    nlinarith
  · intro y hy
    have hh := twoExpUtility_support (![0, 1] : Fin 2 → ℝ) ![1, 0]
      (Real.exp_pos (-2)).le ![0, 1] y
    have hm := mul_le_mul_of_nonneg_right hc (hy 0)
    norm_num [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two] at hh ⊢
    nlinarith

/-- A small swap toward the favored good strictly improves the separable exponential utility. -/
theorem boundaryExp_swap_gain {d v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hd : d + t ≤ 1) :
    -Real.exp (-d) - Real.exp (-2) * Real.exp (-v) <
      -Real.exp (-(d + t)) - Real.exp (-2) * Real.exp (-(v - t)) := by
  have he1 : Real.exp t * Real.exp (-(d + t)) = Real.exp (-d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp t * Real.exp (-v) = Real.exp (-(v - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsmall : Real.exp (-2) * Real.exp (-v) < Real.exp (-1) := by
    rw [← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  have hlarge : Real.exp (-1) ≤ Real.exp (-(d + t)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hf := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
    (sub_pos.mpr (hsmall.trans_le hlarge))
  have he : (-Real.exp (-(d + t)) - Real.exp (-2) * Real.exp (-(v - t))) -
      (-Real.exp (-d) - Real.exp (-2) * Real.exp (-v)) =
      (Real.exp t - 1) * (Real.exp (-(d + t)) - Real.exp (-2) * Real.exp (-v)) := by
    linear_combination -he1 + Real.exp (-2) * he2
  exact sub_pos.mp (he.symm ▸ hf)

/-- If both consumers hold a positive amount of their lesser good, an explicit feasible
bilateral swap strictly benefits both; no first-order condition is used. -/
theorem boundaryOnly_improvement {x : Fin 2 → Fin 2 → ℝ}
    (hx : SociallyFeasible (unitBoxEconomy boundaryOnlyUtility) x)
    (h01 : 0 < x 0 1) (h10 : 0 < x 1 0) :
    ∃ y, SociallyFeasible (unitBoxEconomy boundaryOnlyUtility) y ∧
      ∀ h, boundaryOnlyUtility h (x h) < boundaryOnlyUtility h (y h) := by
  obtain ⟨hn, hc⟩ := (unitBox_feasible_iff _ _).mp hx
  let t := min (x 0 1) (x 1 0) / 2
  have ht : 0 < t := div_pos (lt_min h01 h10) (by norm_num)
  have ht01 : t ≤ x 0 1 := by
    have hh := min_le_left (x 0 1) (x 1 0)
    dsimp [t]
    linarith
  have ht10 : t ≤ x 1 0 := by
    have hh := min_le_right (x 0 1) (x 1 0)
    dsimp [t]
    linarith
  let y : Fin 2 → Fin 2 → ℝ := ![![x 0 0 + t, x 0 1 - t], ![x 1 0 - t, x 1 1 + t]]
  have hy : SociallyFeasible (unitBoxEconomy boundaryOnlyUtility) y := by
    apply (unitBox_feasible_iff _ _).mpr
    constructor
    · intro h i
      fin_cases h <;> fin_cases i
      · exact add_nonneg (hn 0 0) ht.le
      · exact sub_nonneg.mpr ht01
      · exact sub_nonneg.mpr ht10
      · exact add_nonneg (hn 1 1) ht.le
    · intro i
      fin_cases i
      · change (x 0 0 + t) + (x 1 0 - t) ≤ 1
        linarith [hc 0]
      · change (x 0 1 - t) + (x 1 1 + t) ≤ 1
        linarith [hc 1]
  refine ⟨y, hy, fun h => ?_⟩
  fin_cases h
  · have hh := boundaryExp_swap_gain ht (hn 0 1)
      (show x 0 0 + t ≤ 1 by linarith [hc 0])
    simpa [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two, y] using hh
  · have hh := boundaryExp_swap_gain ht (hn 1 0)
      (show x 1 1 + t ≤ 1 by linarith [hc 1])
    simpa [boundaryOnlyUtility, twoExpUtility, dotProduct, Fin.sum_univ_two, y] using hh

/-- Every efficient division lies on the south or east boundary of the Edgeworth box. -/
theorem boundaryOnly_efficient_boundary {q : Fin 2 → ℝ} (hq : q ∈ Set.Icc 0 1)
    (he : ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation q)) :
    q 1 = 0 ∨ q 0 = 1 := by
  by_contra hn
  push Not at hn
  have h01 : 0 < unitBoxAllocation q 0 1 := lt_of_le_of_ne (hq.1 1) hn.1.symm
  have h10 : 0 < unitBoxAllocation q 1 0 := sub_pos.mpr (lt_of_le_of_ne (hq.2 0) hn.2)
  obtain ⟨y, hy, hh⟩ := boundaryOnly_improvement he.1 h01 h10
  have hbad := he.2 y hy (fun h => (hh h).le) 0
  exact not_lt_of_ge hbad (hh 0)

/-- **Problem 14.1(a), first request:** an explicit continuous, strictly increasing,
strictly concave example with nonempty efficiency set entirely on the box boundary. -/
theorem problem_14_1a_boundary :
    (∀ h, Continuous (boundaryOnlyUtility h) ∧ StrictMono (boundaryOnlyUtility h) ∧
      StrictConcaveOn ℝ Set.univ (boundaryOnlyUtility h)) ∧
    ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation ![1, 0]) ∧
    ∀ q ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      ExchangeEfficient (unitBoxEconomy boundaryOnlyUtility) (unitBoxAllocation q) →
        q 1 = 0 ∨ q 0 = 1 :=
  ⟨fun h => ⟨boundaryOnly_continuous h, boundaryOnly_strictMono h, boundaryOnly_strictConcave h⟩,
    boundaryOnly_corner_efficient, fun _ hq he => boundaryOnly_efficient_boundary hq he⟩

end Kreps.GeneralEquilibrium
