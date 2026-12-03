/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.NonlinearProductionPrimitives

/-!
# Global profit bounds for the root technologies

Kreps I, Problem 14.5, p. 356. Writing input as a cube or a square reduces profit
maximization to exact polynomial factorizations. The resulting global bounds and
equality characterizations replace any unproved first-order sufficiency assertion.
-/

namespace Kreps.GeneralEquilibrium

/-- The first firm's profit gap factors into a negative squared deviation. -/
theorem cubic_profit_gap (c r u : ℝ) :
    (3 * (c * r ^ 2) * u - c * u ^ 3) - 2 * c * r ^ 3 =
      -(c * (u + 2 * r)) * (u - r) ^ 2 := by ring

/-- The cube-root technology's candidate globally maximizes profit over every nonnegative input. -/
theorem cubic_profit_bound {c r u : ℝ} (hc : 0 < c) (hr : 0 < r) (hu : 0 ≤ u) :
    3 * (c * r ^ 2) * u - c * u ^ 3 ≤ 2 * c * r ^ 3 := by
  have hm : 0 < c * (u + 2 * r) := mul_pos hc (by linarith)
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (sq_nonneg (u - r))
  rw [← cubic_profit_gap] at hh
  exact sub_nonpos.mp hh

/-- Equality in the cubic profit bound holds only at the candidate input root. -/
theorem cubic_profit_eq_iff {c r u : ℝ} (hc : 0 < c) (hr : 0 < r) (hu : 0 ≤ u) :
    3 * (c * r ^ 2) * u - c * u ^ 3 = 2 * c * r ^ 3 ↔ u = r := by
  constructor
  · intro he
    have hg := cubic_profit_gap c r u
    rw [he, sub_self] at hg
    have hm : -(c * (u + 2 * r)) ≠ 0 := neg_ne_zero.mpr
      (mul_pos hc (show 0 < u + 2 * r by linarith)).ne'
    have hs := (mul_eq_zero.mp hg.symm).resolve_left hm
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    ring

/-- The second firm's profit gap is a negative square. -/
theorem quadratic_profit_gap (c r u : ℝ) :
    (2 * (c * r) * u - c * u ^ 2) - c * r ^ 2 = -c * (u - r) ^ 2 := by ring

/-- The square-root technology's candidate globally maximizes profit. -/
theorem quadratic_profit_bound {c r u : ℝ} (hc : 0 < c) :
    2 * (c * r) * u - c * u ^ 2 ≤ c * r ^ 2 := by
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg (u - r))
  rw [← quadratic_profit_gap] at hh
  exact sub_nonpos.mp hh

/-- Equality in the quadratic profit bound holds only at the candidate input root. -/
theorem quadratic_profit_eq_iff {c r u : ℝ} (hc : 0 < c) :
    2 * (c * r) * u - c * u ^ 2 = c * r ^ 2 ↔ u = r := by
  constructor
  · intro he
    have hg := quadratic_profit_gap c r u
    rw [he, sub_self] at hg
    have hs := (mul_eq_zero.mp hg.symm).resolve_left (neg_ne_zero.mpr hc.ne')
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    ring

/-- The first firm's frontier plan parameterized by the cube root of input. -/
def cubeRootPlan (r : ℝ) : Fin 3 → ℝ := ![3 * r, 0, -r ^ 3]

/-- The second firm's frontier plan parameterized by the square root of input. -/
def squareRootPlan (s : ℝ) : Fin 3 → ℝ := ![0, 2 * s, -s ^ 2]

/-- Every nonnegative cube-root parameter gives a feasible first-firm frontier plan. -/
theorem cubeRootPlan_mem {r : ℝ} (hr : 0 ≤ r) : cubeRootPlan r ∈ nonlinearExampleTechnology 0 := by
  change 0 = 0 ∧ -r ^ 3 ≤ 0 ∧ 3 * r ≤ 3 * (-(-r ^ 3)) ^ (1 / 3 : ℝ)
  rw [neg_neg, nonnegative_cube_root_cube hr]
  exact ⟨rfl, neg_nonpos.mpr (pow_nonneg hr 3), le_rfl⟩

/-- Every nonnegative square-root parameter gives a feasible second-firm frontier plan. -/
theorem squareRootPlan_mem {s : ℝ} (hs : 0 ≤ s) :
    squareRootPlan s ∈ nonlinearExampleTechnology 1 := by
  change 0 = 0 ∧ -s ^ 2 ≤ 0 ∧ 2 * s ≤ 2 * Real.sqrt (-(-s ^ 2))
  rw [neg_neg, Real.sqrt_sq hs]
  exact ⟨rfl, neg_nonpos.mpr (sq_nonneg s), le_rfl⟩

/-- The cube-root candidate earns twice the value of its input at its supporting relative price. -/
theorem cubeRootPlan_profit {p : Fin 3 → ℝ} {r : ℝ} (hp : p 0 = p 2 * r ^ 2) :
    p ⬝ᵥ cubeRootPlan r = 2 * p 2 * r ^ 3 := by
  simp [cubeRootPlan, dotProduct, Fin.sum_univ_succ, hp]
  ring

/-- The square-root candidate earns the value of its input at its supporting relative price. -/
theorem squareRootPlan_profit {p : Fin 3 → ℝ} {s : ℝ} (hp : p 1 = p 2 * s) :
    p ⬝ᵥ squareRootPlan s = p 2 * s ^ 2 := by
  simp [squareRootPlan, dotProduct, Fin.sum_univ_succ, hp]
  ring

/-- The cube-root candidate maximizes profit on the exact literal technology. -/
theorem cubeRootPlan_optimal {p : Fin 3 → ℝ} {r : ℝ}
    (hp2 : 0 < p 2) (hr : 0 < r) (hp : p 0 = p 2 * r ^ 2)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 0) :
    p ⬝ᵥ y ≤ p ⬝ᵥ cubeRootPlan r := by
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ 3 * (-y 2) ^ (1 / 3 : ℝ) at hy
  let u := (-y 2) ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (neg_nonneg.mpr hy.2.1) _
  have hu3 : u ^ 3 = -y 2 := nonnegative_cube_root_cubed (neg_nonneg.mpr hy.2.1)
  have hb := cubic_profit_bound hp2 hr hu
  have hp0 : 0 < p 0 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp0.le
  rw [cubeRootPlan_profit hp]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add]
  change p 0 * y 0 + p 2 * y 2 ≤ 2 * p 2 * r ^ 3
  change p 0 * y 0 ≤ p 0 * (3 * u) at houtput
  rw [hp] at houtput ⊢
  nlinarith [congrArg (fun v : ℝ => p 2 * v) hu3]

/-- The square-root candidate maximizes profit on the exact literal technology. -/
theorem squareRootPlan_optimal {p : Fin 3 → ℝ} {s : ℝ}
    (hp2 : 0 < p 2) (hs : 0 < s) (hp : p 1 = p 2 * s)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 1) :
    p ⬝ᵥ y ≤ p ⬝ᵥ squareRootPlan s := by
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ 2 * Real.sqrt (-y 2) at hy
  let u := Real.sqrt (-y 2)
  have hu2 : u ^ 2 = -y 2 := Real.sq_sqrt (neg_nonneg.mpr hy.2.1)
  have hb := quadratic_profit_bound (r := s) (u := u) hp2
  have hp1 : 0 < p 1 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp1.le
  rw [squareRootPlan_profit hp]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add]
  change p 1 * y 1 + p 2 * y 2 ≤ p 2 * s ^ 2
  change p 1 * y 1 ≤ p 1 * (2 * u) at houtput
  rw [hp] at houtput ⊢
  nlinarith [congrArg (fun v : ℝ => p 2 * v) hu2]

/-- Equality with the first firm's maximal profit determines its entire production plan. -/
theorem cubeRootPlan_unique {p : Fin 3 → ℝ} {r : ℝ}
    (hp2 : 0 < p 2) (hr : 0 < r) (hp : p 0 = p 2 * r ^ 2)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 0)
    (ho : p ⬝ᵥ cubeRootPlan r ≤ p ⬝ᵥ y) : y = cubeRootPlan r := by
  have he := le_antisymm (cubeRootPlan_optimal hp2 hr hp hy) ho
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ 3 * (-y 2) ^ (1 / 3 : ℝ) at hy
  let u := (-y 2) ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (neg_nonneg.mpr hy.2.1) _
  have hu3 : u ^ 3 = -y 2 := nonnegative_cube_root_cubed (neg_nonneg.mpr hy.2.1)
  have hp0 : 0 < p 0 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp0.le
  change p 0 * y 0 ≤ p 0 * (3 * u) at houtput
  rw [cubeRootPlan_profit hp] at he
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add] at he
  change p 0 * y 0 + p 2 * y 2 = 2 * p 2 * r ^ 3 at he
  have heq : 3 * (p 2 * r ^ 2) * u - p 2 * u ^ 3 = 2 * p 2 * r ^ 3 := by
    apply le_antisymm (cubic_profit_bound hp2 hr hu)
    rw [hp] at houtput he
    nlinarith [congrArg (fun v : ℝ => p 2 * v) hu3]
  have hur := (cubic_profit_eq_iff hp2 hr hu).mp heq
  have h2 : y 2 = -r ^ 3 := by rw [hur] at hu3; linarith
  have h0 : y 0 = 3 * r := by
    rw [h2, hp] at he
    have hh : p 0 * y 0 = p 0 * (3 * r) := by rw [hp]; nlinarith [he]
    exact mul_left_cancel₀ hp0.ne' hh
  funext i
  fin_cases i
  · exact h0
  · exact hy.1
  · exact h2

/-- Equality with the second firm's maximal profit determines its entire production plan. -/
theorem squareRootPlan_unique {p : Fin 3 → ℝ} {s : ℝ}
    (hp2 : 0 < p 2) (hs : 0 < s) (hp : p 1 = p 2 * s)
    {y : Fin 3 → ℝ} (hy : y ∈ nonlinearExampleTechnology 1)
    (ho : p ⬝ᵥ squareRootPlan s ≤ p ⬝ᵥ y) : y = squareRootPlan s := by
  have he := le_antisymm (squareRootPlan_optimal hp2 hs hp hy) ho
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ 2 * Real.sqrt (-y 2) at hy
  let u := Real.sqrt (-y 2)
  have hu2 : u ^ 2 = -y 2 := Real.sq_sqrt (neg_nonneg.mpr hy.2.1)
  have hp1 : 0 < p 1 := by rw [hp]; positivity
  have houtput := mul_le_mul_of_nonneg_left hy.2.2 hp1.le
  change p 1 * y 1 ≤ p 1 * (2 * u) at houtput
  rw [squareRootPlan_profit hp] at he
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, add_zero, hy.1, mul_zero, zero_add] at he
  change p 1 * y 1 + p 2 * y 2 = p 2 * s ^ 2 at he
  have heq : 2 * (p 2 * s) * u - p 2 * u ^ 2 = p 2 * s ^ 2 := by
    apply le_antisymm (quadratic_profit_bound hp2)
    rw [hp] at houtput he
    nlinarith [congrArg (fun v : ℝ => p 2 * v) hu2]
  have hus := (quadratic_profit_eq_iff hp2).mp heq
  have h2 : y 2 = -s ^ 2 := by rw [hus] at hu2; linarith
  have h1 : y 1 = 2 * s := by
    rw [h2, hp] at he
    have hh : p 1 * y 1 = p 1 * (2 * s) := by rw [hp]; nlinarith [he]
    exact mul_left_cancel₀ hp1.ne' hh
  funext i
  fin_cases i
  · exact hy.1
  · exact h1
  · exact h2

end Kreps.GeneralEquilibrium
