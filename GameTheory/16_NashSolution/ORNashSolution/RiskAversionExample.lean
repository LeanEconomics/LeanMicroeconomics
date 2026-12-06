/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.Axioms

/-!
# A strict instance of Proposition 304.1 (O&R, §15.2.3, pp. 303–304)

The triangle pie `trianglePie` (`X = {v ≥ 0, v₁ + v₂ ≤ 1}`, `D = 0`, risk-neutral players,
Nash solution the equal split `(1/2, 1/2)`) is compared with the problem `sqrtPie` on the same
`X` and `D` in which player 1's utility is `√v₁` (strictly more risk-averse,
`trianglePie_sqrt_atLeastAsRiskAverse`, not conversely) and player 2's is unchanged. `sqrtPie`
is a bargaining problem (convexity: `(p√a + (1 − p)√b)² ≤ pa + (1 − p)b`), its Nash solution is
`(1/3, 2/3)` (`sqrtPie_isNashSolution`: `√s (1 − s)` is maximal at `s = 1/3`), so the more
risk-averse player 1 gets strictly less, as Proposition 304.1 says
(`proposition_304_1_strict_instance`, and the proposition applied, `proposition_304_1_sqrtPie`).
-/

namespace OR.NashSolution

/-- The utilities of `sqrtPie`: `√v₁` for player 1, `v₂` for player 2. -/
noncomputable def sqrtPieU (i : Fin 2) (v : triangle) : ℝ :=
  if i = 0 then √(v.1 0) else v.1 1

theorem sqrtPieU_zero (v : triangle) : sqrtPieU 0 v = √(trianglePie.u 0 v) := by
  simp [sqrtPieU, trianglePie_u]

theorem sqrtPieU_one (v : triangle) : sqrtPieU 1 v = trianglePie.u 1 v := by
  simp [sqrtPieU, trianglePie_u]

theorem continuous_sqrtPieU (i : Fin 2) : Continuous (sqrtPieU i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [show sqrtPieU 0 = fun v => √(trianglePie.u 0 v) from funext sqrtPieU_zero]
    exact Real.continuous_sqrt.comp (trianglePie.continuous 0)
  · rw [show sqrtPieU 1 = trianglePie.u 1 from funext sqrtPieU_one]
    exact trianglePie.continuous 1

theorem sqrtPieU_le_iff (i : Fin 2) (x y : triangle) :
    sqrtPieU i x ≤ sqrtPieU i y ↔ trianglePie.u i x ≤ trianglePie.u i y := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [sqrtPieU_zero, sqrtPieU_zero]
    exact Real.sqrt_le_sqrt_iff y.2.1
  · rw [sqrtPieU_one, sqrtPieU_one]

theorem sqrtPieU_convex (x y : triangle) (p : unitInterval) :
    ∃ z, ∀ i, sqrtPieU i z = p * sqrtPieU i x + (1 - p) * sqrtPieU i y := by
  obtain ⟨x0, x1, x2⟩ := x.2
  obtain ⟨y0, y1, y2⟩ := y.2
  have p0 := unitInterval.nonneg p
  have p1 := unitInterval.le_one p
  set s := √(x.1 0) with hs
  set t := √(y.1 0) with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x.1 0 := Real.sq_sqrt x0
  have ht2 : t ^ 2 = y.1 0 := Real.sq_sqrt y0
  set m := (p : ℝ) * s + (1 - p) * t with hm
  have hm0 : 0 ≤ m := add_nonneg (mul_nonneg p0 hs0) (mul_nonneg (sub_nonneg.2 p1) ht0)
  set n := (p : ℝ) * x.1 1 + (1 - p) * y.1 1 with hn
  have hn0 : 0 ≤ n := add_nonneg (mul_nonneg p0 x1) (mul_nonneg (sub_nonneg.2 p1) y1)
  have hjensen : m ^ 2 + (p : ℝ) * (1 - p) * (s - t) ^ 2 = p * s ^ 2 + (1 - p) * t ^ 2 := by
    rw [hm]
    ring
  have hpq : 0 ≤ (p : ℝ) * (1 - p) * (s - t) ^ 2 :=
    mul_nonneg (mul_nonneg p0 (sub_nonneg.2 p1)) (sq_nonneg _)
  have hsum : m ^ 2 + n ≤ 1 := by
    have := mul_le_mul_of_nonneg_left x2 p0
    have := mul_le_mul_of_nonneg_left y2 (sub_nonneg.2 p1)
    rw [hn]
    nlinarith
  let z : triangle := ⟨fun k => if k = 0 then m ^ 2 else n, by
    refine ⟨?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      positivity
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact hn0
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      exact hsum⟩
  refine ⟨z, fun i => ?_⟩
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [sqrtPieU, ↓reduceIte, z, Real.sqrt_sq hm0]
    rfl
  · simp only [sqrtPieU, Fin.isValue, one_ne_zero, ↓reduceIte, z]
    rfl

/-- The problem `⟨X, D, ≿'₁, ≿₂⟩` with `X` the triangle, `D = 0`, `u'₁(v) = √v₁`, `u₂(v) = v₂`: a
bargaining problem with the agreements, disagreement outcome and player 2's preferences of
`trianglePie`. -/
noncomputable def sqrtPie : BargainingProblem triangle :=
  trianglePie.ofOrderEquiv sqrtPieU continuous_sqrtPieU sqrtPieU_le_iff sqrtPieU_convex

theorem sqrtPie_u : sqrtPie.u = sqrtPieU :=
  rfl

theorem sqrtPie_D : sqrtPie.D = trianglePie.D :=
  rfl

/-- Player 1's utility in `sqrtPie` is `√` of the risk-neutral one. -/
theorem sqrtPie_u_zero : sqrtPie.u 0 = fun v => √(trianglePie.u 0 v) :=
  funext sqrtPieU_zero

/-- Player 2's utility is unchanged. -/
theorem sqrtPie_u_one : sqrtPie.u 1 = trianglePie.u 1 :=
  funext sqrtPieU_one

/-- The split `(1/3, 2/3)`. -/
noncomputable def sqrtThird : triangle :=
  ⟨fun k => if k = 0 then 1 / 3 else 2 / 3, by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num⟩

theorem trianglePie_u_sqrtThird_zero : trianglePie.u 0 sqrtThird = 1 / 3 := by
  simp [trianglePie_u, sqrtThird]

theorem trianglePie_u_sqrtThird_one : trianglePie.u 1 sqrtThird = 2 / 3 := by
  simp [trianglePie_u, sqrtThird]

/-- The Nash solution of `sqrtPie` is `(1/3, 2/3)`: `√v₁ · v₂ ≤ √(1/3) · 2/3` on the triangle,
since `c (1 − c²) − s (1 − s²) = (c − s)² (s + 2c)` for `c = √(1/3)`. -/
theorem sqrtPie_isNashSolution : IsNashSolution sqrtPie sqrtThird := by
  rw [isNashSolution_iff_isMax]
  intro x
  obtain ⟨x0, x1, x2⟩ := x.2
  have hD0 : sqrtPie.u 0 sqrtPie.D = 0 := by
    rw [sqrtPie_u_zero, sqrtPie_D]
    simp [trianglePie]
  have hD1 : sqrtPie.u 1 sqrtPie.D = 0 := by
    rw [sqrtPie_u_one, sqrtPie_D]
    rfl
  simp only [BargainingProblem.nashProduct, BargainingProblem.gain, hD0, hD1, sub_zero]
  rw [sqrtPie_u_one, sqrtPie_u, sqrtPieU_zero, sqrtPieU_zero, trianglePie_u_sqrtThird_zero,
    trianglePie_u_sqrtThird_one]
  simp only [trianglePie_u]
  set s := √(x.1 0) with hs
  set c := √(1 / 3 : ℝ) with hc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x.1 0 := Real.sq_sqrt x0
  have hc2 : c ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have key : c * (1 - c ^ 2) - s * (1 - s ^ 2) = (c - s) ^ 2 * (s + 2 * c) := by
    linear_combination (-3 * (c - s)) * hc2
  have hk : 0 ≤ (c - s) ^ 2 * (s + 2 * c) := mul_nonneg (sq_nonneg _) (by linarith)
  have hx1 : s * x.1 1 ≤ s * (1 - s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hs0
  nlinarith

/-- **Proposition 304.1** (O&R, p. 304), a strict instance of its hypotheses and conclusion:
`trianglePie` and `sqrtPie` have the same `X`, the same `D` and the same `≿₂`; player 1's
`≿'₁` (utility `√v₁`) is at least as risk-averse as `≿₁` (`v₁`) and not conversely; the Nash
solutions are `(1/2, 1/2)` and `(1/3, 2/3)`; and the more risk-averse player 1 gets strictly
less (player 2 strictly more). -/
theorem proposition_304_1_strict_instance :
    sqrtPie.D = trianglePie.D ∧ (∀ L M, trianglePie.Pref 1 L M ↔ sqrtPie.Pref 1 L M) ∧
      AtLeastAsRiskAverse (sqrtPie.u 0) (trianglePie.u 0) ∧
      ¬ AtLeastAsRiskAverse (trianglePie.u 0) (sqrtPie.u 0) ∧
      IsNashSolution trianglePie triangleHalf ∧ IsNashSolution sqrtPie sqrtThird ∧
      trianglePie.Strict 0 (sure triangleHalf) (sure sqrtThird) ∧
      trianglePie.Strict 1 (sure sqrtThird) (sure triangleHalf) := by
  have hH : ∀ k, trianglePie.u k triangleHalf = 1 / 2 := fun _ => rfl
  refine ⟨rfl, fun L M => ?_, ?_, ?_, trianglePie_isNashSolution, sqrtPie_isNashSolution, ?_, ?_⟩
  · simp only [BargainingProblem.pref_iff, sqrtPie_u_one]
  · rw [sqrtPie_u_zero]
    exact trianglePie_sqrt_atLeastAsRiskAverse
  · rw [sqrtPie_u_zero]
    exact trianglePie_not_atLeastAsRiskAverse
  · rw [BargainingProblem.strict_iff, eu_sure, eu_sure, hH, trianglePie_u_sqrtThird_zero]
    norm_num
  · rw [BargainingProblem.strict_iff, eu_sure, eu_sure, hH, trianglePie_u_sqrtThird_one]
    norm_num

/-- **Proposition 304.1** (O&R, p. 304) applied to `trianglePie` and `sqrtPie`: the Nash
solution `(1/2, 1/2)` of the risk-neutral problem is at least as good for player 1 as the Nash
solution `(1/3, 2/3)` of the problem where player 1 is more risk-averse. -/
theorem proposition_304_1_sqrtPie : trianglePie.Pref 0 (sure triangleHalf) (sure sqrtThird) :=
  proposition_304_1 trianglePie sqrtPie rfl proposition_304_1_strict_instance.2.1
    proposition_304_1_strict_instance.2.2.1 trianglePie_isNashSolution sqrtPie_isNashSolution

end OR.NashSolution
