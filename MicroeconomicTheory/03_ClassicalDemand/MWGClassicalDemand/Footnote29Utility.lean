/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.LastWelfare
import MWGClassicalDemand.CloserSqrtUtility
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Footnote 29: the area variation can misrank equal-revenue taxes for small taxes

MWG, Section 3.I, p. 90, footnote 29. We construct an explicit three-good example on the whole
nonnegative orthant `ℝ³_+` and prove that the area-variation deadweight loss strictly reverses
the welfare ranking of two equal-revenue taxes for all sufficiently small revenues `T > 0`.

* Utility `u(x) = x₁^α (x₃ + 2β √x₂)^(1-α)` (`fn29Utility`), `α ∈ (0, 1)`, `β > 0`. It is
  continuous, monotone, locally nonsatiated and quasiconcave on `ℝ³_+`, and strictly quasiconcave
  on the positive-utility set `{x ∈ ℝ³_+ | 0 < u x}` (as for Cobb-Douglas, zero-utility faces
  preclude strict quasiconcavity on the whole closed orthant).
* Global piecewise Walrasian demand (`fn29Demand`), indirect utility (`fn29Indirect`), Hicksian
  demand (`fn29Hicks`) and expenditure (`fn29Exp`), with the corner `x₃ = 0` below the critical
  wealth `w*(p) = (1+α)/(1-α) · β²p₃²/p₂` and the interior regime above it. Both regimes agree
  at the boundary, and the indirect utility is `C¹` in wealth there.
* Explicit rational witness `α = 1/10`, `β = 1`, `p⁰ = (1, 1, 1)`, initial wealth `w = 15/4`
  (full income `W = w + 1 = 19/4`). Tax 1 on good 1 at rate `t(T) = 40T/(19 - 40T)` and tax 2 on
  good 2 (small-tax branch) at rate `s(T) = 2T/(1 - 2T + √(1 - 4T))` raise the same revenue `T`.
* Second-order expansions in `T`: both book deadweight losses (3.I.5) and (3.I.6) satisfy
  `DWL₁(T) = (18/19)T² + o(T²) < T² + o(T²) = DWL₂(T)`, whereas the area-variation deadweight
  losses satisfy `DWL_AV,₁(T) = (20/19)T² + o(T²) > T² + o(T²) = DWL_AV,₂(T)`.
-/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics

/-- Full income `W(p, w) = w + β² p₃² / p₂`. -/
noncomputable def fn29FullIncome (β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  w + β ^ 2 * p 2 ^ 2 / p 1

/-- Cobb-Douglas price constant `C(p₁, p₃) = (α/p₁)^α ((1-α)/p₃)^(1-α)`. -/
noncomputable def fn29Const (α : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (α / p 0) ^ α * ((1 - α) / p 2) ^ (1 - α)

/-- Candidate utility `u(x) = x₁^α (x₃ + 2β √x₂)^(1-α)`. -/
noncomputable def fn29Utility (α β : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α)

/-- Critical wealth `w*(p) = (1+α)/(1-α) · β²p₃²/p₂` separating the corner `x₃ = 0` from the
interior regime. -/
noncomputable def fn29CritWealth (α β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (1 + α) / (1 - α) * (β ^ 2 * p 2 ^ 2 / p 1)

/-- Global Walrasian demand on `ℝ³_+` (for `p ≫ 0`, `w ≥ 0`). At `w = 0` the corner branch is
`0`; at `w = w*(p)` both branches coincide. -/
noncomputable def fn29Demand (α β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : Fin 3 → ℝ :=
  if w ≤ fn29CritWealth α β p then
    ![2 * α * w / ((1 + α) * p 0), (1 - α) * w / ((1 + α) * p 1), 0]
  else
    ![α * fn29FullIncome β p w / p 0, β ^ 2 * p 2 ^ 2 / p 1 ^ 2,
      (1 - α) * fn29FullIncome β p w / p 2 - 2 * β ^ 2 * p 2 / p 1]

/-- Corner indirect utility `K_c w^((1+α)/2) / (p₁^α p₂^((1-α)/2))`. -/
noncomputable def fn29IndirectCorner (α β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) *
    w ^ ((1 + α) / 2) / (p 0 ^ α * p 1 ^ ((1 - α) / 2))

/-- Global indirect utility on `ℝ³_+`. -/
noncomputable def fn29Indirect (α β : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  if w ≤ fn29CritWealth α β p then fn29IndirectCorner α β p w
  else fn29Const α p * fn29FullIncome β p w

/-- Critical utility `ū*(p) = v(p, w*(p))`. -/
noncomputable def fn29CritUtil (α β : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  2 * β ^ 2 * p 2 ^ 2 / ((1 - α) * p 1) * fn29Const α p

/-- Global expenditure function on `ℝ³_+` (for `p ≫ 0`). -/
noncomputable def fn29Exp (α β : ℝ) (p : Fin 3 → ℝ) (ub : ℝ) : ℝ :=
  if ub ≤ 0 then 0
  else if ub ≤ fn29CritUtil α β p then
    (ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2))) ^
      (2 / (1 + α))
  else ub / fn29Const α p - β ^ 2 * p 2 ^ 2 / p 1

/-- Global Hicksian demand on `ℝ³_+` (for `p ≫ 0`). -/
noncomputable def fn29Hicks (α β : ℝ) (p : Fin 3 → ℝ) (ub : ℝ) : Fin 3 → ℝ :=
  fn29Demand α β p (fn29Exp α β p ub)

/-- `C(p₁, p₃) > 0` for `α ∈ (0, 1)` and `p ≫ 0`. -/
theorem fn29Const_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : Fin 3 → ℝ}
    (hp : StrictlyPositive p) : 0 < fn29Const α p := by
  have h1 : 0 < 1 - α := by linarith
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 (hp 0)) _)
    (Real.rpow_pos_of_pos (div_pos h1 (hp 2)) _)

/-- The constant `K_c` is positive. -/
theorem fn29Kc_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    0 < 2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  positivity

/-- `w*(p) > 0` for `α ∈ (0, 1)`, `β > 0`, `p ≫ 0`. -/
theorem fn29CritWealth_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) : 0 < fn29CritWealth α β p := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have h0 := hp 0
  have h1' := hp 1
  have h2' := hp 2
  unfold fn29CritWealth
  positivity

/-- `ū*(p) > 0` for `α ∈ (0, 1)`, `β > 0`, `p ≫ 0`. -/
theorem fn29CritUtil_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) : 0 < fn29CritUtil α β p := by
  have h1 : 0 < 1 - α := by linarith
  have hC := fn29Const_pos hα0 hα1 hp
  have h1' := hp 1
  have h2' := hp 2
  unfold fn29CritUtil
  positivity

/-- The utility is nonnegative on `ℝ³_+`. -/
theorem fn29Utility_nonneg {α β : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hβ : 0 ≤ β)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant 3) : 0 ≤ fn29Utility α β x := by
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  have h2 : 0 ≤ x 2 := hx 2
  have hs : 0 ≤ Real.sqrt (x 1) := Real.sqrt_nonneg _
  have hy : 0 ≤ x 2 + 2 * β * Real.sqrt (x 1) := by positivity
  exact mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hy _)

/-- The utility is continuous on all of `ℝ³` for `0 ≤ α ≤ 1`. -/
theorem fn29Utility_continuous {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Continuous (fn29Utility α β) := by
  have h1 : 0 ≤ 1 - α := by linarith
  exact ((Real.continuous_rpow_const hα0).comp (continuous_apply 0)).mul
    ((Real.continuous_rpow_const h1).comp
      ((continuous_apply 2).add (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_apply 1)))))

/-- The utility is continuous on `ℝ³_+`. -/
theorem fn29Utility_continuousOn {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ContinuousOn (fn29Utility α β) (nonnegOrthant 3) :=
  (fn29Utility_continuous hα0 hα1).continuousOn

/-- The utility is weakly monotone on `ℝ³_+`. -/
theorem fn29Utility_monotone {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    PrefMonotone (nonnegOrthant 3) (utilityPref (fn29Utility α β)) := by
  intro x hx y hy hxy
  have h1 : 0 < 1 - α := by linarith
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hy0 : 0 ≤ y 0 := hy 0
  have hy1 : 0 ≤ y 1 := hy 1
  have hy2 : 0 ≤ y 2 := hy 2
  have hs : Real.sqrt (x 1) ≤ Real.sqrt (y 1) := Real.sqrt_le_sqrt (hxy 1).le
  have hA : x 0 ^ α < y 0 ^ α := Real.rpow_lt_rpow hx0 (hxy 0) hα0
  have hB : x 2 + 2 * β * Real.sqrt (x 1) ≤ y 2 + 2 * β * Real.sqrt (y 1) := by
    have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * β by positivity)
    linarith [hxy 2]
  have hC : (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) ≤
      (y 2 + 2 * β * Real.sqrt (y 1)) ^ (1 - α) :=
    Real.rpow_le_rpow (by positivity) hB h1.le
  have hy0' : 0 < y 0 := lt_of_le_of_lt hx0 (hxy 0)
  have hyg : 0 < y 2 + 2 * β * Real.sqrt (y 1) := by
    have hsy : 0 ≤ Real.sqrt (y 1) := Real.sqrt_nonneg _
    have hy2' : 0 < y 2 := lt_of_le_of_lt hx2 (hxy 2)
    positivity
  have hlt : fn29Utility α β x < fn29Utility α β y := by
    rcases (show 0 ≤ x 2 + 2 * β * Real.sqrt (x 1) by positivity).lt_or_eq with hxg | hxg
    · have hD : 0 < (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) :=
        Real.rpow_pos_of_pos hxg _
      exact mul_lt_mul hA hC hD (Real.rpow_nonneg hy0'.le _)
    · simp only [fn29Utility, ← hxg, Real.zero_rpow h1.ne', mul_zero]
      exact mul_pos (Real.rpow_pos_of_pos hy0' _) (Real.rpow_pos_of_pos hyg _)
  exact ⟨hlt.le, not_le.mpr hlt⟩

/-- The utility preference is locally nonsatiated on `ℝ³_+`. -/
theorem fn29Utility_lns {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    LocallyNonsatiated (nonnegOrthant 3) (utilityPref (fn29Utility α β)) := by
  intro x hx ε hε
  set c := ε / 4 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨x + fun _ => c, fun l => add_nonneg (hx l) hc0.le, ?_, ?_⟩
  · rw [euclidDist_add_const, abs_of_pos hc0]
    have hsqrt : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hcast : Real.sqrt ((3 : ℕ) : ℝ) * c ≤ 2 * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsqrt) hc0.le
    simp only [c] at hcast ⊢
    linarith
  · have hlt : fn29Utility α β x < fn29Utility α β (x + fun _ => c) := by
      have hx0 := hx 0
      have hx1 := hx 1
      have hx2 := hx 2
      have hs : 0 ≤ Real.sqrt (x 1) := Real.sqrt_nonneg _
      have hs' : Real.sqrt (x 1) ≤ Real.sqrt (x 1 + c) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1 : 0 < 1 - α := by linarith
      rcases hx0.lt_or_eq with hpos | hzero
      · have hA : x 0 ^ α < (x 0 + c) ^ α := Real.rpow_lt_rpow hx0 (by linarith) hα0
        have hB : (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) ≤
            (x 2 + c + 2 * β * Real.sqrt (x 1 + c)) ^ (1 - α) := by
          apply Real.rpow_le_rpow (by positivity) _ h1.le
          nlinarith
        have hnew : 0 < x 2 + c + 2 * β * Real.sqrt (x 1 + c) := by
          have hs'' : 0 ≤ Real.sqrt (x 1 + c) := Real.sqrt_nonneg _
          positivity
        simp only [fn29Utility, Pi.add_apply]
        rcases (show 0 ≤ x 2 + 2 * β * Real.sqrt (x 1) by positivity).lt_or_eq with hxg | hxg
        · have hC : 0 < (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) :=
            Real.rpow_pos_of_pos hxg _
          exact mul_lt_mul hA hB hC (Real.rpow_nonneg (by positivity) _)
        · rw [← hxg, Real.zero_rpow h1.ne', mul_zero]
          exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hnew _)
      · have hzero' : x 0 = 0 := hzero.symm
        simp only [fn29Utility, Pi.add_apply, hzero', zero_add, Real.zero_rpow hα0.ne', zero_mul]
        exact mul_pos (Real.rpow_pos_of_pos hc0 _) (Real.rpow_pos_of_pos (by positivity) _)
    exact ⟨hlt.le, not_le.mpr hlt⟩

/-- The square-root map is concave on `[0, ∞)`. -/
theorem fn29_sqrt_concave {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    θ * Real.sqrt a + (1 - θ) * Real.sqrt b ≤
      Real.sqrt (θ * a + (1 - θ) * b) := by
  have h1 : 0 ≤ 1 - θ := by linarith
  have hsq : (θ * Real.sqrt a + (1 - θ) * Real.sqrt b) ^ 2 ≤
      θ * a + (1 - θ) * b := by
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hθa : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 h1
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
      mul_nonneg hθa (sq_nonneg (Real.sqrt a - Real.sqrt b))]
  have hnn : 0 ≤ θ * Real.sqrt a + (1 - θ) * Real.sqrt b := by positivity
  nlinarith [Real.sq_sqrt (show 0 ≤ θ * a + (1 - θ) * b by positivity),
    Real.sqrt_nonneg (θ * a + (1 - θ) * b)]

/-- Strict concavity of the square-root map on `[0, ∞)` for distinct points. -/
theorem fn29_sqrt_strictConcave {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ * Real.sqrt a + (1 - θ) * Real.sqrt b <
      Real.sqrt (θ * a + (1 - θ) * b) := by
  have h1 : 0 < 1 - θ := by linarith
  have hsq : (θ * Real.sqrt a + (1 - θ) * Real.sqrt b) ^ 2 <
      θ * a + (1 - θ) * b := by
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hne : Real.sqrt a ≠ Real.sqrt b := fun h =>
      hab (by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    have hθa : 0 < θ * (1 - θ) := mul_pos hθ0 h1
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hnn : 0 ≤ θ * Real.sqrt a + (1 - θ) * Real.sqrt b := by
    have := Real.sqrt_nonneg a
    have := Real.sqrt_nonneg b
    positivity
  nlinarith [Real.sq_sqrt (show 0 ≤ θ * a + (1 - θ) * b by positivity),
    Real.sqrt_nonneg (θ * a + (1 - θ) * b)]

/-- Auxiliary facts for a bundle in the positive-utility set. -/
theorem fn29_pos_parts {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) {x : Fin 3 → ℝ}
    (hx : x ∈ nonnegOrthant 3) (hu : 0 < fn29Utility α β x) :
    0 < x 0 ∧ 0 < x 2 + 2 * β * Real.sqrt (x 1) := by
  have h1 : 0 < 1 - α := by linarith
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hs : 0 ≤ Real.sqrt (x 1) := Real.sqrt_nonneg _
  constructor
  · by_contra h
    push Not at h
    have hx0 : x 0 = 0 := le_antisymm h (hx 0)
    simp [fn29Utility, hx0, Real.zero_rpow hα0.ne'] at hu
  · by_contra h
    push Not at h
    have hxg : x 2 + 2 * β * Real.sqrt (x 1) = 0 := le_antisymm h (by positivity)
    simp [fn29Utility, hxg, Real.zero_rpow h1.ne'] at hu

/-- On the positive-utility set, the utility is strictly quasiconcave. -/
theorem fn29Utility_strictlyQuasiconcaveOn_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) :
    StrictlyQuasiconcaveOn {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x}
      (fn29Utility α β) := by
  have h1 : 0 < 1 - α := by linarith
  constructor
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    obtain ⟨hx0, hxg⟩ := fn29_pos_parts hα0 hα1 hβ hx.1 hx.2
    obtain ⟨hy0, hyg⟩ := fn29_pos_parts hα0 hα1 hβ hy.1 hy.2
    have hb' : 0 ≤ 1 - a := by linarith
    have hsc := fn29_sqrt_concave (hx.1 1) (hy.1 1) ha (show a ≤ 1 by linarith)
    refine ⟨?_, ?_⟩
    · intro l
      fin_cases l <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · exact add_nonneg (mul_nonneg ha (hx.1 0)) (mul_nonneg hb' (hy.1 0))
      · exact add_nonneg (mul_nonneg ha (hx.1 1)) (mul_nonneg hb' (hy.1 1))
      · exact add_nonneg (mul_nonneg ha (hx.1 2)) (mul_nonneg hb' (hy.1 2))
    · have hg : 0 < (a • x + (1 - a) • y) 2 + 2 * β * Real.sqrt ((a • x + (1 - a) • y) 1) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hS := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2 * β by positivity)
        have h1 : 0 ≤ a * (x 2 + 2 * β * Real.sqrt (x 1)) := mul_nonneg ha hxg.le
        have e : a * x 2 + (1 - a) * y 2 +
            2 * β * (a * Real.sqrt (x 1) + (1 - a) * Real.sqrt (y 1)) =
            a * (x 2 + 2 * β * Real.sqrt (x 1)) +
              (1 - a) * (y 2 + 2 * β * Real.sqrt (y 1)) := by ring
        have hpos : 0 < a * x 2 + (1 - a) * y 2 +
            2 * β * (a * Real.sqrt (x 1) + (1 - a) * Real.sqrt (y 1)) := by
          rw [e]
          rcases ha.lt_or_eq with ha' | ha'
          · rcases lt_or_eq_of_le (show a ≤ 1 by linarith) with ha1 | ha1
            · exact add_pos_of_nonneg_of_pos h1
                (mul_pos (show (0 : ℝ) < 1 - a by linarith) hyg)
            · simpa [ha1] using hxg
          · rw [ha'.symm, zero_mul, zero_add, sub_zero, one_mul]
            exact hyg
        linarith
      have h0 : 0 < (a • x + (1 - a) • y) 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases ha.lt_or_eq with ha' | ha'
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx0) (mul_nonneg hb' hy0.le)
        · rw [ha'.symm, zero_mul, zero_add, sub_zero, one_mul]
          exact hy0
      exact mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos hg _)
  · intro x hx y hy hxy θ hθ0 hθ1 t htx hty
    obtain ⟨hx0, hxg⟩ := fn29_pos_parts hα0 hα1 hβ hx.1 hx.2
    obtain ⟨hy0, hyg⟩ := fn29_pos_parts hα0 hα1 hβ hy.1 hy.2
    have hθ1' : 0 < 1 - θ := by linarith
    set z := θ • x + (1 - θ) • y with hz
    have hz0 : 0 < z 0 := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    have hsc := fn29_sqrt_concave (hx.1 1) (hy.1 1) hθ0.le hθ1.le
    have hzg : θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
        (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) ≤
        z 2 + 2 * β * Real.sqrt (z 1) := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hS := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2 * β by positivity)
      have e : θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
          (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) =
          θ * x 2 + (1 - θ) * y 2 +
            2 * β * (θ * Real.sqrt (x 1) + (1 - θ) * Real.sqrt (y 1)) := by ring
      rw [e]
      linarith
    have hzg0 : 0 < z 2 + 2 * β * Real.sqrt (z 1) := by
      have hpos : 0 < θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
          (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) :=
        add_pos_of_pos_of_nonneg (mul_pos hθ0 hxg) (mul_nonneg hθ1'.le hyg.le)
      linarith
    have hzpos : 0 < fn29Utility α β z :=
      mul_pos (Real.rpow_pos_of_pos hz0 _) (Real.rpow_pos_of_pos hzg0 _)
    rcases le_total t 0 with ht | ht0
    · exact ht.trans_lt hzpos
    · rcases ht0.lt_or_eq with htpos | htzero
      swap
      · rw [← htzero]
        exact hzpos
      have ht0 : 0 < t := htpos
      by_cases hpair : x 0 = y 0 ∧ x 2 + 2 * β * Real.sqrt (x 1) =
            y 2 + 2 * β * Real.sqrt (y 1)
      · -- Same `(x₁, x₃ + 2β√x₂)` but `x ≠ y` forces `x₂ ≠ y₂`; strict √ concavity applies.
        have h1ne : x 1 ≠ y 1 := by
          intro h1eq
          apply hxy
          funext l
          fin_cases l
          · simpa using hpair.1
          · simpa using h1eq
          · have h := hpair.2
            rw [h1eq] at h
            simpa using sub_eq_zero.mp (by linarith : x 2 - y 2 = 0)
        have hstrict := fn29_sqrt_strictConcave (hx.1 1) (hy.1 1) h1ne hθ0 hθ1
        have hz0' : z 0 = x 0 := by
          simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpair.1]
          ring
        have hzg' : z 2 + 2 * β * Real.sqrt (z 1) >
            x 2 + 2 * β * Real.sqrt (x 1) := by
          simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hS := mul_lt_mul_of_pos_left hstrict (show 0 < 2 * β by positivity)
          have heq : θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
              (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) =
              x 2 + 2 * β * Real.sqrt (x 1) := by
            rw [← hpair.2]
            ring
          linarith
        have hux : t ≤ x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) := htx
        have hpow : (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) <
            (z 2 + 2 * β * Real.sqrt (z 1)) ^ (1 - α) :=
          Real.rpow_lt_rpow hxg.le hzg' h1
        have hmul := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hx0 α)
        unfold fn29Utility
        rw [hz0']
        linarith
      · -- Distinct `(x₁, x₃ + 2β√x₂)`: strict quasiconcavity of Cobb-Douglas via `log`.
        have hlogx : Real.log t ≤ α * Real.log (x 0) +
            (1 - α) * Real.log (x 2 + 2 * β * Real.sqrt (x 1)) := by
          have hux : t ≤ x 0 ^ α * (x 2 + 2 * β * Real.sqrt (x 1)) ^ (1 - α) := htx
          have hlog := (Real.log_le_log_iff ht0 (by positivity)).2 hux
          rwa [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
            (Real.rpow_pos_of_pos hxg _).ne', Real.log_rpow hx0, Real.log_rpow hxg] at hlog
        have hlogy : Real.log t ≤ α * Real.log (y 0) +
            (1 - α) * Real.log (y 2 + 2 * β * Real.sqrt (y 1)) := by
          have huy : t ≤ y 0 ^ α * (y 2 + 2 * β * Real.sqrt (y 1)) ^ (1 - α) := hty
          have hlog := (Real.log_le_log_iff ht0 (by positivity)).2 huy
          rwa [Real.log_mul (Real.rpow_pos_of_pos hy0 _).ne'
            (Real.rpow_pos_of_pos hyg _).ne', Real.log_rpow hy0, Real.log_rpow hyg] at hlog
        have hma : 0 < θ * x 0 + (1 - θ) * y 0 := by positivity
        have hmb : 0 < θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
            (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1)) := by positivity
        have hlogz : α * Real.log (θ * x 0 + (1 - θ) * y 0) +
            (1 - α) * Real.log (θ * (x 2 + 2 * β * Real.sqrt (x 1)) +
              (1 - θ) * (y 2 + 2 * β * Real.sqrt (y 1))) > Real.log t := by
          by_cases h0ne : x 0 = y 0
          · have hgne : x 2 + 2 * β * Real.sqrt (x 1) ≠
                y 2 + 2 * β * Real.sqrt (y 1) := fun h => hpair ⟨h0ne, h⟩
            have hstrict_g := strictConcaveOn_log_Ioi.2 hxg hyg hgne hθ0 hθ1' (by ring)
            simp only [smul_eq_mul] at hstrict_g
            have hlogx' : Real.log t ≤ α * Real.log (y 0) +
                (1 - α) * Real.log (x 2 + 2 * β * Real.sqrt (x 1)) := by
              rwa [h0ne] at hlogx
            have hx' := mul_le_mul_of_nonneg_left hlogx' hθ0.le
            have hy' := mul_le_mul_of_nonneg_left hlogy hθ1'.le
            have hmul := mul_lt_mul_of_pos_left hstrict_g h1
            rw [h0ne, show θ * y 0 + (1 - θ) * y 0 = y 0 by ring]
            linarith only [hx', hy', hmul]
          · have hstrict_0 := strictConcaveOn_log_Ioi.2 hx0 hy0 h0ne hθ0 hθ1' (by ring)
            have hconc_g := strictConcaveOn_log_Ioi.concaveOn.2 hxg hyg hθ0.le hθ1'.le
              (by ring)
            simp only [smul_eq_mul] at hstrict_0 hconc_g
            have hx' := mul_le_mul_of_nonneg_left hlogx hθ0.le
            have hy' := mul_le_mul_of_nonneg_left hlogy hθ1'.le
            have h1' := mul_lt_mul_of_pos_left hstrict_0 hα0
            have h2' := mul_le_mul_of_nonneg_left hconc_g h1.le
            linarith only [hx', hy', h1', h2']
        have hlogz' : Real.log t < Real.log (z 0 ^ α *
            (z 2 + 2 * β * Real.sqrt (z 1)) ^ (1 - α)) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne'
            (Real.rpow_pos_of_pos hzg0 _).ne', Real.log_rpow hz0, Real.log_rpow hzg0]
          have h0le : θ * x 0 + (1 - θ) * y 0 ≤ z 0 := by
            simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
          have h0log := (Real.log_le_log_iff hma hz0).2 h0le
          have hglog := (Real.log_le_log_iff hmb hzg0).2 hzg
          have h0log' := mul_le_mul_of_nonneg_left h0log hα0.le
          have hglog' := mul_le_mul_of_nonneg_left hglog h1.le
          linarith only [hlogz, h0log', hglog']
        exact (Real.log_lt_log_iff ht0 hzpos).mp hlogz'

/-- The utility is quasiconcave on the whole `ℝ³_+`. -/
theorem fn29Utility_quasiconcaveOn {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    QuasiconcaveOn ℝ (nonnegOrthant 3) (fn29Utility α β) := by
  intro r
  rcases le_total r 0 with hr | hr
  · have hset : {x ∈ nonnegOrthant 3 | r ≤ fn29Utility α β x} = nonnegOrthant 3 := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hr.trans (fn29Utility_nonneg hα0.le hα1.le hβ.le h)⟩⟩
    rw [hset]
    exact convex_nonnegOrthant 3
  · rcases hr.lt_or_eq with hrpos | hrzero
    · intro x hx y hy a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      have hx' : x ∈ {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x} :=
        ⟨hx.1, lt_of_lt_of_le hrpos hx.2⟩
      have hy' : y ∈ {x ∈ nonnegOrthant 3 | 0 < fn29Utility α β x} :=
        ⟨hy.1, lt_of_lt_of_le hrpos hy.2⟩
      refine ⟨(convex_nonnegOrthant 3) hx.1 hy.1 ha hb hab, ?_⟩
      by_cases hxy : x = y
      · subst y
        have hax : a • x + (1 - a) • x = x := by
          rw [← add_smul, show a + (1 - a) = (1 : ℝ) by ring, one_smul]
        rw [hax]
        exact hx.2
      · rcases ha.lt_or_eq with ha' | ha'
        · rcases hb.lt_or_eq with hb' | hb'
          · exact ((fn29Utility_strictlyQuasiconcaveOn_pos hα0 hα1 hβ).2 x hx' y hy' hxy a ha'
              (show a < 1 by linarith) r hx.2 hy.2).le
          · have ha1 : a = 1 := by linarith
            rw [hb'.symm, ha1, one_smul, zero_smul, add_zero]
            exact hx.2
        · rw [ha'.symm, zero_smul, sub_zero, one_smul, zero_add]
          exact hy.2
    · subst r
      have hset : {x ∈ nonnegOrthant 3 | (0 : ℝ) ≤ fn29Utility α β x} = nonnegOrthant 3 := by
        ext x
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h =>
          ⟨h, fn29Utility_nonneg hα0.le hα1.le hβ.le h⟩⟩
      rw [hset]
      exact convex_nonnegOrthant 3

/-- The preference represented by `fn29Utility` is convex on `ℝ³_+`. -/
theorem fn29_prefConvex {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    PrefConvex (nonnegOrthant 3) (utilityPref (fn29Utility α β)) :=
  (prefConvex_iff_quasiconcaveOn (convex_nonnegOrthant 3)
    (representsOn_utilityPref _ _)).mpr (fn29Utility_quasiconcaveOn hα0 hα1 hβ)

end MWG.ClassicalDemand

