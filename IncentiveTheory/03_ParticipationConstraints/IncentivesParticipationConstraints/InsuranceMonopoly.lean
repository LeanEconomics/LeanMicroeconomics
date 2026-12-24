/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.RiskAverseAgent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Insurance contracts offered by a monopolist

Laffont and Martimort, Section 3.4.2, "Insurance Contracts" (pp. 116-121). An agent with wealth `w`
suffers a damage `d` with probability `θ₁` (low risk, probability `1 - ν`) or `θ₂ > θ₁` (high risk,
probability `ν`). The insurer is a risk-neutral monopolist.

* `InsuranceModel`, `InsuranceMenu`, `InsuranceModel.Feasible`: contracts in transfers with all four
  constraints (3.53)-(3.56).
* `claim_3_insurance_firstBest`: full insurance under complete information, which is not incentive
  compatible.
* `claim_3_insurance_optimal_iff`: a menu is optimal among all feasible menus iff it is the one
  given by the utility spread `spread`, the unique minimiser of a strictly convex function on `[0,
  D]`, `D = u(w) - u(w - d)`. The existence of the optimum, its uniqueness, the constraints
  neglected in the book and the range of the inverse utility are proved, not assumed.
* `equation_3_65`, `equation_3_66`, `equation_3_68`: the first-order condition, `spread > 0`, and
  the condition under which the participation constraint of the high-risk agent is slack.
* `equation_3_67`: the corrected approximation for a small difference in risks, as a limit.

Corrections. The displayed ratio on p. 117 is `U_ta/U_tn`, not `U_tn/U_ta`
(`claim_3_insurance_mrs`). The full insurance contracts satisfy `w - d + t_a = w - t_n`; the book
omits `w`. On p. 120 the difference `u(w - d) - u(w)`, twice, should be `u(w) - u(w - d)`, which is
positive. (3.67) lacks the factor `1/(θ₁ (1 - θ₁))` (`equation_3_67_printed_false`). In (3.59) and
(3.60) the multiplier `μ` should be multiplied by `θ₁` and `1 - θ₁` (`equation_3_59`).
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **Section 3.4.2** (Laffont-Martimort, pp. 116-117). The insurance model. -/
structure InsuranceModel where
  u : ℝ → ℝ
  u' : ℝ → ℝ
  w : ℝ
  d : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  ν : ℝ
  util : UtilityFn u u'
  d_pos : 0 < d
  θ₁_pos : 0 < θ₁
  θ_lt : θ₁ < θ₂
  θ₂_lt : θ₂ < 1
  ν_pos : 0 < ν
  ν_lt : ν < 1

/-- A menu: reimbursement `a` and premium `n` for the low-risk agent, `A` and `N` for the high-risk
agent. -/
structure InsuranceMenu where
  a : ℝ
  n : ℝ
  A : ℝ
  N : ℝ

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The expected utility of risk `θ` from the contract with reimbursement `x` and premium `y`. -/
def EU (θ x y : ℝ) : ℝ := θ * M.u (M.w - M.d + x) + (1 - θ) * M.u (M.w - y)

/-- The reservation utility: no insurance. -/
def res (θ : ℝ) : ℝ := θ * M.u (M.w - M.d) + (1 - θ) * M.u M.w

/-- The constraints (3.53)-(3.56). -/
def Feasible (m : InsuranceMenu) : Prop :=
  (M.EU M.θ₁ m.a m.n ≥ M.EU M.θ₁ m.A m.N ∧ M.EU M.θ₂ m.A m.N ≥ M.EU M.θ₂ m.a m.n) ∧
    M.EU M.θ₁ m.a m.n ≥ M.res M.θ₁ ∧ M.EU M.θ₂ m.A m.N ≥ M.res M.θ₂

/-- The insurer's expected profit. -/
def profit (m : InsuranceMenu) : ℝ :=
  (1 - M.ν) * (-M.θ₁ * m.a + (1 - M.θ₁) * m.n) + M.ν * (-M.θ₂ * m.A + (1 - M.θ₂) * m.N)

/-- The inverse `h` of the utility function. -/
noncomputable def h : ℝ → ℝ := Function.invFun M.u

/-- The derivative of `h`. -/
noncomputable def h' (y : ℝ) : ℝ := 1 / M.u' (M.h y)

/-- The utility loss from an uninsured damage, `u(w) - u(w - d)`. -/
def D : ℝ := M.u M.w - M.u (M.w - M.d)

variable {M}

theorem h_u (x : ℝ) : M.h (M.u x) = x := Function.leftInverse_invFun M.util.strictMono.injective x

/-- Every utility level below an attained one is attained: a strictly concave increasing function on
the line is unbounded below. -/
theorem exists_u {c y : ℝ} (hy : y ≤ M.u c) : ∃ x, x ≤ c ∧ M.u x = y := by
  have hp := M.util.pos c
  set x₀ := c + (y - M.u c) / M.u' c
  have h1 : M.u x₀ ≤ y := by
    have := M.util.le_tangent c x₀
    have e : M.u' c * (x₀ - c) = y - M.u c := by simp only [x₀]; field_simp; ring
    linarith
  have h2 : x₀ ≤ c := by
    have : (y - M.u c) / M.u' c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    simp only [x₀]; linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc h2 M.util.continuous.continuousOn ⟨h1, hy⟩
  exact ⟨x, hx.2, he⟩

theorem u_h {c y : ℝ} (hy : y ≤ M.u c) : M.u (M.h y) = y := by
  obtain ⟨x, -, rfl⟩ := exists_u hy
  rw [h_u]

theorem h'_pos (y : ℝ) : 0 < M.h' y := one_div_pos.2 (M.util.pos _)

theorem h_lt {c x y : ℝ} (hy : y ≤ M.u c) (hxy : x < y) : M.h x < M.h y := by
  rw [← M.util.strictMono.lt_iff_lt, u_h hy, u_h (hxy.le.trans hy)]; exact hxy

theorem h_le {c x y : ℝ} (hy : y ≤ M.u c) (hxy : x ≤ y) : M.h x ≤ M.h y := by
  rcases hxy.lt_or_eq with h | rfl
  · exact (h_lt hy h).le
  · exact le_rfl

theorem h'_lt {c x y : ℝ} (hy : y ≤ M.u c) (hxy : x < y) : M.h' x < M.h' y :=
  one_div_lt_one_div_of_lt (M.util.pos _) (M.util.anti (h_lt hy hxy))

/-- `h` is differentiable at every attained utility level, with derivative `1/u'(h y)`. -/
theorem h_deriv {c y : ℝ} (hy : y ≤ M.u c) : HasDerivAt M.h (M.h' y) y := by
  have hlt : y < M.u (c + 1) := hy.trans_lt (M.util.strictMono (by linarith))
  have hmono : StrictMonoOn M.h (Set.Iio (M.u (c + 1))) :=
    fun a _ b hb hab => h_lt (le_of_lt hb) hab
  have hc : ContinuousAt M.h y := by
    refine hmono.continuousAt_of_image_mem_nhds (Iio_mem_nhds hlt) ?_
    have : M.h '' Set.Iio (M.u (c + 1)) = Set.Iio (c + 1) := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        have := h_lt le_rfl ha
        rwa [h_u] at this
      · intro hx; exact ⟨M.u x, M.util.strictMono hx, h_u x⟩
    rw [this]
    refine Iio_mem_nhds ?_
    have := h_lt le_rfl hlt
    rwa [h_u] at this
  have := HasDerivAt.of_local_left_inverse hc (M.util.deriv (M.h y)) (M.util.pos _).ne'
    (by filter_upwards [Iio_mem_nhds hlt] with z hz using u_h (le_of_lt hz))
  rwa [← one_div] at this

/-- Strict Jensen inequality for `h`. -/
theorem h_jensen {c θ x y : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hx : x ≤ M.u c) (hy : y ≤ M.u c) :
    M.h (θ * x + (1 - θ) * y) ≤ θ * M.h x + (1 - θ) * M.h y ∧
      (x ≠ y → M.h (θ * x + (1 - θ) * y) < θ * M.h x + (1 - θ) * M.h y) := by
  obtain ⟨p, -, rfl⟩ := exists_u hx
  obtain ⟨q, -, rfl⟩ := exists_u hy
  obtain ⟨j1, j2⟩ := M.util.jensen h0 h1 p q
  rw [h_u, h_u]
  constructor
  · have := h_le le_rfl j1
    rwa [h_u] at this
  · intro hne
    have := h_lt le_rfl (j2 fun h => hne (by rw [h]))
    rwa [h_u] at this

theorem D_pos : 0 < M.D := sub_pos.2 (M.util.strictMono (by linarith [M.d_pos]))

theorem Δθ_pos : 0 < M.θ₂ - M.θ₁ := sub_pos.2 M.θ_lt

/-- **p. 117** (Laffont-Martimort). The low-risk agent has the higher reservation utility:
`res θ₁ - res θ₂ = Δθ D > 0`. -/
theorem claim_3_insurance_reservation : M.res M.θ₁ - M.res M.θ₂ = (M.θ₂ - M.θ₁) * M.D ∧
    M.res M.θ₂ < M.res M.θ₁ := by
  have e : M.res M.θ₁ - M.res M.θ₂ = (M.θ₂ - M.θ₁) * M.D := by unfold res D; ring
  exact ⟨e, by have := mul_pos M.Δθ_pos M.D_pos; linarith⟩

theorem res_le (θ : ℝ) (h0 : 0 ≤ θ) : M.res θ ≤ M.u M.w := by
  have := mul_nonneg h0 M.D_pos.le
  unfold res; unfold D at this; linarith

/-- **p. 117** (Laffont-Martimort). The marginal rate of substitution
`U_ta/U_tn = -(θ/(1 - θ)) u'(w - d + t_a)/u'(w - t_n)` is strictly decreasing in `θ`: the
Spence-Mirrlees property. (The book writes `U_tn/U_ta` for this ratio.) -/
theorem claim_3_insurance_mrs {x y : ℝ} : StrictAntiOn
    (fun θ => θ * M.u' (M.w - M.d + x) / (-((1 - θ) * M.u' (M.w - y)))) (Set.Ioo 0 1) := by
  intro s hs t ht hst
  have p := M.util.pos (M.w - M.d + x)
  have q := M.util.pos (M.w - y)
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  simp only [div_neg]
  rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_pos (mul_pos p q) (sub_pos.2 hst)
  nlinarith

/-- **Complete information** (Laffont-Martimort, p. 117). For an agent with known risk `θ`, the
unique most profitable contract that he accepts gives full insurance at the certainty equivalent of
his uninsured wealth, `w - d + t_a = w - t_n = h(res θ)`. Offered as a menu, the two contracts are
not incentive compatible: the high-risk agent prefers the contract of the low-risk agent. -/
theorem claim_3_insurance_firstBest :
    (∀ θ, 0 < θ → θ < 1 → ∀ x y, M.res θ ≤ M.EU θ x y →
      -θ * x + (1 - θ) * y ≤
        -θ * (M.h (M.res θ) - M.w + M.d) + (1 - θ) * (M.w - M.h (M.res θ)) ∧
      (-θ * (M.h (M.res θ) - M.w + M.d) + (1 - θ) * (M.w - M.h (M.res θ)) ≤
        -θ * x + (1 - θ) * y →
          M.w - M.d + x = M.h (M.res θ) ∧ M.w - y = M.h (M.res θ))) ∧
    M.EU M.θ₂ (M.h (M.res M.θ₂) - M.w + M.d) (M.w - M.h (M.res M.θ₂)) <
      M.EU M.θ₂ (M.h (M.res M.θ₁) - M.w + M.d) (M.w - M.h (M.res M.θ₁)) := by
  constructor
  · intro θ h0 h1 x y hr
    set c := max (M.w - M.d + x) (M.w - y)
    have b1 : M.u (M.w - M.d + x) ≤ M.u c := M.util.strictMono.monotone (le_max_left _ _)
    have b2 : M.u (M.w - y) ≤ M.u c := M.util.strictMono.monotone (le_max_right _ _)
    obtain ⟨j1, j2⟩ := h_jensen h0 h1 b1 b2
    rw [h_u, h_u] at j1 j2
    have b3 : M.EU θ x y ≤ M.u c := by
      unfold EU
      have := mul_le_mul_of_nonneg_left b1 h0.le
      have := mul_le_mul_of_nonneg_left b2 (sub_pos.2 h1).le
      linarith
    have j3 := h_le b3 hr
    change M.h (M.EU θ x y) ≤ _ at j1
    refine ⟨by linarith, fun he => ?_⟩
    have e : M.u (M.w - M.d + x) = M.u (M.w - y) := by
      by_contra hne
      have := j2 hne
      change M.h (M.EU θ x y) < _ at this
      linarith
    have e2 := M.util.strictMono.injective e
    have e3 : M.EU θ x y = M.u (M.w - y) := by unfold EU; rw [e]; ring
    rw [e3, h_u] at j3
    obtain rfl : x = M.d - y := by linarith
    constructor <;> linarith
  · have r1 := M.res_le M.θ₁ M.θ₁_pos.le
    have r2 := M.res_le M.θ₂ (M.θ₁_pos.trans M.θ_lt).le
    have e : ∀ θ z, M.EU θ (z - M.w + M.d) (M.w - z) = M.u z := by
      intro θ z
      unfold EU
      rw [show M.w - M.d + (z - M.w + M.d) = z by ring, sub_sub_cancel]; ring
    rw [e, e, u_h r1, u_h r2]
    exact claim_3_insurance_reservation.2

variable (M) in
/-- The expected wealth given to the agents, in terms of the spread `δ` between the low-risk agent's
utilities without and with an accident, when (3.57) and (3.58) bind. -/
noncomputable def cost (δ : ℝ) : ℝ :=
  (1 - M.ν) * (M.θ₁ * M.h (M.res M.θ₁ - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (M.res M.θ₁ +
    M.θ₁ * δ)) +
    M.ν * M.h (M.res M.θ₁ - (M.θ₂ - M.θ₁) * δ)

variable (M) in
/-- The derivative of `cost`. -/
noncomputable def cost' (δ : ℝ) : ℝ :=
  (1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) *
      (M.h' (M.res M.θ₁ + M.θ₁ * δ) - M.h' (M.res M.θ₁ - (1 - M.θ₁) * δ)) -
    M.ν * (M.θ₂ - M.θ₁) * M.h' (M.res M.θ₁ - (M.θ₂ - M.θ₁) * δ)

theorem args_le {δ : ℝ} (h0 : 0 ≤ δ) (hD : δ ≤ M.D) :
    M.res M.θ₁ - (1 - M.θ₁) * δ ≤ M.u M.w ∧ M.res M.θ₁ + M.θ₁ * δ ≤ M.u M.w ∧
      M.res M.θ₁ - (M.θ₂ - M.θ₁) * δ ≤ M.u M.w := by
  have h1 := M.res_le M.θ₁ M.θ₁_pos.le
  have h2 := mul_nonneg (sub_pos.2 (M.θ_lt.trans M.θ₂_lt)).le h0
  have h3 := mul_nonneg M.Δθ_pos.le h0
  have h4 := mul_le_mul_of_nonneg_left hD M.θ₁_pos.le
  have h5 : M.res M.θ₁ + M.θ₁ * M.D = M.u M.w := by unfold res D; ring
  exact ⟨by linarith, by linarith, by linarith⟩

theorem cost_deriv {δ : ℝ} (h0 : 0 ≤ δ) (hD : δ ≤ M.D) : HasDerivAt M.cost (M.cost' δ) δ := by
  obtain ⟨a1, a2, a3⟩ := args_le h0 hD
  have b1 := (h_deriv a1).comp δ (((hasDerivAt_id' δ).const_mul (1 - M.θ₁)).const_sub (M.res M.θ₁))
  have b2 := (h_deriv a2).comp δ (((hasDerivAt_id' δ).const_mul M.θ₁).const_add (M.res M.θ₁))
  have b3 := (h_deriv a3).comp δ
    (((hasDerivAt_id' δ).const_mul (M.θ₂ - M.θ₁)).const_sub (M.res M.θ₁))
  have := (((b1.const_mul M.θ₁).add (b2.const_mul (1 - M.θ₁))).const_mul (1 - M.ν)).add
    (b3.const_mul M.ν)
  refine HasDerivAt.congr_deriv this ?_
  unfold cost'; ring

theorem cost'_strictMono : StrictMonoOn M.cost' (Set.Icc 0 M.D) := by
  intro x hx y hy hxy
  obtain ⟨a1, a2, a3⟩ := args_le hx.1 hx.2
  obtain ⟨b1, b2, b3⟩ := args_le hy.1 hy.2
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t3 := M.Δθ_pos
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have c1 := h'_lt a1 (show M.res M.θ₁ - (1 - M.θ₁) * y < M.res M.θ₁ - (1 - M.θ₁) * x by
    linarith [mul_lt_mul_of_pos_left hxy t2])
  have c2 := h'_lt b2 (show M.res M.θ₁ + M.θ₁ * x < M.res M.θ₁ + M.θ₁ * y by
    linarith [mul_lt_mul_of_pos_left hxy t1])
  have c3 := h'_lt a3 (show M.res M.θ₁ - (M.θ₂ - M.θ₁) * y < M.res M.θ₁ - (M.θ₂ - M.θ₁) * x by
    linarith [mul_lt_mul_of_pos_left hxy t3])
  have p1 : 0 < (1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) := by positivity
  have p2 : 0 < M.ν * (M.θ₂ - M.θ₁) := by positivity
  have q1 := mul_lt_mul_of_pos_left (sub_lt_sub c2 c1) p1
  have q2 := mul_lt_mul_of_pos_left c3 p2
  unfold cost'
  linarith

theorem cost_continuousOn : ContinuousOn M.cost (Set.Icc 0 M.D) := fun _ hx =>
  (cost_deriv hx.1 hx.2).continuousAt.continuousWithinAt

theorem cost_strictConvex : StrictConvexOn ℝ (Set.Icc 0 M.D) M.cost := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) cost_continuousOn ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(cost_deriv hx.1.le hx.2.le).deriv, (cost_deriv hy.1.le hy.2.le).deriv]
  exact cost'_strictMono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

/-- The strictly convex cost has a unique minimiser on `[0, D]`. -/
theorem exists_spread : ∃ δ, (0 ≤ δ ∧ δ ≤ M.D) ∧ ∀ x, 0 ≤ x → x ≤ M.D → x ≠ δ →
    M.cost δ < M.cost x := by
  obtain ⟨δ, hδ, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, M.D_pos.le⟩
    (M.cost_continuousOn)
  refine ⟨δ, hδ, fun x h0 h1 hne => lt_of_le_of_ne (hmin ⟨h0, h1⟩) fun he => ?_⟩
  have hs := cost_strictConvex.2 hδ (show x ∈ Set.Icc 0 M.D from ⟨h0, h1⟩) hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm : M.cost δ ≤ M.cost ((1 / 2 : ℝ) • δ + (1 / 2 : ℝ) • x) :=
    hmin ⟨by simp only [smul_eq_mul]; linarith [hδ.1], by simp only [smul_eq_mul]; linarith [hδ.2]⟩
  simp only [smul_eq_mul] at hs hm
  linarith

variable (M) in
/-- The second-best utility spread of the low-risk agent, `Δu^SB` in the book. -/
noncomputable def spread : ℝ := Classical.choose M.exists_spread

theorem spread_mem : 0 ≤ M.spread ∧ M.spread ≤ M.D := (Classical.choose_spec M.exists_spread).1

theorem spread_min {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ M.D) :
    M.cost M.spread ≤ M.cost x ∧ (M.cost x ≤ M.cost M.spread → x = M.spread) := by
  have h := (Classical.choose_spec M.exists_spread).2 x h0 h1
  change x ≠ M.spread → M.cost M.spread < M.cost x at h
  constructor
  · rcases eq_or_ne x M.spread with e | e
    · rw [e]
    · exact (h e).le
  · intro hle; by_contra e; exact absurd (h e) (not_lt.2 hle)

/-- **(3.66)** (Laffont-Martimort, p. 120). The low-risk agent bears some risk: `spread > 0`. -/
theorem equation_3_66 : 0 < M.spread := by
  refine lt_of_le_of_ne M.spread_mem.1 fun he => ?_
  have hd := cost_deriv (M := M) le_rfl M.D_pos.le
  have hneg : M.cost' 0 < 0 := by
    have : 0 < M.ν * (M.θ₂ - M.θ₁) * M.h' (M.res M.θ₁) :=
      mul_pos (mul_pos M.ν_pos M.Δθ_pos) (h'_pos _)
    unfold cost'
    simp only [mul_zero, add_zero, sub_zero, sub_self]
    linarith
  obtain ⟨x, hx, hlt⟩ : ∃ x, x ∈ Set.Ioo 0 M.D ∧ M.cost x < M.cost 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
    have h2 := (h1.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsGT M.D_pos)
    obtain ⟨x, h3, h4⟩ := h2.exists
    refine ⟨x, h4, ?_⟩
    rw [slope_def_field, sub_zero, div_lt_iff₀ h4.1, zero_mul] at h3
    linarith
  have := (spread_min hx.1.le hx.2.le).1
  rw [← he] at this
  linarith

/-- **(3.65)** (Laffont-Martimort, p. 119). When the participation constraint of the high-risk agent
is slack, `spread < D`, the spread solves the first-order condition of the book. -/
theorem equation_3_65 (h : M.spread < M.D) :
    M.ν * (M.θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
        M.h' (-(M.θ₂ - M.θ₁) * M.spread + M.res M.θ₁) =
      M.h' (M.res M.θ₁ + M.θ₁ * M.spread) - M.h' (M.res M.θ₁ - (1 - M.θ₁) * M.spread) := by
  have h0 := M.equation_3_66
  have hl : IsLocalMin M.cost M.spread := by
    filter_upwards [Ioo_mem_nhds h0 h] with x hx using (spread_min hx.1.le hx.2.le).1
  have e := hl.hasDerivAt_eq_zero (cost_deriv h0.le h.le)
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  unfold cost' at e
  rw [show -(M.θ₂ - M.θ₁) * M.spread + M.res M.θ₁ = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread by ring]
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linarith

/-- **(3.68)** (Laffont-Martimort, p. 120). The participation constraint of the high-risk agent is
slack at the optimum, `spread < D`, iff
`ν Δθ/((1 - ν) θ₁ (1 - θ₁)) h'(θ₂ u(w - d) + (1 - θ₂) u(w)) < h'(u(w)) - h'(u(w - d))`. -/
theorem equation_3_68 : M.spread < M.D ↔
    M.ν * (M.θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
        M.h' (M.θ₂ * M.u (M.w - M.d) + (1 - M.θ₂) * M.u M.w) <
      M.h' (M.u M.w) - M.h' (M.u (M.w - M.d)) := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have hD := M.D_pos
  have e1 : M.res M.θ₁ + M.θ₁ * M.D = M.u M.w := by unfold res D; ring
  have e2 : M.res M.θ₁ - (1 - M.θ₁) * M.D = M.u (M.w - M.d) := by unfold res D; ring
  have e3 : M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.D =
      M.θ₂ * M.u (M.w - M.d) + (1 - M.θ₂) * M.u M.w := by unfold res D; ring
  have key : 0 < M.cost' M.D ↔ M.ν * (M.θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
        M.h' (M.θ₂ * M.u (M.w - M.d) + (1 - M.θ₂) * M.u M.w) <
      M.h' (M.u M.w) - M.h' (M.u (M.w - M.d)) := by
    unfold cost'
    rw [e1, e2, e3, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), sub_pos]
    constructor <;> intro h <;> linarith
  rw [← key]
  constructor
  · intro h
    have h0 := M.equation_3_66
    have hl : IsLocalMin M.cost M.spread := by
      filter_upwards [Ioo_mem_nhds h0 h] with x hx using (spread_min hx.1.le hx.2.le).1
    have e := hl.hasDerivAt_eq_zero (cost_deriv h0.le h.le)
    rw [← e]
    exact cost'_strictMono ⟨h0.le, h.le⟩ ⟨hD.le, le_rfl⟩ h
  · intro hpos
    refine lt_of_le_of_ne M.spread_mem.2 fun he => ?_
    have hd := cost_deriv (M := M) hD.le le_rfl
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (s := Set.Iio M.D) _ fun y hy => ne_of_lt hy)
    have h2 := (h1.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT hD)
    obtain ⟨x, h3, h4⟩ := h2.exists
    rw [slope_def_field] at h3
    have h5 : M.cost x < M.cost M.D := by
      have h6 : x - M.D < 0 := sub_neg.2 h4.2
      by_contra hc
      exact absurd h3 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) h6.le))
    have := (spread_min h4.1.le h4.2.le).1
    rw [he] at this
    linarith

variable (M) in
/-- The second-best menu, for the spread `δ = spread`: utilities `res θ₁ - (1 - θ₁) δ` and
`res θ₁ + θ₁ δ` for the low-risk agent, and full insurance at `res θ₁ - Δθ δ` for the high-risk
agent. -/
noncomputable def sbMenu : InsuranceMenu :=
  ⟨M.h (M.res M.θ₁ - (1 - M.θ₁) * M.spread) - M.w + M.d, M.w - M.h (M.res M.θ₁ + M.θ₁ * M.spread),
    M.h (M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread) - M.w + M.d,
    M.w - M.h (M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread)⟩

/-- **(3.58), (3.63), (3.64), (3.66)** (Laffont-Martimort, pp. 119-120): the utilities of the
second-best menu. The high-risk agent is fully insured. -/
theorem sbMenu_utilities :
    M.u (M.w - M.d + M.sbMenu.a) = M.res M.θ₁ - (1 - M.θ₁) * M.spread ∧
    M.u (M.w - M.sbMenu.n) = M.res M.θ₁ + M.θ₁ * M.spread ∧
    M.u (M.w - M.d + M.sbMenu.A) = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread ∧
    M.u (M.w - M.sbMenu.N) = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread := by
  obtain ⟨a1, a2, a3⟩ := args_le M.spread_mem.1 M.spread_mem.2
  have e : ∀ z, M.w - M.d + (z - M.w + M.d) = z := fun z => by ring
  unfold sbMenu
  simp only [e, sub_sub_cancel]
  exact ⟨u_h a1, u_h a2, u_h a3, u_h a3⟩

/-- **The constraints at the second-best menu** (Laffont-Martimort, pp. 119-120). The menu is
feasible; the low-risk participation constraint and the high-risk incentive constraint bind, the
low-risk incentive constraint is slack, and the high-risk participation constraint binds iff `spread
= D`. -/
theorem sbMenu_feasible : M.Feasible M.sbMenu ∧
    M.EU M.θ₁ M.sbMenu.a M.sbMenu.n = M.res M.θ₁ ∧
    M.EU M.θ₂ M.sbMenu.A M.sbMenu.N = M.EU M.θ₂ M.sbMenu.a M.sbMenu.n ∧
    M.EU M.θ₁ M.sbMenu.A M.sbMenu.N < M.EU M.θ₁ M.sbMenu.a M.sbMenu.n ∧
    (M.EU M.θ₂ M.sbMenu.A M.sbMenu.N = M.res M.θ₂ ↔ M.spread = M.D) := by
  obtain ⟨e1, e2, e3, e4⟩ := M.sbMenu_utilities
  obtain ⟨m1, m2⟩ := M.spread_mem
  have hr := M.claim_3_insurance_reservation.1
  have hp := mul_pos M.Δθ_pos M.equation_3_66
  have hq := mul_le_mul_of_nonneg_left m2 M.Δθ_pos.le
  have f1 : M.EU M.θ₁ M.sbMenu.a M.sbMenu.n = M.res M.θ₁ := by unfold EU; rw [e1, e2]; ring
  have f2 : M.EU M.θ₂ M.sbMenu.a M.sbMenu.n = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread := by
    unfold EU; rw [e1, e2]; ring
  have f3 : ∀ θ, M.EU θ M.sbMenu.A M.sbMenu.N = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread := by
    intro θ; unfold EU; rw [e3, e4]; ring
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, f1, by rw [f3, f2], by rw [f3, f1]; linarith, ?_⟩
  · rw [f3, f1]; linarith
  · rw [f3, f2]
  · rw [f1]
  · rw [f3]; linarith
  · rw [f3]
    constructor
    · intro h; exact mul_left_cancel₀ M.Δθ_pos.ne' (by linarith)
    · intro h; rw [h]; linarith

/-- The cost of a spread for the low-risk contract alone. -/
theorem low_cost_mono {δ : ℝ} (h0 : 0 ≤ δ) {c V η : ℝ} (hV : M.res M.θ₁ ≤ V)
    (h1 : V - (1 - M.θ₁) * η ≤ M.u c) (h2 : V + M.θ₁ * η ≤ M.u c) (hη : δ ≤ η) :
    M.θ₁ * M.h (M.res M.θ₁ - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (M.res M.θ₁ + M.θ₁ * δ) ≤
      M.θ₁ * M.h (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * M.h (V + M.θ₁ * η) ∧
    (M.θ₁ * M.h (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * M.h (V + M.θ₁ * η) ≤
      M.θ₁ * M.h (M.res M.θ₁ - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (M.res M.θ₁ + M.θ₁ * δ) →
        V = M.res M.θ₁ ∧ η = δ) := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have hc : ∀ x ≤ M.u c, ∀ y ≤ M.u c, M.h y + M.h' y * (x - y) ≤ M.h x ∧
      (x ≠ y → M.h y + M.h' y * (x - y) < M.h x) := by
    intro x hx y hy
    obtain ⟨p, -, rfl⟩ := exists_u hx
    obtain ⟨q, -, rfl⟩ := exists_u hy
    unfold h'
    rw [h_u, h_u]
    have hq := M.util.pos q
    have e : ∀ z, q + 1 / M.u' q * z = q + z / M.u' q := fun z => by ring
    rw [e]
    constructor
    · have := M.util.le_tangent q p
      have h3 : (M.u p - M.u q) / M.u' q ≤ p - q := by rw [div_le_iff₀ hq]; linarith
      linarith
    · intro hne
      have := M.util.lt_tangent (q := q) (x := p) fun h => hne (by rw [h])
      have h3 : (M.u p - M.u q) / M.u' q < p - q := by rw [div_lt_iff₀ hq]; linarith
      linarith
  set x := M.res M.θ₁ - (1 - M.θ₁) * δ with hx
  set y := M.res M.θ₁ + M.θ₁ * δ with hy
  have hxy : x ≤ y := by rw [hx, hy]; linarith
  have ay : y ≤ M.u c := by
    have := mul_le_mul_of_nonneg_left hη t1.le
    linarith
  have ax : x ≤ M.u c := hxy.trans ay
  obtain ⟨c1, c2⟩ := hc _ h1 x ax
  obtain ⟨c3, c4⟩ := hc _ h2 y ay
  have hh : M.h' x ≤ M.h' y := by
    rcases hxy.lt_or_eq with h | h
    · exact (h'_lt ay h).le
    · rw [h]
  have px := M.h'_pos x
  have py := M.h'_pos y
  have w0 : 0 ≤ V - M.res M.θ₁ := sub_nonneg.2 hV
  have w1 : 0 ≤ η - δ := sub_nonneg.2 hη
  have lin : M.θ₁ * (M.h' x * (V - (1 - M.θ₁) * η - x)) + (1 - M.θ₁) * (M.h' y * (V +
    M.θ₁ * η - y)) =
      (M.θ₁ * M.h' x + (1 - M.θ₁) * M.h' y) * (V - M.res M.θ₁) +
        M.θ₁ * (1 - M.θ₁) * ((M.h' y - M.h' x) * (η - δ)) := by rw [hx, hy]; ring
  have q0 : 0 < M.θ₁ * M.h' x + (1 - M.θ₁) * M.h' y := by positivity
  have q1 := mul_nonneg q0.le w0
  have q2 := mul_nonneg (mul_pos t1 t2).le (mul_nonneg (sub_nonneg.2 hh) w1)
  have d1 := mul_le_mul_of_nonneg_left c1 t1.le
  have d3 := mul_le_mul_of_nonneg_left c3 t2.le
  refine ⟨by linarith, fun he => ?_⟩
  have f1 : V - (1 - M.θ₁) * η = x := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (c2 hne) t1
    linarith
  have f2 : V + M.θ₁ * η = y := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (c4 hne) t2
    linarith
  constructor
  · rw [hx] at f1; rw [hy] at f2; linear_combination M.θ₁ * f1 + (1 - M.θ₁) * f2
  · rw [hx] at f1; rw [hy] at f2; linear_combination f2 - f1

/-- **The optimal insurance menu** (Laffont-Martimort, pp. 118-120). A menu maximises the insurer's
expected profit among **all** menus satisfying (3.53)-(3.56) iff it is `sbMenu`: full insurance for
the high-risk agent, partial insurance, with utility spread `spread`, for the low-risk agent. The
optimum exists and is unique, whether or not (3.68) holds. -/
theorem claim_3_insurance_optimal_iff {m : InsuranceMenu} :
    IsBest M.Feasible M.profit m ↔ m = M.sbMenu := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t3 := M.Δθ_pos
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have t6 := t1.trans M.θ_lt
  have hD := M.D_pos
  set R := M.res M.θ₁ with hR
  have hr := M.claim_3_insurance_reservation.1
  have pay : ∀ m, M.profit m = (1 - M.ν) * (M.w - M.θ₁ * M.d) + M.ν * (M.w - M.θ₂ * M.d) -
      ((1 - M.ν) * (M.θ₁ * (M.w - M.d + m.a) + (1 - M.θ₁) * (M.w - m.n)) +
        M.ν * (M.θ₂ * (M.w - M.d + m.A) + (1 - M.θ₂) * (M.w - m.N))) := by
    intro m; unfold profit; ring
  have hsb : M.profit M.sbMenu =
      (1 - M.ν) * (M.w - M.θ₁ * M.d) + M.ν * (M.w - M.θ₂ * M.d) - M.cost M.spread := by
    rw [pay]; unfold sbMenu cost; ring
  have key : ∀ m, M.Feasible m → M.profit m ≤ M.profit M.sbMenu ∧
      (M.profit M.sbMenu ≤ M.profit m → m = M.sbMenu) := by
    rintro ⟨a, n, A, N⟩ ⟨⟨-, hIC⟩, hL, hH⟩
    simp only at hIC hL hH
    set c := max (max (M.w - M.d + a) (M.w - n)) (max (M.w - M.d + A) (M.w - N)) with hc
    have mono := M.util.strictMono.monotone
    have b1 : M.u (M.w - M.d + a) ≤ M.u c := mono ((le_max_left _ _).trans (le_max_left _ _))
    have b2 : M.u (M.w - n) ≤ M.u c := mono ((le_max_right _ _).trans (le_max_left _ _))
    have b3 : M.u (M.w - M.d + A) ≤ M.u c := mono ((le_max_left _ _).trans (le_max_right _ _))
    have b4 : M.u (M.w - N) ≤ M.u c := mono ((le_max_right _ _).trans (le_max_right _ _))
    set V := M.EU M.θ₁ a n with hV
    set η := M.u (M.w - n) - M.u (M.w - M.d + a) with hη
    have v1 : M.u (M.w - M.d + a) = V - (1 - M.θ₁) * η := by rw [hV, hη]; unfold EU; ring
    have v2 : M.u (M.w - n) = V + M.θ₁ * η := by rw [hV, hη]; unfold EU; ring
    have v3 : M.EU M.θ₂ a n = V - (M.θ₂ - M.θ₁) * η := by rw [hV, hη]; unfold EU; ring
    -- the high-risk contract
    have w3 : M.EU M.θ₂ A N ≤ M.u c := by
      unfold EU
      have := mul_le_mul_of_nonneg_left b3 t6.le
      have := mul_le_mul_of_nonneg_left b4 (sub_pos.2 M.θ₂_lt).le
      linarith
    obtain ⟨j1, j2⟩ := h_jensen t6 M.θ₂_lt b3 b4
    rw [h_u, h_u] at j1 j2
    change M.h (M.EU M.θ₂ A N) ≤ _ at j1
    change _ → M.h (M.EU M.θ₂ A N) < _ at j2
    -- the projection of the spread on `[0, D]`
    obtain ⟨δ, d0, d1, low, high⟩ : ∃ δ, 0 ≤ δ ∧ δ ≤ M.D ∧
        ((M.θ₁ * M.h (R - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (R + M.θ₁ * δ) ≤
          M.θ₁ * (M.w - M.d + a) + (1 - M.θ₁) * (M.w - n)) ∧
        (M.θ₁ * (M.w - M.d + a) + (1 - M.θ₁) * (M.w - n) ≤
          M.θ₁ * M.h (R - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (R + M.θ₁ * δ) → V = R ∧ η = δ)) ∧
        R - (M.θ₂ - M.θ₁) * δ ≤ M.EU M.θ₂ A N := by
      have ha : M.w - M.d + a = M.h (V - (1 - M.θ₁) * η) := by rw [← v1, h_u]
      have hn : M.w - n = M.h (V + M.θ₁ * η) := by rw [← v2, h_u]
      rw [v1] at b1
      rw [v2] at b2
      rcases le_total η 0 with h | h
      · refine ⟨0, le_rfl, hD.le, ?_, ?_⟩
        · have hVc : V ≤ M.u c := by
            have e : V = M.θ₁ * (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * (V + M.θ₁ * η) := by ring
            rw [e]
            have := mul_le_mul_of_nonneg_left b1 t1.le
            have := mul_le_mul_of_nonneg_left b2 t2.le
            linarith
          obtain ⟨k1, k2⟩ := h_jensen t1 (M.θ_lt.trans M.θ₂_lt) b1 b2
          rw [show M.θ₁ * (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * (V + M.θ₁ * η) = V by ring] at k1 k2
          have k3 := h_le hVc hL
          rw [ha, hn]
          simp only [mul_zero, sub_zero, add_zero]
          refine ⟨by linarith, fun he => ?_⟩
          have k4 : η = 0 := by
            by_contra hne
            have := k2 fun h => hne (by linear_combination -h)
            linarith
          refine ⟨le_antisymm (not_lt.1 fun hlt => ?_) hL, k4⟩
          have := h_lt hVc hlt
          linarith
        · have := mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 t3.le)
          rw [v3] at hIC
          linarith
      · rcases le_total η M.D with h' | h'
        · refine ⟨η, h, h', ?_, by rw [v3] at hIC; linarith⟩
          have := low_cost_mono h hL b1 b2 le_rfl
          rw [ha, hn]; exact this
        · refine ⟨M.D, hD.le, le_rfl, ?_, by linarith⟩
          have := low_cost_mono hD.le hL b1 b2 h'
          rw [ha, hn]; exact this
    have g1 := h_le w3 high
    obtain ⟨s1, s2⟩ := spread_min d0 d1
    have g2 := mul_le_mul_of_nonneg_left low.1 t4.le
    have g3 := mul_le_mul_of_nonneg_left (g1.trans j1) t5.le
    have ecost : M.cost δ = (1 - M.ν) * (M.θ₁ * M.h (R - (1 - M.θ₁) * δ) +
        (1 - M.θ₁) * M.h (R + M.θ₁ * δ)) + M.ν * M.h (R - (M.θ₂ - M.θ₁) * δ) := rfl
    rw [hsb, pay]
    simp only
    refine ⟨by linarith, fun he => ?_⟩
    have e1 := s2 (by linarith)
    obtain ⟨e2, e3⟩ := low.2 (le_of_mul_le_mul_left (by linarith) t4)
    have e4 : M.θ₂ * (M.w - M.d + A) + (1 - M.θ₂) * (M.w - N) ≤ M.h (R - (M.θ₂ - M.θ₁) * δ) :=
      le_of_mul_le_mul_left (by linarith) t5
    have e5 : M.u (M.w - M.d + A) = M.u (M.w - N) := by
      by_contra hne
      have := j2 hne
      linarith
    have e6 : M.EU M.θ₂ A N = M.u (M.w - N) := by unfold EU; rw [e5]; ring
    have e7 := M.util.strictMono.injective e5
    rw [e6, h_u] at g1
    have e8 : M.w - N = M.h (R - (M.θ₂ - M.θ₁) * δ) := by
      refine le_antisymm ?_ g1
      rw [e7] at e4; linarith
    have e9 : M.w - M.d + a = M.h (R - (1 - M.θ₁) * δ) := by
      rw [← h_u (M := M) (M.w - M.d + a), v1, e2, e3]
    have e10 : M.w - n = M.h (R + M.θ₁ * δ) := by rw [← h_u (M := M) (M.w - n), v2, e2, e3]
    unfold sbMenu
    rw [← e1]
    simp only [InsuranceMenu.mk.injEq]
    exact ⟨by rw [← e9]; ring, by rw [← e10]; ring, by rw [← e8, ← e7]; ring, by rw [← e8]; ring⟩
  constructor
  · intro h'; exact (key m h'.1).2 (h'.2 _ M.sbMenu_feasible.1)
  · rintro rfl; exact ⟨M.sbMenu_feasible.1, fun m' h => (key m' h).1⟩

/-- **When (3.68) fails** (Laffont-Martimort, p. 120), the participation constraints of both types
and the incentive constraint of the high-risk agent bind, and `spread = u(w) - u(w - d)`: the
low-risk agent gets no insurance at all. -/
theorem claim_3_insurance_corner (hD : M.spread = M.D) :
    M.sbMenu.a = 0 ∧ M.sbMenu.n = 0 ∧ M.EU M.θ₂ M.sbMenu.A M.sbMenu.N = M.res M.θ₂ := by
  obtain ⟨e1, e2, -, -⟩ := M.sbMenu_utilities
  have f1 : M.res M.θ₁ + M.θ₁ * M.D = M.u M.w := by unfold res D; ring
  have f2 : M.res M.θ₁ - (1 - M.θ₁) * M.D = M.u (M.w - M.d) := by unfold res D; ring
  rw [hD, f2] at e1
  rw [hD, f1] at e2
  have g1 := M.util.strictMono.injective e1
  have g2 := M.util.strictMono.injective e2
  exact ⟨by linarith, by linarith, M.sbMenu_feasible.2.2.2.2.2 hD⟩

/-- Both regimes occur, for every utility function, wealth, damage and pair of risks: (3.68) holds
for some proportion of high risks and fails for another. -/
theorem claim_3_insurance_regimes {u u' : ℝ → ℝ} (hu : UtilityFn u u') {w d θ₁ θ₂ : ℝ} (hd : 0 < d)
    (h1 : 0 < θ₁) (h2 : θ₁ < θ₂) (h3 : θ₂ < 1) :
    (∃ ν : ℝ, ∃ (a : 0 < ν) (b : ν < 1),
      (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).spread <
        (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).D) ∧
    ∃ ν : ℝ, ∃ (a : 0 < ν) (b : ν < 1),
      (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).spread =
        (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).D := by
  let M₀ : InsuranceModel := ⟨u, u', w, d, θ₁, θ₂, 1 / 2, hu, hd, h1, h2, h3, by norm_num,
    by norm_num⟩
  set x := (θ₂ - θ₁) / (θ₁ * (1 - θ₁)) * M₀.h' (θ₂ * u (w - d) + (1 - θ₂) * u w) with hx
  set r := M₀.h' (u w) - M₀.h' (u (w - d)) with hr
  have t2 : 0 < 1 - θ₁ := by linarith
  have x0 : 0 < x := mul_pos (div_pos (by linarith) (mul_pos h1 t2)) (M₀.h'_pos _)
  have r0 : 0 < r := sub_pos.2 (h'_lt (M := M₀) (c := w) le_rfl (hu.strictMono (by linarith)))
  have gen : ∀ q : ℝ, 0 < q → ∃ ν : ℝ, ∃ (_ : 0 < ν) (_ : ν < 1), ν / (1 - ν) = q := by
    intro q hq
    refine ⟨q / (1 + q), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
    field_simp; ring
  have crit : ∀ ν (a : 0 < ν) (b : ν < 1),
      (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).spread <
        (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).D ↔
      ν / (1 - ν) * x < r := by
    intro ν a b
    rw [equation_3_68]
    have hν : 0 < 1 - ν := by linarith
    change ν * (θ₂ - θ₁) / ((1 - ν) * θ₁ * (1 - θ₁)) * M₀.h' (θ₂ * u (w - d) +
      (1 - θ₂) * u w) < r ↔ _
    have e : ν * (θ₂ - θ₁) / ((1 - ν) * θ₁ * (1 - θ₁)) * M₀.h' (θ₂ * u (w - d) + (1 - θ₂) * u w) =
        ν / (1 - ν) * x := by rw [hx]; field_simp
    rw [e]
  constructor
  · obtain ⟨ν, a, b, e⟩ := gen (r / (2 * x)) (by positivity)
    refine ⟨ν, a, b, (crit ν a b).2 ?_⟩
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos r0 x0]
  · obtain ⟨ν, a, b, e⟩ := gen (r / x) (by positivity)
    refine ⟨ν, a, b, le_antisymm (spread_mem).2 (not_lt.1 fun h => ?_)⟩
    have := (crit ν a b).1 h
    rw [e, div_mul_cancel₀ _ x0.ne'] at this
    exact lt_irrefl _ this

/-- **(3.59)-(3.62)** (Laffont-Martimort, p. 119), corrected. When the participation constraint of
the high-risk agent is slack, the second-best utilities satisfy the first-order conditions with the
multipliers `l = ν h'(ū) > 0` of (3.57) and `m = ν h'(ū) + (1 - ν)(θ₁ h'(u_a) + (1 - θ₁) h'(u_n)) >
0` of (3.58). In (3.59) and (3.60) the book prints `μ` where `θ₁ μ` and `(1 - θ₁) μ` are needed. -/
theorem equation_3_59 (h : M.spread < M.D) :
    let ua := M.res M.θ₁ - (1 - M.θ₁) * M.spread
    let un := M.res M.θ₁ + M.θ₁ * M.spread
    let ub := M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread
    let l := M.ν * M.h' ub
    let m := M.ν * M.h' ub + (1 - M.ν) * (M.θ₁ * M.h' ua + (1 - M.θ₁) * M.h' un)
    0 < l ∧ 0 < m ∧
      -M.θ₁ * (1 - M.ν) * M.h' ua - M.θ₂ * l + M.θ₁ * m = 0 ∧
      -(1 - M.θ₁) * (1 - M.ν) * M.h' un - (1 - M.θ₂) * l + (1 - M.θ₁) * m = 0 ∧
      -M.θ₂ * M.ν * M.h' ub + M.θ₂ * l = 0 ∧ -(1 - M.θ₂) * M.ν * M.h' ub + (1 - M.θ₂) * l = 0 := by
  intro ua un ub l m
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have e := M.equation_3_65 h
  rw [show -(M.θ₂ - M.θ₁) * M.spread + M.res M.θ₁ = ub by simp only [ub]; ring,
    div_mul_eq_mul_div, div_eq_iff (by positivity)] at e
  change M.ν * (M.θ₂ - M.θ₁) * M.h' ub = (M.h' un - M.h' ua) * _ at e
  have p1 := M.h'_pos ua
  have p2 := M.h'_pos un
  have p3 := M.h'_pos ub
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · simp only [l, m]; linear_combination -e
  · simp only [l, m]; linear_combination e
  · simp only [l]; ring
  · simp only [l]; ring

variable (M) in
/-- The same insurance problem with another risk of the high-risk agent. -/
def withRisk (θ₂ : ℝ) (h1 : M.θ₁ < θ₂) (h2 : θ₂ < 1) : InsuranceModel :=
  ⟨M.u, M.u', M.w, M.d, M.θ₁, θ₂, M.ν, M.util, M.d_pos, M.θ₁_pos, h1, h2, M.ν_pos, M.ν_lt⟩

/-- `h` is twice differentiable where `u'` is differentiable at the corresponding wealth, with
`h'' = -u''/u'³`. -/
theorem h'_deriv {c y s : ℝ} (hy : y ≤ M.u c) (hs : HasDerivAt M.u' s (M.h y)) :
    HasDerivAt M.h' (-s / M.u' (M.h y) ^ 3) y := by
  have hp := (M.util.pos (M.h y)).ne'
  have := (hs.comp y (h_deriv hy)).inv hp
  have e : M.h' = (M.u' ∘ M.h)⁻¹ := by funext z; simp [h']
  rw [e]
  refine this.congr_deriv ?_
  unfold h'; simp only [Function.comp_apply]; field_simp

/-- **(3.67), corrected** (Laffont-Martimort, p. 120). Let `h` be twice differentiable at `res θ₁`
with `h'' > 0`. As the difference in risks `Δθ` tends to 0, the participation constraint of the
high-risk agent becomes slack and `spread/Δθ` tends to `ν h'/((1 - ν) θ₁ (1 - θ₁) h'')`. The book
omits the factor `θ₁ (1 - θ₁)`. -/
theorem equation_3_67 {s : ℝ} (hs : HasDerivAt M.h' s (M.res M.θ₁)) (hs0 : 0 < s) {ε : ℝ}
    (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ θ₂ (h1 : M.θ₁ < θ₂) (h2 : θ₂ < 1), θ₂ - M.θ₁ < η →
      (M.withRisk θ₂ h1 h2).spread < M.D ∧
      |(M.withRisk θ₂ h1 h2).spread / (θ₂ - M.θ₁) -
        M.ν * M.h' (M.res M.θ₁) / ((1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) * s)| < ε := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have hD := M.D_pos
  set R := M.res M.θ₁ with hR
  set c := (1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) with hc
  have c0 : 0 < c := by positivity
  let g : ℝ → ℝ := fun δ => M.h' (R + M.θ₁ * δ) - M.h' (R - (1 - M.θ₁) * δ)
  have hg : HasDerivAt g s 0 := by
    have a1 : HasDerivAt (fun δ : ℝ => R + M.θ₁ * δ) M.θ₁ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul M.θ₁).const_add R
    have a2 : HasDerivAt (fun δ : ℝ => R - (1 - M.θ₁) * δ) (-(1 - M.θ₁)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - M.θ₁)).const_sub R
    have b1 := HasDerivAt.comp (0 : ℝ) (h₂ := M.h') (by simpa using hs) a1
    have b2 := HasDerivAt.comp (0 : ℝ) (h₂ := M.h') (by simpa using hs) a2
    exact (b1.sub b2).congr_deriv (by ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hq : Filter.Tendsto (fun δ => g δ / δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds s) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
    refine this.congr fun δ => ?_
    rw [slope_def_field, hg0, sub_zero, sub_zero]
  have hz : Filter.Tendsto (fun z => M.h' (R - z)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.h' R)) := by
    have h1 : ContinuousAt (fun z => M.h' (R - z)) 0 :=
      ContinuousAt.comp (g := M.h') (by simpa using hs.continuousAt) (by fun_prop)
    have := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hL : Filter.Tendsto (fun p : ℝ × ℝ => M.ν * M.h' (R - p.2) / (c * (g p.1 / p.1)))
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.ν * M.h' R / (c * s))) :=
    ((hz.comp Filter.tendsto_snd).const_mul _).div ((hq.comp Filter.tendsto_fst).const_mul _)
      (mul_pos c0 hs0).ne'
  have hev := hL.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hev
  obtain ⟨x₁, x1, hx₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hA
  obtain ⟨x₂, x2, hx₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hB
  have x1 : 0 < x₁ := x1
  have x2 : 0 < x₂ := x2
  set δ₀ := min (min x₁ x₂) M.D / 2 with hδ₀
  have m0 : 0 < min (min x₁ x₂) M.D := lt_min (lt_min x1 x2) hD
  have d0 : 0 < δ₀ := half_pos m0
  have d1 : δ₀ < x₁ := (half_lt_self m0).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ₀ < x₂ := (half_lt_self m0).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ₀ < M.D := (half_lt_self m0).trans_le (min_le_right _ _)
  have gmono : ∀ x y, 0 ≤ x → x < y → y ≤ M.D → g x < g y := by
    intro x y h0 hxy hy
    obtain ⟨a1, -, -⟩ := args_le h0 (hxy.le.trans hy)
    obtain ⟨-, b2, -⟩ := args_le (h0.trans hxy.le) hy
    exact sub_lt_sub (h'_lt b2 (by linarith [mul_lt_mul_of_pos_left hxy t1]))
      (h'_lt a1 (by linarith [mul_lt_mul_of_pos_left hxy t2]))
  have g0 : 0 < g δ₀ := by have := gmono 0 δ₀ le_rfl d0 d3.le; rwa [hg0] at this
  have hR' := M.h'_pos R
  refine ⟨min 1 (c * g δ₀ / (M.ν * M.h' R)), lt_min one_pos (by positivity),
    fun θ₂ h1 h2 hlt => ?_⟩
  set N := M.withRisk θ₂ h1 h2 with hN
  have hΔ : 0 < θ₂ - M.θ₁ := sub_pos.2 h1
  have k1 : θ₂ - M.θ₁ < 1 := hlt.trans_le (min_le_left _ _)
  have k2 : (θ₂ - M.θ₁) * (M.ν * M.h' R) < c * g δ₀ :=
    (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_right _ _))
  have hRu : R ≤ M.u M.w := M.res_le M.θ₁ t1.le
  have hbound : ∀ x, 0 < x → M.ν * (θ₂ - M.θ₁) * M.h' (R - x) < c * g δ₀ := by
    intro x hx
    have := h'_lt hRu (show R - x < R by linarith)
    have := mul_lt_mul_of_pos_left this (mul_pos t5 hΔ)
    linarith
  have hsl : N.spread < M.D := by
    refine N.equation_3_68.2 ?_
    change M.ν * (θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
      M.h' (θ₂ * M.u (M.w - M.d) + (1 - θ₂) * M.u M.w) < M.h' (M.u M.w) - M.h' (M.u (M.w - M.d))
    have e1 : R + M.θ₁ * M.D = M.u M.w := by rw [hR]; unfold res D; ring
    have e2 : R - (1 - M.θ₁) * M.D = M.u (M.w - M.d) := by rw [hR]; unfold res D; ring
    have e3 : θ₂ * M.u (M.w - M.d) + (1 - θ₂) * M.u M.w = R - (θ₂ - M.θ₁) * M.D := by
      rw [hR]; unfold res D; ring
    have := hbound _ (mul_pos hΔ hD)
    have h5 := mul_lt_mul_of_pos_left (gmono δ₀ M.D d0.le d3 le_rfl) c0
    rw [e3, ← e2, ← e1, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    change _ < g M.D * _
    calc _ < c * g M.D := this.trans h5
      _ = _ := by rw [hc]; ring
  have hsp : 0 < N.spread := N.equation_3_66
  have foc : M.ν * (θ₂ - M.θ₁) * M.h' (R - (θ₂ - M.θ₁) * N.spread) = c * g N.spread := by
    have e := N.equation_3_65 hsl
    change M.ν * (θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
      M.h' (-(θ₂ - M.θ₁) * N.spread + R) = g N.spread at e
    rw [show -(θ₂ - M.θ₁) * N.spread + R = R - (θ₂ - M.θ₁) * N.spread by ring,
      div_mul_eq_mul_div, div_eq_iff (by positivity)] at e
    rw [e, hc]; ring
  have hzp := mul_pos hΔ hsp
  have hs1 : N.spread < δ₀ := by
    by_contra hcon
    have h6 : g δ₀ ≤ g N.spread := by
      rcases (not_lt.1 hcon).lt_or_eq with h | h
      · exact (gmono _ _ d0.le h hsl.le).le
      · rw [h]
    have := hbound _ hzp
    rw [foc] at this
    exact absurd (mul_le_mul_of_nonneg_left h6 c0.le) (not_le.2 this)
  have hz1 : (θ₂ - M.θ₁) * N.spread < x₂ := by
    have := mul_lt_mul_of_pos_right k1 hsp
    linarith
  refine ⟨hsl, ?_⟩
  have hmem := @hAB (N.spread, (θ₂ - M.θ₁) * N.spread)
    ⟨hx₁ ⟨hsp, hs1.trans d1⟩, hx₂ ⟨hzp, hz1⟩⟩
  have hgp : 0 < g N.spread := by have := gmono 0 _ le_rfl hsp hsl.le; rwa [hg0] at this
  have e : M.ν * M.h' (R - (θ₂ - M.θ₁) * N.spread) / (c * (g N.spread / N.spread)) =
      N.spread / (θ₂ - M.θ₁) := by
    rw [div_eq_div_iff (by positivity) hΔ.ne']
    calc _ = M.ν * (θ₂ - M.θ₁) * M.h' (R - (θ₂ - M.θ₁) * N.spread) := by ring
      _ = _ := by rw [foc]; field_simp
  change dist (M.ν * M.h' (R - (θ₂ - M.θ₁) * N.spread) / (c * (g N.spread / N.spread)))
    (M.ν * M.h' R / (c * s)) < ε at hmem
  rwa [e, Real.dist_eq] at hmem

/-- **(3.67) as printed is false** (Laffont-Martimort, p. 120): whenever `h''(res θ₁) > 0`, the
ratio `spread/Δθ` stays bounded away from the printed value `ν h'/((1 - ν) h'')` as `Δθ` tends to 0.
-/
theorem equation_3_67_printed_false {s : ℝ} (hs : HasDerivAt M.h' s (M.res M.θ₁)) (hs0 : 0 < s) :
    ∃ ε η, 0 < ε ∧ 0 < η ∧ ∀ θ₂ (h1 : M.θ₁ < θ₂) (h2 : θ₂ < 1), θ₂ - M.θ₁ < η →
      M.ν / (1 - M.ν) * (M.h' (M.res M.θ₁) / s) + ε <
        (M.withRisk θ₂ h1 h2).spread / (θ₂ - M.θ₁) := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  set P := M.ν / (1 - M.ν) * (M.h' (M.res M.θ₁) / s) with hP
  have P0 : 0 < P := mul_pos (div_pos t5 t4) (div_pos (M.h'_pos _) hs0)
  have e : M.ν * M.h' (M.res M.θ₁) / ((1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) * s) =
      P / (M.θ₁ * (1 - M.θ₁)) := by rw [hP]; field_simp
  have hq : M.θ₁ * (1 - M.θ₁) ≤ 1 / 4 := by nlinarith [sq_nonneg (M.θ₁ - 1 / 2)]
  have h4 : 4 * P ≤ P / (M.θ₁ * (1 - M.θ₁)) := by
    rw [le_div_iff₀ (mul_pos t1 t2)]
    nlinarith
  obtain ⟨η, η0, H⟩ := M.equation_3_67 hs hs0 P0
  refine ⟨P, η, P0, η0, fun θ₂ h1 h2 hlt => ?_⟩
  have h5 := (abs_lt.1 (H θ₂ h1 h2 hlt).2).1
  rw [e] at h5
  linarith

/-- Instance for (3.67): constant absolute risk aversion, wealth 1, damage 1, risks 1/4 and 1/2. -/
theorem equation_3_67_instance : ∃ (M : InsuranceModel) (s : ℝ),
    HasDerivAt M.h' s (M.res M.θ₁) ∧ 0 < s := by
  let M : InsuranceModel := ⟨_, _, 1, 1, 1 / 4, 1 / 2, 1 / 2, caraUtility one_pos, one_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h1 : ∀ x, HasDerivAt M.u' (-1 * Real.exp (-1 * x)) x := fun x => by
    have h2 : HasDerivAt (fun x : ℝ => -1 * x) (-1) x := by
      simpa using (hasDerivAt_id x).const_mul (-1)
    exact h2.exp.congr_deriv (by ring)
  refine ⟨M, _, h'_deriv (M.res_le M.θ₁ M.θ₁_pos.le) (h1 _), ?_⟩
  have := M.util.pos (M.h (M.res M.θ₁))
  have := Real.exp_pos (-1 * M.h (M.res M.θ₁))
  exact div_pos (by linarith) (by positivity)

end InsuranceModel

end Incentives.ParticipationConstraints
