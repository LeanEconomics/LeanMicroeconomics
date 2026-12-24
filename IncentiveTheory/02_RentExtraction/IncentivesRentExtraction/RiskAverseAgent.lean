/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A risk-averse agent and ex ante contracting

Laffont and Martimort, Section 2.12.2 (pp. 66-67) and Appendix 2.2 (p. 90): (2.64), (2.65),
Proposition 2.4, (2.152)-(2.158).

The agent evaluates the ex post rents by `u`, and accepts if `ν u(Ue) + (1 - ν) u(Ui) ≥ 0`.

* `expRent ν u d`: the least expected rent `ν Ue + (1 - ν) Ui` at which the agent accepts a spread
  `Ue - Ui = d`: the risk premium. It is nonnegative, convex, differentiable, with derivative
  `rentSlope ν u d`, `0 < rentSlope < ν` for `d > 0`, and zero derivative at `d = 0`.
* `proposition_2_4_optimal_iff`: the optimal menus are exactly those with `qe = qL`, `qi`
  maximising `(1 - ν)(S(q) - θH q) - expRent(Δθ q)`, and both (2.20) and (2.64) binding.
* `proposition_2_4_existsUnique`, `proposition_2_4`: existence, uniqueness and all the properties
  claimed. The inefficient type is never shut down, without any Inada condition, as long as
  `qH > 0`.
* `equation_2_153_156`, `equation_2_152`: the multipliers of Appendix 2.2, and optimality for the
  Lagrangian over all contracts.
-/

namespace Incentives.RentExtraction

/-- The derivative of a utility function is continuous. -/
theorem UtilityFn.deriv_continuous {u u' : ℝ → ℝ} (h : UtilityFn u u') : Continuous u' := by
  have key : ∀ x a, a < u' x → ∀ᶠ y in nhds x, a < u' y := by
    intro x a ha
    have h1 : Filter.Tendsto (fun h => h⁻¹ • (u (x + h) - u x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (u' x)) :=
      ((hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x)).mono_left
        (nhdsWithin_mono _ fun y hy => (Set.mem_Ioi.1 hy).ne'))
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hcu := h.continuous
    have hc : Continuous fun y => t⁻¹ • (u (y + t) - u y) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    refine hy.trans ?_
    have := h.lt_tangent (q := y) (x := y + t) (by linarith)
    rw [smul_eq_mul, inv_mul_lt_iff₀ ht0']
    linarith
  refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => key x a ha, ?_⟩
  intro a ha
  -- use the left difference quotient
  have h1 : Filter.Tendsto (fun h => h⁻¹ • (u (x + h) - u x)) (nhdsWithin 0 (Set.Iio 0))
      (nhds (u' x)) :=
    ((hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x)).mono_left
      (nhdsWithin_mono _ fun y hy => (Set.mem_Iio.1 hy).ne))
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
  have ht0' : t < 0 := ht0
  have hcu := h.continuous
  have hc : Continuous fun y => t⁻¹ • (u (y + t) - u y) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  refine lt_trans ?_ hy
  have := h.lt_tangent (q := y) (x := y + t) (by linarith)
  rw [smul_eq_mul, inv_mul_eq_div, lt_div_iff_of_neg ht0']
  linarith

/-- The agent's expected utility when the expected rent is `m` and the spread `Ue - Ui` is `d`. -/
def spreadUtility (ν : ℝ) (u : ℝ → ℝ) (d m : ℝ) : ℝ :=
  ν * u (m + (1 - ν) * d) + (1 - ν) * u (m - ν * d)

/-- The least expected rent at which the agent accepts the spread `d`: the solution `m` of
`ν u(m + (1 - ν) d) + (1 - ν) u(m - ν d) = 0`. It is the risk premium of the lottery over the two
rents. -/
noncomputable def expRent (ν : ℝ) (u : ℝ → ℝ) (d : ℝ) : ℝ :=
  Classical.epsilon fun m => spreadUtility ν u d m = 0

/-- The derivative of `expRent`:
`ν (1 - ν)(u'(Ui) - u'(Ue)) / (ν u'(Ue) + (1 - ν) u'(Ui))`. -/
noncomputable def rentSlope (ν : ℝ) (u u' : ℝ → ℝ) (d : ℝ) : ℝ :=
  ν * (1 - ν) * (u' (expRent ν u d - ν * d) - u' (expRent ν u d + (1 - ν) * d)) /
    (ν * u' (expRent ν u d + (1 - ν) * d) + (1 - ν) * u' (expRent ν u d - ν * d))

namespace UtilityFn

variable {u u' : ℝ → ℝ} {ν : ℝ}

theorem spreadUtility_strictMono (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    StrictMono (spreadUtility ν u d) := fun x y hxy => by
  have a := mul_lt_mul_of_pos_left (h.strictMono (show x + (1 - ν) * d < y + (1 - ν) * d by
    linarith)) h0
  have b := mul_lt_mul_of_pos_left (h.strictMono (show x - ν * d < y - ν * d by linarith))
    (sub_pos.2 h1)
  unfold spreadUtility; linarith

theorem expRent_spec (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    spreadUtility ν u d (expRent ν u d) = 0 := by
  refine Classical.epsilon_spec (p := fun m => spreadUtility ν u d m = 0) ?_
  have hν := sub_pos.2 h1
  have hc : Continuous (spreadUtility ν u d) :=
    ((h.continuous.comp (by fun_prop)).const_smul ν).add
      ((h.continuous.comp (by fun_prop)).const_smul (1 - ν))
  have ha : spreadUtility ν u d 0 ≤ 0 := by
    have := (h.jensen h0 h1 (0 + (1 - ν) * d) (0 - ν * d)).1
    rwa [show ν * (0 + (1 - ν) * d) + (1 - ν) * (0 - ν * d) = 0 by ring, h.zero] at this
  have hb : 0 ≤ spreadUtility ν u d |d| := by
    have hd := abs_nonneg d
    have e1 : 0 ≤ |d| + (1 - ν) * d := by
      nlinarith [neg_abs_le d, mul_le_mul_of_nonneg_left (neg_abs_le d) hν.le]
    have e2 : 0 ≤ |d| - ν * d := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self d) h0.le]
    have f1 := h.strictMono.monotone e1
    have f2 := h.strictMono.monotone e2
    rw [h.zero] at f1 f2
    exact add_nonneg (mul_nonneg h0.le f1) (mul_nonneg hν.le f2)
  obtain ⟨m, -, hm⟩ := intermediate_value_Icc (abs_nonneg d) hc.continuousOn ⟨ha, hb⟩
  exact ⟨m, hm⟩

/-- `expRent ν u d ≤ m` iff the agent accepts the spread `d` with expected rent `m`. -/
theorem expRent_le_iff (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d m : ℝ} :
    expRent ν u d ≤ m ↔ 0 ≤ spreadUtility ν u d m := by
  rw [← h.expRent_spec h0 h1 d, (h.spreadUtility_strictMono h0 h1 d).le_iff_le]

theorem expRent_eq_iff (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d m : ℝ} :
    expRent ν u d = m ↔ spreadUtility ν u d m = 0 := by
  rw [← h.expRent_spec h0 h1 d, (h.spreadUtility_strictMono h0 h1 d).injective.eq_iff, eq_comm]

theorem expRent_zero (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) : expRent ν u 0 = 0 :=
  (h.expRent_eq_iff h0 h1).2 (by simp [spreadUtility, h.zero])

/-- The risk premium is positive for a nonzero spread. -/
theorem expRent_pos (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : d ≠ 0) :
    0 < expRent ν u d := by
  rw [← not_le, h.expRent_le_iff h0 h1, not_le]
  have := (h.jensen h0 h1 (0 + (1 - ν) * d) (0 - ν * d)).2 (fun e => hd (by linarith))
  rwa [show ν * (0 + (1 - ν) * d) + (1 - ν) * (0 - ν * d) = 0 by ring, h.zero] at this

/-- For a positive spread the premium is below `ν d`, so the inefficient type's rent is negative. -/
theorem expRent_lt (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : 0 < d) :
    expRent ν u d < ν * d := by
  rw [← (h.spreadUtility_strictMono h0 h1 d).lt_iff_lt, h.expRent_spec h0 h1, spreadUtility,
    show ν * d + (1 - ν) * d = d by ring, sub_self, h.zero, mul_zero, add_zero]
  have := h.strictMono hd
  rw [h.zero] at this
  exact mul_pos h0 this

/-- A change of the spread changes the premium by at most as much. -/
theorem expRent_lipschitz (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    LipschitzWith 1 (expRent ν u) := by
  have hν := sub_pos.2 h1
  have key : ∀ d e, d ≤ e → expRent ν u e ≤ expRent ν u d + ν * (e - d) ∧
      expRent ν u d ≤ expRent ν u e + (1 - ν) * (e - d) := by
    intro d e hde
    have a := mul_nonneg h0.le (sub_nonneg.2 hde)
    have b := mul_nonneg hν.le (sub_nonneg.2 hde)
    constructor
    · rw [h.expRent_le_iff h0 h1, ← h.expRent_spec h0 h1 d]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) h0.le)
        (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) hν.le)
    · rw [h.expRent_le_iff h0 h1, ← h.expRent_spec h0 h1 e]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) h0.le)
        (mul_le_mul_of_nonneg_left (h.strictMono.monotone (by linarith)) hν.le)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total x y with hxy | hxy
  · obtain ⟨k1, k2⟩ := key x y hxy
    have a := mul_nonneg h0.le (sub_nonneg.2 hxy)
    have b := mul_nonneg hν.le (sub_nonneg.2 hxy)
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · obtain ⟨k1, k2⟩ := key y x hxy
    have a := mul_nonneg h0.le (sub_nonneg.2 hxy)
    have b := mul_nonneg hν.le (sub_nonneg.2 hxy)
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

theorem slope_denom_pos (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (x y : ℝ) :
    0 < ν * u' x + (1 - ν) * u' y :=
  add_pos (mul_pos h0 (h.pos _)) (mul_pos (sub_pos.2 h1) (h.pos _))

/-- `rentSlope` is a subgradient of the premium: the premium is convex in the spread. -/
theorem expRent_subgradient (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d e : ℝ) :
    expRent ν u d + rentSlope ν u u' d * (e - d) ≤ expRent ν u e := by
  have hν := sub_pos.2 h1
  set x := expRent ν u d + (1 - ν) * d with hx
  set y := expRent ν u d - ν * d with hy
  have hD := h.slope_denom_pos h0 h1 x y
  have a := mul_le_mul_of_nonneg_left (h.le_tangent x (expRent ν u e + (1 - ν) * e)) h0.le
  have b := mul_le_mul_of_nonneg_left (h.le_tangent y (expRent ν u e - ν * e)) hν.le
  have s1 := h.expRent_spec h0 h1 d
  have s2 := h.expRent_spec h0 h1 e
  unfold spreadUtility at s1 s2
  rw [← hx, ← hy] at s1
  have key : ν * (1 - ν) * (u' y - u' x) * (e - d) ≤
      (expRent ν u e - expRent ν u d) * (ν * u' x + (1 - ν) * u' y) := by
    rw [hx] at a; rw [hy] at b
    rw [← hx] at a; rw [← hy] at b
    have e1 : expRent ν u e + (1 - ν) * e - x =
        (expRent ν u e - expRent ν u d) + (1 - ν) * (e - d) := by rw [hx]; ring
    have e2 : expRent ν u e - ν * e - y = (expRent ν u e - expRent ν u d) - ν * (e - d) := by
      rw [hy]; ring
    rw [e1] at a; rw [e2] at b
    linarith
  have : rentSlope ν u u' d * (e - d) ≤ expRent ν u e - expRent ν u d := by
    rw [rentSlope, ← hx, ← hy, div_mul_eq_mul_div, div_le_iff₀ hD]
    exact key
  linarith

theorem rentSlope_continuous (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    Continuous (rentSlope ν u u') := by
  have hR := (h.expRent_lipschitz h0 h1).continuous
  have hu := h.deriv_continuous
  have c1 : Continuous fun d => u' (expRent ν u d + (1 - ν) * d) := hu.comp (by fun_prop)
  have c2 : Continuous fun d => u' (expRent ν u d - ν * d) := hu.comp (by fun_prop)
  exact ((c2.sub c1).const_smul (ν * (1 - ν))).div ((c1.const_smul ν).add (c2.const_smul (1 - ν)))
    fun d => (h.slope_denom_pos h0 h1 _ _).ne'

theorem rentSlope_monotone (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    Monotone (rentSlope ν u u') := by
  intro d e hde
  rcases hde.eq_or_lt with rfl | hlt
  · rfl
  have a := h.expRent_subgradient h0 h1 d e
  have b := h.expRent_subgradient h0 h1 e d
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 (not_le.1 hc))]

/-- The premium is differentiable in the spread. -/
theorem expRent_hasDerivAt (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    HasDerivAt (expRent ν u) (rentSlope ν u u' d) d := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := (h.rentSlope_continuous h0 h1).continuousAt (x := d)
  filter_upwards [Metric.tendsto_nhds.1 hcont c hc] with e he
  rw [Real.dist_eq] at he
  have a := h.expRent_subgradient h0 h1 d e
  have b := h.expRent_subgradient h0 h1 e d
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (by linarith)]
  calc expRent ν u e - expRent ν u d - (e - d) * rentSlope ν u u' d
      ≤ (rentSlope ν u u' e - rentSlope ν u u' d) * (e - d) := by linarith
    _ ≤ |rentSlope ν u u' e - rentSlope ν u u' d| * |e - d| := by
      rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |e - d| := mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

theorem rentSlope_zero (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    rentSlope ν u u' 0 = 0 := by
  simp [rentSlope, h.expRent_zero h0 h1]

theorem rentSlope_lt (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    rentSlope ν u u' d < ν := by
  rw [rentSlope, div_lt_iff₀ (h.slope_denom_pos h0 h1 _ _)]
  nlinarith [mul_pos h0 (h.pos (expRent ν u d + (1 - ν) * d))]

theorem rentSlope_pos (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : 0 < d) :
    0 < rentSlope ν u u' d := by
  have a := h.expRent_subgradient h0 h1 d 0
  have b := h.expRent_pos h0 h1 hd.ne'
  rw [h.expRent_zero h0 h1] at a
  by_contra hc
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) hd.le]

/-- The premium is strictly increasing in the spread, on `d ≥ 0`. -/
theorem expRent_strictMonoOn (h : UtilityFn u u') (h0 : 0 < ν) (h1 : ν < 1) :
    StrictMonoOn (expRent ν u) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (h.expRent_lipschitz h0 h1).continuous.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(h.expRent_hasDerivAt h0 h1 x).deriv]
  exact h.rentSlope_pos h0 h1 hx

end UtilityFn

namespace BasicModel

variable (M : BasicModel)

/-- The ex ante participation condition (2.64) of a risk-averse agent, on the two rents. -/
def exAnteU (ν : ℝ) (u : ℝ → ℝ) (Ue Ui : ℝ) : Prop := 0 ≤ ν * u Ue + (1 - ν) * u Ui

/-- The reduced objective in the inefficient type's output with a risk-averse agent. -/
noncomputable def premObjective (u : ℝ → ℝ) (q : ℝ) : ℝ :=
  (1 - M.ν) * (M.S q - M.θH * q) - expRent M.ν u (M.Δθ * q)

variable {M}

theorem premObjective_concaveFn {u u' : ℝ → ℝ} (h : UtilityFn u u') :
    ConcaveFn (M.premObjective u)
      (fun q => (1 - M.ν) * (M.S' q - M.θH) - rentSlope M.ν u u' (M.Δθ * q) * M.Δθ) := by
  have hR := (h.expRent_lipschitz M.ν_pos M.ν_lt).continuous
  refine ((M.surplus.net M.θH).const_mul M.one_sub_ν_pos).sub_mono
    (V := fun q => expRent M.ν u (M.Δθ * q)) (V' := fun q => rentSlope M.ν u u' (M.Δθ * q) * M.Δθ)
    (hR.comp (by fun_prop)).continuousOn (fun q _ => ?_) fun x _ y _ hxy => ?_
  · have h1 : HasDerivAt (fun q => M.Δθ * q) M.Δθ q := by
      simpa using (hasDerivAt_id q).const_mul M.Δθ
    exact (h.expRent_hasDerivAt M.ν_pos M.ν_lt _).comp q h1
  · exact mul_le_mul_of_nonneg_right (h.rentSlope_monotone M.ν_pos M.ν_lt
      (mul_le_mul_of_nonneg_left hxy M.Δθ_pos.le)) M.Δθ_pos.le

theorem premObjective_existsUnique {u u' : ℝ → ℝ} (h : UtilityFn u u') :
    ∃! q, OutputMax (M.premObjective u) q := by
  obtain ⟨b, hb, hd⟩ := M.attain
  refine (premObjective_concaveFn h).existsUnique_max ⟨b, hb, ?_⟩
  have h1 := h.rentSlope_pos M.ν_pos M.ν_lt (mul_pos M.Δθ_pos hb)
  have h2 := mul_pos h1 M.Δθ_pos
  have h3 := mul_neg_of_pos_of_neg M.one_sub_ν_pos (show M.S' b - M.θH < 0 by
    linarith [M.θ_lt])
  linarith

/-- The maximiser of the reduced objective lies strictly between `0` and `qH`, if `qH > 0`; it is
`0` otherwise. -/
theorem premObjective_max_bounds {u u' : ℝ → ℝ} (h : UtilityFn u u') {q : ℝ}
    (hq : OutputMax (M.premObjective u) q) : q ≤ M.qH ∧ (0 < M.qH → 0 < q ∧ q < M.qH) := by
  have hc := premObjective_concaveFn (M := M) h
  have hpos : 0 < M.qH → 0 < q := fun hH => by
    rw [hc.max_pos_iff hq]
    have hhalf : 0 < M.qH / 2 := by linarith
    have hd := (M.surplus.net M.θH).deriv_pos_of_lt M.qH_spec hhalf (by linarith)
    have hlim : Filter.Tendsto (fun x => rentSlope M.ν u u' (M.Δθ * x) * M.Δθ) (nhds 0)
        (nhds 0) := by
      have : Continuous fun x => rentSlope M.ν u u' (M.Δθ * x) * M.Δθ :=
        ((h.rentSlope_continuous M.ν_pos M.ν_lt).comp (by fun_prop)).mul continuous_const
      simpa [h.rentSlope_zero M.ν_pos M.ν_lt] using this.tendsto 0
    have hev := hlim.eventually (gt_mem_nhds (mul_pos M.one_sub_ν_pos hd))
    obtain ⟨a, ⟨ha, hah⟩, ha0⟩ := (((hev.and (gt_mem_nhds hhalf)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    refine ⟨a, ha0, ?_⟩
    have h1 := M.surplus.anti ha0 hhalf hah
    have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 M.θH) M.one_sub_ν_pos
    linarith
  have hlt : 0 < q → q < M.qH := fun h0 => by
    have h1 := hc.foc_of_max h0 hq
    have h2 := mul_pos (h.rentSlope_pos M.ν_pos M.ν_lt (mul_pos M.Δθ_pos h0)) M.Δθ_pos
    refine (M.surplus.net M.θH).lt_max_of_deriv_pos M.qH_spec h0 ?_
    by_contra hc'
    have := mul_nonneg M.one_sub_ν_pos.le (neg_nonneg.2 (not_lt.1 hc'))
    linarith
  refine ⟨?_, fun hH => ⟨hpos hH, hlt (hpos hH)⟩⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact M.qH_nonneg
  · exact (hlt h0).le

/-- **Proposition 2.4** (Laffont-Martimort, pp. 66-67), characterisation of the optimum. With a
risk-averse agent and ex ante contracting, a menu is optimal among all menus satisfying (2.20),
(2.21), (2.64) iff `qe = qL`, `qi` maximises the reduced objective, and both (2.20) and (2.64) hold
with equality. -/
theorem proposition_2_4_optimal_iff {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ} :
    IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m ↔
      m.qe = M.qL ∧ OutputMax (M.premObjective u) m.qi ∧
        (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) = M.Δθ * m.qi ∧
        M.ν * u (m.te - M.θL * m.qe) + (1 - M.ν) * u (m.ti - M.θH * m.qi) = 0 := by
  have hν := M.one_sub_ν_pos
  -- expected rent in terms of the spread
  have hsp : ∀ Ue Ui : ℝ, spreadUtility M.ν u (Ue - Ui) (M.ν * Ue + (1 - M.ν) * Ui) =
      M.ν * u Ue + (1 - M.ν) * u Ui := fun Ue Ui => by
    unfold spreadUtility
    rw [show M.ν * Ue + (1 - M.ν) * Ui + (1 - M.ν) * (Ue - Ui) = Ue by ring,
      show M.ν * Ue + (1 - M.ν) * Ui - M.ν * (Ue - Ui) = Ui by ring]
  have hpay : ∀ m : Menu ℝ, M.payoff m = M.ν * (M.S m.qe - M.θL * m.qe) +
      (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
        (M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi)) := fun m => equation_2_19 _
  -- lower bound for the expected rent of a feasible menu
  have hrent : ∀ m : Menu ℝ, M.ExAnteFeasible (exAnteU M.ν u) m → 0 ≤ M.Δθ * m.qi ∧
      M.Δθ * m.qi ≤ (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) ∧
      expRent M.ν u ((m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi)) ≤
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := fun m hf => by
    refine ⟨mul_nonneg M.Δθ_pos.le hf.1.2, ?_, ?_⟩
    · have := hf.2.1.1
      simp only [Δθ] at this ⊢; linarith
    · rw [h.expRent_le_iff M.ν_pos M.ν_lt, hsp]; exact hf.2.2
  have hle : ∀ m : Menu ℝ, M.ExAnteFeasible (exAnteU M.ν u) m →
      M.payoff m ≤ M.ν * (M.S M.qL - M.θL * M.qL) + M.premObjective u m.qi := fun m hf => by
    obtain ⟨a, b, c⟩ := hrent m hf
    have d := (h.expRent_strictMonoOn M.ν_pos M.ν_lt).monotoneOn a (a.trans b) b
    have e := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hf.1.1) M.ν_pos.le
    simp only at e
    rw [hpay, premObjective]; linarith
  have hfeas : ∀ m : Menu ℝ, m.qe = M.qL → 0 ≤ m.qi → m.qi ≤ M.qH →
      (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) = M.Δθ * m.qi →
      M.ν * u (m.te - M.θL * m.qe) + (1 - M.ν) * u (m.ti - M.θH * m.qi) = 0 →
      M.ExAnteFeasible (exAnteU M.ν u) m ∧
        M.payoff m = M.ν * (M.S M.qL - M.θL * M.qL) + M.premObjective u m.qi := by
    intro m e1 e0 e2 e3 e4
    have a := mul_le_mul_of_nonneg_left (e2.trans claim_2_firstBest_order.1) M.Δθ_pos.le
    refine ⟨⟨⟨by rw [e1]; exact M.qL_nonneg, e0⟩, ⟨?_, ?_⟩, e4.ge⟩, ?_⟩
    · simp only [Δθ] at e3 ⊢; linarith
    · rw [← e1] at a; simp only [Δθ] at e3 a ⊢; linarith
    · have hR : expRent M.ν u (M.Δθ * m.qi) =
          M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
        rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, hsp]; exact e4
      rw [hpay, premObjective, hR, e1]; ring
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨p, hp, -⟩ := premObjective_existsUnique (M := M) h
    set R := expRent M.ν u (M.Δθ * p) with hR
    have hsR := h.expRent_spec M.ν_pos M.ν_lt (M.Δθ * p)
    rw [← hR, spreadUtility] at hsR
    obtain ⟨c1, c2⟩ := hfeas ⟨R + (1 - M.ν) * (M.Δθ * p) + M.θL * M.qL, M.qL,
      R - M.ν * (M.Δθ * p) + M.θH * p, p⟩ rfl hp.1 (premObjective_max_bounds h hp).1
      (by simp only; ring) (by simpa only [add_sub_cancel_right] using hsR)
    have d1 := hmax _ c1
    rw [c2] at d1
    simp only at d1
    obtain ⟨a, b, c⟩ := hrent m hf
    have hmon := h.expRent_strictMonoOn M.ν_pos M.ν_lt
    have d := hmon.monotoneOn a (a.trans b) b
    have e := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hf.1.1) M.ν_pos.le
    simp only at e
    have f := hp.2 _ hf.1.2
    have g := hpay m
    have k : M.premObjective u m.qi = (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
      expRent M.ν u (M.Δθ * m.qi) := rfl
    have hqe : m.qe = M.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec hf.1.1 hne) M.ν_pos
      linarith
    have hd : (m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi) = M.Δθ * m.qi := by
      refine le_antisymm (not_lt.1 fun hc => ?_) b
      have := hmon a (a.trans b) hc
      linarith
    refine ⟨hqe, ⟨hf.1.2, fun x hx => (hp.2 x hx).trans (by linarith)⟩, hd, ?_⟩
    have : expRent M.ν u ((m.te - M.θL * m.qe) - (m.ti - M.θH * m.qi)) =
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
      refine le_antisymm c ?_
      linarith
    rwa [h.expRent_eq_iff M.ν_pos M.ν_lt, hsp] at this
  · rintro ⟨e1, e2, e3, e4⟩
    obtain ⟨c1, c2⟩ := hfeas m e1 e2.1 (premObjective_max_bounds h e2).1 e3 e4
    refine ⟨c1, fun m' hm' => ?_⟩
    rw [c2]
    have := e2.2 _ hm'.1.2
    linarith [hle m' hm']

/-- Existence and uniqueness of the optimal menu of Proposition 2.4. -/
theorem proposition_2_4_existsUnique {u u' : ℝ → ℝ} (h : UtilityFn u u') :
    ∃! m, IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m := by
  obtain ⟨p, hp, hu⟩ := premObjective_existsUnique (M := M) h
  have hsR := h.expRent_spec M.ν_pos M.ν_lt (M.Δθ * p)
  rw [spreadUtility] at hsR
  refine ⟨⟨expRent M.ν u (M.Δθ * p) + (1 - M.ν) * (M.Δθ * p) + M.θL * M.qL, M.qL,
      expRent M.ν u (M.Δθ * p) - M.ν * (M.Δθ * p) + M.θH * p, p⟩,
    (proposition_2_4_optimal_iff h).2 ⟨rfl, hp, by simp only; ring,
      by simpa only [add_sub_cancel_right] using hsR⟩, fun m hm => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := (proposition_2_4_optimal_iff h).1 hm
  have e5 := hu _ e2
  have hR : expRent M.ν u (M.Δθ * m.qi) =
      M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
    rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, spreadUtility, ← e4]
    congr 3 <;> ring
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only at e1 e3 e5 hR
  subst e1; subst e5
  rw [hR, ← e3]
  simp only [Menu.mk.injEq, true_and, and_true]
  constructor <;> ring

/-- **Proposition 2.4 and (2.65)** (Laffont-Martimort, pp. 66-67). Suppose `qH > 0`. The optimal
menu for a risk-averse agent who contracts ex ante has: no distortion for the efficient type; a
strictly positive output for the inefficient type, strictly below `qH`, and characterised by (2.65);
(2.20) and (2.64) bind and (2.21) is slack; the efficient type's ex post rent is strictly
positive and the inefficient type's strictly negative. -/
theorem proposition_2_4 {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m) (hH : 0 < M.qH) :
    let Ue := m.te - M.θL * m.qe
    let Ui := m.ti - M.θH * m.qi
    m.qe = M.qL ∧ 0 < m.qi ∧ m.qi < M.qH ∧
      M.S' m.qi = M.θH + M.ν * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui) * M.Δθ ∧
      Ue = Ui + M.Δθ * m.qi ∧ M.ν * u Ue + (1 - M.ν) * u Ui = 0 ∧ Ui > Ue - M.Δθ * m.qe ∧
      0 < Ue ∧ Ui < 0 := by
  intro Ue Ui
  obtain ⟨e1, e2, e3, e4⟩ := (proposition_2_4_optimal_iff h).1 hm
  obtain ⟨p0, p1⟩ := (premObjective_max_bounds h e2).2 hH
  have hd := mul_pos M.Δθ_pos p0
  have hR : expRent M.ν u (M.Δθ * m.qi) = M.ν * Ue + (1 - M.ν) * Ui := by
    rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, spreadUtility, ← e4]
    congr 3 <;> ring
  have hUe : expRent M.ν u (M.Δθ * m.qi) + (1 - M.ν) * (M.Δθ * m.qi) = Ue := by
    rw [hR, ← e3]; ring
  have hUi : expRent M.ν u (M.Δθ * m.qi) - M.ν * (M.Δθ * m.qi) = Ui := by
    rw [hR, ← e3]; ring
  have a := h.expRent_pos M.ν_pos M.ν_lt hd.ne'
  have b := h.expRent_lt M.ν_pos M.ν_lt hd
  have c := mul_pos M.one_sub_ν_pos hd
  refine ⟨e1, p0, p1, ?_, by change _ - _ = _ at e3; linarith, e4, ?_, by linarith, by linarith⟩
  · have f := (premObjective_concaveFn h).foc_of_max p0 e2
    simp only [rentSlope] at f
    rw [hUe, hUi] at f
    have hD := (h.slope_denom_pos M.ν_pos M.ν_lt Ue Ui).ne'
    have hν := M.one_sub_ν_pos.ne'
    have f' : (1 - M.ν) * (M.S' m.qi - M.θH -
        M.ν * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui) * M.Δθ) = 0 := by
      rw [← f]; ring
    linarith [(mul_eq_zero.1 f').resolve_left hν]
  · have := mul_lt_mul_of_pos_left (p1.trans (qH_lt_qL hH)) M.Δθ_pos
    rw [e1]; change _ - _ = _ at e3; linarith

/-- **p. 67** (Laffont-Martimort), Section 2.12 compared with Proposition 2.1: a risk-averse agent
who contracts ex ante produces strictly more than under ex post participation, `qSB < qi`. -/
theorem claim_2_riskAverse_above_qSB {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m) (hH : 0 < M.qH) :
    M.qSB < m.qi := by
  obtain ⟨-, e2, -, -⟩ := (proposition_2_4_optimal_iff h).1 hm
  rcases M.qSB_nonneg.eq_or_lt with h0 | h0
  · rw [← h0]; exact ((premObjective_max_bounds h e2).2 hH).1
  · refine (premObjective_concaveFn h).lt_max_of_deriv_pos e2 h0 ?_
    have f := equation_2_28 h0
    have g := mul_lt_mul_of_pos_right (h.rentSlope_lt M.ν_pos M.ν_lt (M.Δθ * M.qSB)) M.Δθ_pos
    have hν := M.one_sub_ν_pos.ne'
    have e : (1 - M.ν) * (M.S' M.qSB - M.θH) = M.ν * M.Δθ := by rw [f]; field_simp; ring
    linarith

/-- **Footnote 21** (Laffont-Martimort, p. 66). If the contract is signed after the agent has
learned his type, his risk aversion is irrelevant: the incentive and participation constraints in
terms of utilities are equivalent to those in terms of rents. -/
theorem footnote_2_21 {u u' : ℝ → ℝ} (h : UtilityFn u u') {m : Menu ℝ} :
    (0 ≤ m.qe ∧ 0 ≤ m.qi ∧ u (m.te - M.θL * m.qe) ≥ u (m.ti - M.θL * m.qi) ∧
      u (m.ti - M.θH * m.qi) ≥ u (m.te - M.θH * m.qe) ∧ 0 ≤ u (m.te - M.θL * m.qe) ∧
        0 ≤ u (m.ti - M.θH * m.qi)) ↔ M.IncentiveFeasible m := by
  have h0 : ∀ x, 0 ≤ u x ↔ 0 ≤ x := fun x => by
    rw [← h.zero, h.strictMono.le_iff_le, h.zero]
  rw [ge_iff_le, ge_iff_le, h.strictMono.le_iff_le, h.strictMono.le_iff_le, h0, h0]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    exact definition_2_2.2 ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
  · intro hf
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := definition_2_2.1 hf
    exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- **(2.152)** (Laffont-Martimort, p. 90): the Lagrangian of the principal's problem. -/
def lagrangian (M : BasicModel) (u : ℝ → ℝ) (qe qi Ue Ui l μ : ℝ) : ℝ :=
  M.ν * (M.S qe - M.θL * qe - Ue) + (1 - M.ν) * (M.S qi - M.θH * qi - Ui) +
    l * (Ue - Ui - M.Δθ * qi) + μ * (M.ν * u Ue + (1 - M.ν) * u Ui)

/-- **(2.153)-(2.156)** (Laffont-Martimort, p. 90). The stationarity conditions in `Ue`, `Ui`
have exactly one solution `(l, μ)`; `μ > 0`, and `l ≥ 0` when `Ue ≥ Ui`. -/
theorem equation_2_153_156 {u u' : ℝ → ℝ} (h : UtilityFn u u') {Ue Ui l μ : ℝ} :
    let D := M.ν * u' Ue + (1 - M.ν) * u' Ui
    ((-M.ν + l + μ * M.ν * u' Ue = 0 ∧ -(1 - M.ν) - l + μ * (1 - M.ν) * u' Ui = 0) ↔
      μ * D = 1 ∧ l = M.ν * (1 - M.ν) * (u' Ui - u' Ue) / D) ∧
      (μ * D = 1 → 0 < μ) ∧ (Ui ≤ Ue → 0 ≤ M.ν * (1 - M.ν) * (u' Ui - u' Ue) / D) := by
  intro D
  have hD : 0 < D := h.slope_denom_pos M.ν_pos M.ν_lt Ue Ui
  refine ⟨⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩, fun a => ?_, fun a => ?_⟩
  · have c : μ * D = 1 := by simp only [D]; linear_combination a + b
    refine ⟨c, (eq_div_iff hD.ne').2 ?_⟩
    simp only [D] at c ⊢
    linear_combination (M.ν * u' Ue + (1 - M.ν) * u' Ui) * a - M.ν * u' Ue * c
  · rw [eq_div_iff hD.ne'] at b
    have hx : (-M.ν + l + μ * M.ν * u' Ue) * D = 0 := by
      simp only [D] at a b ⊢
      linear_combination b + M.ν * u' Ue * a
    have hx' := (mul_eq_zero.1 hx).resolve_right hD.ne'
    refine ⟨hx', ?_⟩
    simp only [D] at a
    linear_combination a - hx'
  · by_contra hc
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) hD.le]
  · exact div_nonneg (mul_nonneg (mul_pos M.ν_pos M.one_sub_ν_pos).le
      (sub_nonneg.2 (h.anti.antitone a))) hD.le

/-- **(2.152)-(2.158)** (Laffont-Martimort, p. 90): the Lagrangian proof is valid. Let `qi > 0` and
`(qL, qi, Ue, Ui)` satisfy the two binding constraints and the first-order conditions, with the
multipliers `l`, `μ`. Then it maximises the Lagrangian over **all** outputs `≥ 0` and all rents;
hence it is optimal. -/
theorem equation_2_152 {u u' : ℝ → ℝ} (h : UtilityFn u u') {qi Ue Ui l μ : ℝ} (hq : 0 < qi)
    (hμ : 0 ≤ μ) (h1 : -M.ν + l + μ * M.ν * u' Ue = 0)
    (h2 : -(1 - M.ν) - l + μ * (1 - M.ν) * u' Ui = 0)
    (h3 : M.S' qi = M.θH + l / (1 - M.ν) * M.Δθ) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M.lagrangian u x y a b l μ ≤ M.lagrangian u M.qL qi Ue Ui l μ := by
  have hν := M.one_sub_ν_pos
  have c1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 x hx) M.ν_pos.le
  have c2 := mul_le_mul_of_nonneg_left (M.surplus.concaveFn.le_tangent hq hy) hν.le
  have c3 := mul_le_mul_of_nonneg_left (h.le_tangent Ue a) (mul_nonneg hμ M.ν_pos.le)
  have c4 := mul_le_mul_of_nonneg_left (h.le_tangent Ui b) (mul_nonneg hμ hν.le)
  simp only at c1
  rw [h3] at c2
  have e : (1 - M.ν) * (M.S qi + (M.θH + l / (1 - M.ν) * M.Δθ) * (y - qi)) =
      (1 - M.ν) * M.S qi + ((1 - M.ν) * M.θH + l * M.Δθ) * (y - qi) := by field_simp
  rw [e] at c2
  have f1 : μ * M.ν * u' Ue * (a - Ue) = (M.ν - l) * (a - Ue) := by
    linear_combination (a - Ue) * h1
  have f2 : μ * (1 - M.ν) * u' Ui * (b - Ui) = ((1 - M.ν) + l) * (b - Ui) := by
    linear_combination (b - Ui) * h2
  unfold lagrangian
  nlinarith

/-- **(2.158)** (Laffont-Martimort, p. 90), corrected. The first-order condition of (2.152) in the
inefficient type's output is `S'(qi) = θH + l/(1 - ν) Δθ`; the printed condition has an additional
factor `1/μ`. With the multiplier (2.156) the corrected condition is exactly (2.65). -/
theorem equation_2_158 {u u' : ℝ → ℝ} (h : UtilityFn u u') {qi Ue Ui l μ : ℝ} (hq : 0 < qi)
    (hl : l = M.ν * (1 - M.ν) * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui)) :
    (OutputMax (fun q => M.lagrangian u M.qL q Ue Ui l μ) qi ↔
      M.S' qi = M.θH + l / (1 - M.ν) * M.Δθ) ∧
      M.θH + l / (1 - M.ν) * M.Δθ =
        M.θH + M.ν * (u' Ui - u' Ue) / (M.ν * u' Ue + (1 - M.ν) * u' Ui) * M.Δθ := by
  have hν := M.one_sub_ν_pos
  have hc := (M.surplus.net (M.θH + l / (1 - M.ν) * M.Δθ))
  constructor
  · rw [← sub_eq_zero, ← hc.max_iff_foc hq]
    have e : ∀ q, M.lagrangian u M.qL q Ue Ui l μ =
        (1 - M.ν) * (M.S q - (M.θH + l / (1 - M.ν) * M.Δθ) * q) + M.lagrangian u M.qL 0 Ue Ui l μ :=
      fun q => by
        unfold lagrangian; rw [M.surplus.zero]; field_simp; ring
    refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
    simp only [e x, e qi, add_le_add_iff_right]
    exact mul_le_mul_iff_right₀ hν
  · rw [hl]
    have := (h.slope_denom_pos M.ν_pos M.ν_lt Ue Ui).ne'
    field_simp

end BasicModel

end Incentives.RentExtraction
