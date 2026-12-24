/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.EffortCost
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The income taxation model (Section 7.2.4, Example 2)

Laffont and Martimort, pp. 278-280. An agent with productivity `θ` and effort `e` earns the
observable income `q = θ e`, pays the tax `τ` and has the utility `q - τ - ψ(q/θ)`. The government
maximises a concave social welfare function subject to incentive compatibility and its budget.

* `taxation_existsUnique`, `taxation_optimal_iff`: the unique optimum among all feasible tax menus;
* `equation_7_57_7_62`: the multipliers and the first-order conditions, derived;
* `claim_7_taxation_optimum`: the budget and (7.54) bind, the most productive agent has the
  first-best effort, the other agent less, and the utilities differ;
* `claim_7_taxation_firstBest`: complete information;
* `taxSchedule_implements`, `claim_7_marginal_tax`, `claim_7_marginal_tax_kink`: the income tax.

Corrections.
* (7.55): the last expression should be `Ū - Φ(ē θ̄/θ)`.
* (7.62): the argument of `Φ'` is the effort of the *less* productive agent.
* The first-order condition for an income tax is `θ (1 - τ'(θe)) = ψ'(e)`, not `θ - τ'(θe) = ψ'(e)`.
* No tax that implements the optimum is differentiable at the income of the less productive agent;
  the marginal tax rate there is a one-sided derivative.
-/

namespace Incentives.MixedModels

/-- A function on `[a, ∞)` that is largest at `a` has a nonpositive right-hand derivative there. -/
theorem right_deriv_nonpos {f : ℝ → ℝ} {d a : ℝ} (hd : HasDerivWithinAt f d (Set.Ioi a) a)
    (h : ∀ x, a < x → f x ≤ f a) : d ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).1 hd
  refine le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h x hx)) (sub_pos.2 hx).le

/-- A function on `(-∞, a]` that is largest at `a`, among the points near `a`, has a nonnegative
left-hand derivative there. -/
theorem left_deriv_nonneg {f : ℝ → ℝ} {d a b : ℝ} (hb : b < a)
    (hd : HasDerivWithinAt f d (Set.Iio a) a) (h : ∀ x, b < x → x < a → f x ≤ f a) : 0 ≤ d := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Iio)).1 hd
  have hev : ∀ᶠ x in nhdsWithin a (Set.Iio a), b < x :=
    nhdsWithin_le_nhds (lt_mem_nhds hb)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, hev] with x hx hbx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (h x hbx hx)) (sub_neg.2 hx).le

/-- **The taxation model** (Laffont-Martimort, p. 278). `θL < θH` are the productivities, `ν` is the
probability of the high one, `G` the social welfare function with a positive, strictly decreasing
derivative. Every type wants to exert some effort (`ψ'(0) < θL`), and some effort is excessive. -/
structure TaxModel where
  /-- The low productivity. -/
  θL : ℝ
  /-- The high productivity. -/
  θH : ℝ
  /-- The probability of the high productivity. -/
  ν : ℝ
  /-- The disutility of effort. -/
  ψ : ℝ → ℝ
  /-- The marginal disutility of effort. -/
  ψ' : ℝ → ℝ
  /-- The social welfare function. -/
  G : ℝ → ℝ
  /-- Its derivative. -/
  G' : ℝ → ℝ
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  effort : EffortCost ψ ψ'
  start : ψ' 0 < θL
  attain : ∃ e, θH ≤ ψ' e
  G_deriv : ∀ x, HasDerivAt G (G' x) x
  G'_pos : ∀ x, 0 < G' x
  G'_anti : StrictAnti G'

/-- An example: `ψ(e) = e²/2`, productivities `1` and `2`, `G(U) = -exp(-U)`. -/
noncomputable def expTax : TaxModel where
  θL := 1
  θH := 2
  ν := 1 / 2
  ψ := fun e => max e 0 ^ 2 / 2
  ψ' := fun e => max e 0
  G := fun x => -Real.exp (-x)
  G' := fun x => Real.exp (-x)
  θL_pos := by norm_num
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  effort := quadraticEffort
  start := by norm_num
  attain := ⟨2, le_max_left _ _⟩
  G_deriv := fun x => by
    have := ((hasDerivAt_id x).neg.exp).neg
    refine this.congr_deriv ?_
    simp
  G'_pos := fun x => Real.exp_pos _
  G'_anti := fun _ _ h => Real.exp_lt_exp.2 (neg_lt_neg h)

/-- A tax menu: income and tax intended for the high and the low productivity. -/
structure TaxMenu where
  /-- The income of the highly productive agent. -/
  qH : ℝ
  /-- His tax. -/
  τH : ℝ
  /-- The income of the less productive agent. -/
  qL : ℝ
  /-- His tax. -/
  τL : ℝ

namespace TaxModel

variable (M : TaxModel)

theorem θH_pos : 0 < M.θH := M.θL_pos.trans M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

/-- The ratio `θ/θ̄` of the productivities. -/
noncomputable def ρ : ℝ := M.θL / M.θH

theorem ρ_pos : 0 < M.ρ := div_pos M.θL_pos M.θH_pos

theorem ρ_lt : M.ρ < 1 := (div_lt_one M.θH_pos).2 M.θ_lt

theorem ρ_mul : M.ρ * M.θH = M.θL := div_mul_cancel₀ _ M.θH_pos.ne'

/-- `Φ(e) = ψ(e) - ψ(e θ/θ̄)`: the effort cost that the productive agent saves when he earns the
income of an agent of low productivity with effort `e`. -/
noncomputable def Phi (e : ℝ) : ℝ := M.ψ e - M.ψ (M.ρ * e)

/-- The derivative of `Φ`. -/
noncomputable def Phi' (e : ℝ) : ℝ := M.ψ' e - M.ρ * M.ψ' (M.ρ * e)

theorem psi_scaled_deriv (e : ℝ) :
    HasDerivAt (fun e => M.ψ (M.ρ * e)) (M.ρ * M.ψ' (M.ρ * e)) e := by
  have h1 : HasDerivAt (fun e : ℝ => M.ρ * e) M.ρ e := by
    simpa using (hasDerivAt_id e).const_mul M.ρ
  exact ((M.effort.deriv (M.ρ * e)).comp e h1).congr_deriv (mul_comm _ _)

theorem Phi_deriv (e : ℝ) : HasDerivAt M.Phi (M.Phi' e) e :=
  (M.effort.deriv e).sub (M.psi_scaled_deriv e)

theorem Phi'_ge {e : ℝ} (he : 0 ≤ e) : (1 - M.ρ) * M.ψ' e ≤ M.Phi' e := by
  have h1 := M.effort.mono (show M.ρ * e ≤ e by nlinarith [M.ρ_lt])
  have h2 := mul_le_mul_of_nonneg_left h1 M.ρ_pos.le
  rw [Phi']; linarith

theorem Phi'_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ M.Phi' e :=
  (mul_nonneg (sub_pos.2 M.ρ_lt).le (M.effort.nonneg e)).trans (M.Phi'_ge he)

theorem Phi_zero : M.Phi 0 = 0 := by simp [Phi]

/-- **p. 279.** `Φ` is increasing and convex on the efforts `e ≥ 0`. -/
theorem claim_7_tax_Phi : MonotoneOn M.Phi (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) M.Phi := by
  have hc : ContinuousOn M.Phi (Set.Ici 0) :=
    fun e _ => (M.Phi_deriv e).continuousAt.continuousWithinAt
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
      (fun e _ => (M.Phi_deriv e).differentiableAt.differentiableWithinAt) fun e he => ?_
    rw [interior_Ici] at he
    rw [(M.Phi_deriv e).deriv]; exact M.Phi'_nonneg (le_of_lt he)
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hc
      (fun e _ => (M.Phi_deriv e).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici, show deriv M.Phi = M.Phi' from funext fun e => (M.Phi_deriv e).deriv]
    exact (M.effort.scaled_mono M.ρ_pos M.ρ_lt.le).mono Set.Ioi_subset_Ici_self

theorem Phi_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ M.Phi e := by
  rw [← M.Phi_zero]; exact M.claim_7_tax_Phi.1 (Set.mem_Ici.2 le_rfl) he he

/-! ### First-best efforts -/

/-- The surplus `θ e - ψ(e)`. -/
def surplus (θ e : ℝ) : ℝ := θ * e - M.ψ e

/-- For a productivity between `θ` and `θ̄` there is exactly one effort with `ψ'(e) = θ`. It is
positive and is the only maximiser of the surplus. -/
theorem first_existsUnique {θ : ℝ} (h1 : M.θL ≤ θ) (h2 : θ ≤ M.θH) :
    ∃ e, 0 < e ∧ M.ψ' e = θ ∧ (∀ x, M.surplus θ x ≤ M.surplus θ e) ∧
      (∀ x, M.surplus θ e ≤ M.surplus θ x → x = e) ∧ ∀ x, M.ψ' x = θ → x = e := by
  obtain ⟨b, hb⟩ := M.attain
  have h0 : M.ψ' 0 < θ := M.start.trans_le h1
  have hb0 : 0 ≤ b := by
    by_contra hc
    linarith [M.effort.mono (not_le.1 hc).le]
  obtain ⟨e, he, hψ⟩ := intermediate_value_Icc hb0 M.effort.continuous_deriv.continuousOn
    ⟨h0.le, h2.trans hb⟩
  have hu : ∀ x, M.ψ' x = θ → x = e := by
    intro x hx
    rcases lt_trichotomy x e with h | h | h
    · exact absurd (M.effort.lt_of_exists ⟨0, by rw [hψ]; exact h0⟩ h) (by rw [hx, hψ]; simp)
    · exact h
    · exact absurd (M.effort.lt_of_exists ⟨0, by rw [hx]; exact h0⟩ h) (by rw [hx, hψ]; simp)
  have hd : ∀ x, HasDerivAt (fun x => M.ψ x - θ * x) (M.ψ' x - θ) x := fun x =>
    ((M.effort.deriv x).sub ((hasDerivAt_id x).const_mul θ)).congr_deriv (by rw [mul_one])
  have hm : Monotone fun x => M.ψ' x - θ := fun _ _ h => sub_le_sub_right (M.effort.mono h) θ
  have hbest := (min_iff_deriv_zero hd hm e).2 (sub_eq_zero.2 hψ)
  refine ⟨e, lt_of_le_of_ne he.1 fun h => ?_, hψ, fun x => ?_, fun x hx => ?_, hu⟩
  · rw [← h] at hψ; exact h0.ne hψ
  · have := hbest x
    simp only [surplus]; linarith
  · refine hu x (sub_eq_zero.1 ((min_iff_deriv_zero hd hm x).1 fun y => ?_))
    have := hbest y
    simp only [surplus] at hx
    linarith

/-- The first-best effort `ē*` of the high productivity. -/
noncomputable def eHs : ℝ := (M.first_existsUnique M.θ_lt.le le_rfl).choose

/-- The first-best effort `e*` of the low productivity. -/
noncomputable def eLs : ℝ := (M.first_existsUnique le_rfl M.θ_lt.le).choose

theorem eHs_spec : 0 < M.eHs ∧ M.ψ' M.eHs = M.θH ∧
    (∀ x, M.surplus M.θH x ≤ M.surplus M.θH M.eHs) ∧
    (∀ x, M.surplus M.θH M.eHs ≤ M.surplus M.θH x → x = M.eHs) ∧ ∀ x, M.ψ' x = M.θH → x = M.eHs :=
  (M.first_existsUnique M.θ_lt.le le_rfl).choose_spec

theorem eLs_spec : 0 < M.eLs ∧ M.ψ' M.eLs = M.θL ∧
    (∀ x, M.surplus M.θL x ≤ M.surplus M.θL M.eLs) ∧
    (∀ x, M.surplus M.θL M.eLs ≤ M.surplus M.θL x → x = M.eLs) ∧ ∀ x, M.ψ' x = M.θL → x = M.eLs :=
  (M.first_existsUnique le_rfl M.θ_lt.le).choose_spec

theorem eLs_lt : M.eLs < M.eHs := by
  by_contra h
  have := M.effort.mono (not_lt.1 h)
  rw [M.eHs_spec.2.1, M.eLs_spec.2.1] at this
  exact absurd M.θ_lt (not_lt.2 this)

/-! ### Tax menus -/

/-- The utility of an agent of productivity `θ` who earns `q` and pays `τ`. -/
noncomputable def utility (θ q τ : ℝ) : ℝ := q - τ - M.ψ (q / θ)

/-- A feasible tax menu: nonnegative incomes, the incentive constraints (7.54) and (7.55), and the
government's budget. -/
def Feasible (m : TaxMenu) : Prop :=
  (0 ≤ m.qH ∧ 0 ≤ m.qL) ∧
    (M.utility M.θH m.qL m.τL ≤ M.utility M.θH m.qH m.τH ∧
      M.utility M.θL m.qH m.τH ≤ M.utility M.θL m.qL m.τL) ∧
    0 ≤ M.ν * m.τH + (1 - M.ν) * m.τL

/-- Social welfare `ν G(Ū) + (1 - ν) G(U)`. -/
noncomputable def welfare (m : TaxMenu) : ℝ :=
  M.ν * M.G (M.utility M.θH m.qH m.τH) + (1 - M.ν) * M.G (M.utility M.θL m.qL m.τL)

/-- An optimal menu is feasible and gives at least the welfare of every feasible menu. -/
def Optimal (m : TaxMenu) : Prop :=
  M.Feasible m ∧ ∀ x, M.Feasible x → M.welfare x ≤ M.welfare m

/-- **(7.54)-(7.56)** (Laffont-Martimort, pp. 278-279), with (7.55) corrected: the constraints in
terms of the utilities `Ū`, `U` and the efforts `ē = q̄/θ̄`, `e = q/θ`. -/
theorem equation_7_54_7_56 (m : TaxMenu) :
    let UH := M.utility M.θH m.qH m.τH
    let UL := M.utility M.θL m.qL m.τL
    let eH := m.qH / M.θH
    let eL := m.qL / M.θL
    M.utility M.θH m.qL m.τL = UL + M.Phi eL ∧
      M.utility M.θL m.qH m.τH = UH - M.Phi (eH * (M.θH / M.θL)) ∧
      M.ν * m.τH + (1 - M.ν) * m.τL = M.ν * (M.θH * eH - M.ψ eH) +
        (1 - M.ν) * (M.θL * eL - M.ψ eL) - (M.ν * UH + (1 - M.ν) * UL) ∧
      (M.Feasible m ↔ (0 ≤ eH ∧ 0 ≤ eL) ∧ UH ≥ UL + M.Phi eL ∧
        UL ≥ UH - M.Phi (eH * (M.θH / M.θL)) ∧
        M.ν * (M.θH * eH - M.ψ eH) + (1 - M.ν) * (M.θL * eL - M.ψ eL) ≥
          M.ν * UH + (1 - M.ν) * UL) := by
  have hH := M.θH_pos
  have hL := M.θL_pos
  have a1 : M.utility M.θH m.qL m.τL =
      M.utility M.θL m.qL m.τL + M.Phi (m.qL / M.θL) := by
    have : M.ρ * (m.qL / M.θL) = m.qL / M.θH := by simp only [ρ]; field_simp
    simp only [utility, Phi, this]; ring
  have a2 : M.utility M.θL m.qH m.τH =
      M.utility M.θH m.qH m.τH - M.Phi (m.qH / M.θH * (M.θH / M.θL)) := by
    have e1 : m.qH / M.θH * (M.θH / M.θL) = m.qH / M.θL := by field_simp
    have e2 : M.ρ * (m.qH / M.θL) = m.qH / M.θH := by simp only [ρ]; field_simp
    simp only [utility, Phi, e1, e2]; ring
  have a3 : M.ν * m.τH + (1 - M.ν) * m.τL = M.ν * (M.θH * (m.qH / M.θH) - M.ψ (m.qH / M.θH)) +
      (1 - M.ν) * (M.θL * (m.qL / M.θL) - M.ψ (m.qL / M.θL)) -
        (M.ν * M.utility M.θH m.qH m.τH + (1 - M.ν) * M.utility M.θL m.qL m.τL) := by
    rw [mul_div_cancel₀ _ hH.ne', mul_div_cancel₀ _ hL.ne']
    simp only [utility]; ring
  refine ⟨a1, a2, a3, ?_⟩
  have b1 : 0 ≤ m.qH / M.θH ↔ 0 ≤ m.qH :=
    ⟨fun h => by simpa [mul_div_cancel₀ _ hH.ne'] using mul_nonneg hH.le h,
      fun h => div_nonneg h hH.le⟩
  have b2 : 0 ≤ m.qL / M.θL ↔ 0 ≤ m.qL :=
    ⟨fun h => by simpa [mul_div_cancel₀ _ hL.ne'] using mul_nonneg hL.le h,
      fun h => div_nonneg h hL.le⟩
  rw [Feasible, a1, a2, a3, b1, b2, sub_nonneg, and_assoc (a := M.utility M.θL m.qL m.τL + _ ≤ _)]

/-- **(7.55) as printed is false** (Laffont-Martimort, p. 278): the less productive agent's payoff
from the other contract is not `Ū - Φ(ē)`. -/
theorem equation_7_55_printed_false : ∃ M : TaxModel, ∃ m : TaxMenu,
    M.utility M.θL m.qH m.τH ≠ M.utility M.θH m.qH m.τH - M.Phi (m.qH / M.θH) := by
  refine ⟨expTax, ⟨2, 0, 0, 0⟩, ?_⟩
  simp only [utility, Phi, ρ, expTax]
  norm_num

/-! ### The reduced problem -/

/-- The total surplus per head when the productive agent has his first-best effort and the other
agent the effort `e`. -/
noncomputable def resources (e : ℝ) : ℝ :=
  M.ν * M.surplus M.θH M.eHs + (1 - M.ν) * M.surplus M.θL e

/-- The utility `Ū` when the budget and (7.54) bind. -/
noncomputable def UH (e : ℝ) : ℝ := M.resources e + (1 - M.ν) * M.Phi e

/-- The utility `U` when the budget and (7.54) bind. -/
noncomputable def UL (e : ℝ) : ℝ := M.resources e - M.ν * M.Phi e

/-- Welfare as a function of the effort `e` of the less productive agent. -/
noncomputable def W (e : ℝ) : ℝ := M.ν * M.G (M.UH e) + (1 - M.ν) * M.G (M.UL e)

theorem G_tangent (a x : ℝ) : M.G x ≤ M.G a + M.G' a * (x - a) ∧
    (M.G a + M.G' a * (x - a) ≤ M.G x → x = a) := by
  have hd : ∀ y, HasDerivAt (fun y => M.G' a * y - M.G y) (M.G' a - M.G' y) y := fun y =>
    (((hasDerivAt_id y).const_mul _).sub (M.G_deriv y)).congr_deriv (by rw [mul_one])
  have hm : Monotone fun y => M.G' a - M.G' y := fun _ _ h =>
    sub_le_sub_left (M.G'_anti.antitone h) _
  have h1 := (min_iff_deriv_zero hd hm a).2 (sub_self _)
  refine ⟨by linarith [h1 x], fun h => ?_⟩
  have h2 := (min_iff_deriv_zero hd hm x).1 fun y => by linarith [h1 y]
  exact (M.G'_anti.injective (sub_eq_zero.1 h2)).symm

theorem G_mono : Monotone M.G := monotone_of_hasDerivAt_nonneg M.G_deriv fun x => (M.G'_pos x).le

/-- Among utilities with mean at most `R` and difference at least `D ≥ 0`, welfare is largest, only,
at mean `R` and difference `D`. -/
theorem welfare_bound {R D x y : ℝ} (hD : 0 ≤ D) (h1 : M.ν * x + (1 - M.ν) * y ≤ R)
    (h2 : D ≤ x - y) :
    M.ν * M.G x + (1 - M.ν) * M.G y ≤
        M.ν * M.G (R + (1 - M.ν) * D) + (1 - M.ν) * M.G (R - M.ν * D) ∧
      (M.ν * M.G (R + (1 - M.ν) * D) + (1 - M.ν) * M.G (R - M.ν * D) ≤
        M.ν * M.G x + (1 - M.ν) * M.G y → x = R + (1 - M.ν) * D ∧ y = R - M.ν * D) := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  set a := R + (1 - M.ν) * D with ha
  set b := R - M.ν * D with hb
  have hab : b ≤ a := by rw [ha, hb]; linarith
  have tx := M.G_tangent a x
  have ty := M.G_tangent b y
  have hg := M.G'_anti.antitone hab
  have ga := M.G'_pos a
  have e1 : M.ν * (x - a) + (1 - M.ν) * (y - b) ≤ 0 := by rw [ha, hb]; linarith
  have e2 : y - b ≤ x - a := by rw [ha, hb]; linarith
  have e3 : y - b ≤ 0 := by nlinarith
  have k1 := mul_nonneg ga.le (neg_nonneg.2 e1)
  have k2 := mul_nonneg (mul_nonneg n1.le (sub_nonneg.2 hg)) (neg_nonneg.2 e3)
  have key : M.ν * (M.G' a * (x - a)) + (1 - M.ν) * (M.G' b * (y - b)) ≤ 0 := by linarith
  have t1 := mul_le_mul_of_nonneg_left tx.1 n0.le
  have t2 := mul_le_mul_of_nonneg_left ty.1 n1.le
  refine ⟨by linarith, fun h => ⟨tx.2 ?_, ty.2 ?_⟩⟩
  · exact le_of_mul_le_mul_left (by linarith) n0
  · exact le_of_mul_le_mul_left (by linarith) n1

/-- Every feasible menu gives at most the welfare `W(e)` at the effort of its less productive agent,
and strictly less unless the productive agent's effort is first best and the budget and (7.54) bind.
-/
theorem taxation_bound {m : TaxMenu} (h : M.Feasible m) :
    0 ≤ m.qL / M.θL ∧ M.welfare m ≤ M.W (m.qL / M.θL) ∧
      (M.W (m.qL / M.θL) ≤ M.welfare m → m.qH / M.θH = M.eHs ∧
        M.utility M.θH m.qH m.τH = M.UH (m.qL / M.θL) ∧
        M.utility M.θL m.qL m.τL = M.UL (m.qL / M.θL)) := by
  obtain ⟨-, -, -, hi⟩ := M.equation_7_54_7_56 m
  obtain ⟨⟨-, h2⟩, h3, -, h5⟩ := hi.1 h
  have hs := mul_le_mul_of_nonneg_left (M.eHs_spec.2.2.1 (m.qH / M.θH)) M.ν_pos.le
  have hR : M.ν * M.utility M.θH m.qH m.τH + (1 - M.ν) * M.utility M.θL m.qL m.τL ≤
      M.resources (m.qL / M.θL) := by
    simp only [resources, surplus] at hs ⊢; linarith
  obtain ⟨b1, b2⟩ := M.welfare_bound (M.Phi_nonneg h2) hR (by linarith)
  refine ⟨h2, b1, fun hw => ?_⟩
  obtain ⟨c1, c2⟩ := b2 hw
  refine ⟨M.eHs_spec.2.2.2.1 _ (le_of_mul_le_mul_left ?_ M.ν_pos), c1, c2⟩
  rw [c1, c2] at h5
  simp only [resources, surplus] at h5 ⊢
  linarith

/-- The menu with the first-best effort for the productive agent, effort `e` for the other agent,
and binding budget and (7.54). -/
noncomputable def menuAt (e : ℝ) : TaxMenu :=
  ⟨M.θH * M.eHs, M.θH * M.eHs - M.ψ M.eHs - M.UH e, M.θL * e, M.θL * e - M.ψ e - M.UL e⟩

theorem menuAt_values (e : ℝ) : (M.menuAt e).qH / M.θH = M.eHs ∧ (M.menuAt e).qL / M.θL = e ∧
    M.utility M.θH (M.menuAt e).qH (M.menuAt e).τH = M.UH e ∧
    M.utility M.θL (M.menuAt e).qL (M.menuAt e).τL = M.UL e := by
  have e1 : (M.menuAt e).qH / M.θH = M.eHs := mul_div_cancel_left₀ _ M.θH_pos.ne'
  have e2 : (M.menuAt e).qL / M.θL = e := mul_div_cancel_left₀ _ M.θL_pos.ne'
  refine ⟨e1, e2, ?_, ?_⟩
  · simp only [utility, e1]; simp only [menuAt]; ring
  · simp only [utility, e2]; simp only [menuAt]; ring

theorem menuAt_feasible {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ M.eLs) : M.Feasible (M.menuAt e) := by
  obtain ⟨-, -, -, hi⟩ := M.equation_7_54_7_56 (M.menuAt e)
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values e
  rw [v1, v2, v3, v4] at hi
  have hr : 1 ≤ M.θH / M.θL := (one_le_div M.θL_pos).2 M.θ_lt.le
  have h2 : e ≤ M.eHs * (M.θH / M.θL) :=
    (h1.trans M.eLs_lt.le).trans (le_mul_of_one_le_right M.eHs_spec.1.le hr)
  have h3 := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans h2)) h2
  refine hi.2 ⟨⟨M.eHs_spec.1.le, h0⟩, ?_, ?_, ?_⟩
  · simp only [UH, UL]; linarith
  · simp only [UH, UL]; linarith
  · simp only [UH, UL, resources, surplus]; linarith

/-! ### The effort of the less productive agent -/

theorem surplus_deriv (θ e : ℝ) : HasDerivAt (M.surplus θ) (θ - M.ψ' e) e :=
  (((hasDerivAt_id e).const_mul θ).sub (M.effort.deriv e)).congr_deriv (by rw [mul_one])

theorem resources_deriv (e : ℝ) :
    HasDerivAt M.resources ((1 - M.ν) * (M.θL - M.ψ' e)) e :=
  ((M.surplus_deriv M.θL e).const_mul (1 - M.ν)).const_add _

/-- The derivative of `W`. -/
theorem W_deriv (e : ℝ) : HasDerivAt M.W ((1 - M.ν) *
    ((M.θL - M.ψ' e) * (M.ν * M.G' (M.UH e) + (1 - M.ν) * M.G' (M.UL e)) -
      M.ν * (M.G' (M.UL e) - M.G' (M.UH e)) * M.Phi' e)) e := by
  have h1 : HasDerivAt M.UH ((1 - M.ν) * (M.θL - M.ψ' e) + (1 - M.ν) * M.Phi' e) e :=
    (M.resources_deriv e).add ((M.Phi_deriv e).const_mul _)
  have h2 : HasDerivAt M.UL ((1 - M.ν) * (M.θL - M.ψ' e) - M.ν * M.Phi' e) e :=
    (M.resources_deriv e).sub ((M.Phi_deriv e).const_mul _)
  refine ((((M.G_deriv _).comp e h1).const_mul M.ν).add
    (((M.G_deriv _).comp e h2).const_mul (1 - M.ν))).congr_deriv ?_
  ring

/-- **Existence and uniqueness** of the effort of the less productive agent. -/
theorem effort_existsUnique : ∃! e, 0 ≤ e ∧ ∀ x, 0 ≤ x → M.W x ≤ M.W e := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  have hcont : Continuous M.W := continuous_iff_continuousAt.2 fun e => (M.W_deriv e).continuousAt
  obtain ⟨e, he, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 M.eLs_spec.1.le) hcont.continuousOn
  have hbest : ∀ x, 0 ≤ x → M.W x ≤ M.W e := by
    intro x hx
    rcases le_total x M.eLs with h | h
    · exact hmax ⟨hx, h⟩
    · refine le_trans ?_ (hmax ⟨M.eLs_spec.1.le, le_rfl⟩)
      have h1 := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 M.eLs_spec.1.le) (Set.mem_Ici.2 hx) h
      have h2 := mul_le_mul_of_nonneg_left (M.eLs_spec.2.2.1 x) n1.le
      refine (M.welfare_bound (M.Phi_nonneg M.eLs_spec.1.le) ?_ ?_).1
      · simp only [UH, UL, resources]; linarith
      · simp only [UH, UL]; linarith
  refine ⟨e, ⟨he.1, hbest⟩, ?_⟩
  have strict : ∀ a b, 0 ≤ a → a < b → (∀ x, 0 ≤ x → M.W x ≤ M.W a) →
      (∀ x, 0 ≤ x → M.W x ≤ M.W b) → False := by
    intro a b ha hab hA hB
    have hb : 0 ≤ b := ha.trans hab.le
    have hW : M.W a = M.W b := le_antisymm (hB a ha) (hA b hb)
    have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have ψc : ConvexOn ℝ Set.univ M.ψ := by
      refine Monotone.convexOn_univ_of_deriv (fun x => (M.effort.deriv x).differentiableAt) ?_
      rw [show deriv M.ψ = M.ψ' from funext fun x => (M.effort.deriv x).deriv]
      exact M.effort.mono
    set m := 1 / 2 * a + 1 / 2 * b with hm
    have hm0 : 0 ≤ m := by rw [hm]; linarith
    have c1 := ψc.2 (Set.mem_univ a) (Set.mem_univ b) hp hp hs
    have c2 := ψc.2 (Set.mem_univ (M.ρ * a)) (Set.mem_univ (M.ρ * b)) hp hp hs
    have c3 := M.claim_7_tax_Phi.2.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hp hp hs
    simp only [smul_eq_mul] at c1 c2 c3
    rw [show 1 / 2 * (M.ρ * a) + 1 / 2 * (M.ρ * b) = M.ρ * m by rw [hm]; ring] at c2
    rw [← hm] at c1 c3
    have hS : 1 / 2 * M.surplus M.θL a + 1 / 2 * M.surplus M.θL b ≤ M.surplus M.θL m := by
      simp only [surplus]; rw [hm]; rw [hm] at c1; linarith
    have uH : 1 / 2 * M.UH a + 1 / 2 * M.UH b ≤ M.UH m := by
      have e1 : ∀ x, M.UH x = M.ν * M.surplus M.θH M.eHs +
          (1 - M.ν) * (M.θL * x - M.ψ (M.ρ * x)) := fun x => by
        simp only [UH, resources, surplus, Phi]; ring
      have := mul_le_mul_of_nonneg_left c2 n1.le
      rw [e1, e1, e1]
      have e2 : M.θL * m = 1 / 2 * (M.θL * a) + 1 / 2 * (M.θL * b) := by rw [hm]; ring
      rw [e2]; linarith
    have uL : 1 / 2 * M.UL a + 1 / 2 * M.UL b ≤ M.UL m := by
      have k1 := mul_le_mul_of_nonneg_left hS n1.le
      have k2 := mul_le_mul_of_nonneg_left c3 n0.le
      simp only [UL, resources]; linarith
    have key : ∀ x y, 1 / 2 * M.G x + 1 / 2 * M.G y ≤ M.G (1 / 2 * x + 1 / 2 * y) ∧
        (M.G (1 / 2 * x + 1 / 2 * y) ≤ 1 / 2 * M.G x + 1 / 2 * M.G y → x = y) := by
      intro x y
      have t1 := M.G_tangent (1 / 2 * x + 1 / 2 * y) x
      have t2 := M.G_tangent (1 / 2 * x + 1 / 2 * y) y
      set g := M.G' (1 / 2 * x + 1 / 2 * y)
      have e1 : g * (x - (1 / 2 * x + 1 / 2 * y)) + g * (y - (1 / 2 * x + 1 / 2 * y)) = 0 := by
        ring
      refine ⟨by linarith [t1.1, t2.1], fun h => ?_⟩
      have := t1.2 (by linarith [t2.1])
      linarith
    have kH := key (M.UH a) (M.UH b)
    have kL := key (M.UL a) (M.UL b)
    have gH := kH.1.trans (M.G_mono uH)
    have gL := kL.1.trans (M.G_mono uL)
    have hmid := hA m hm0
    have pH := mul_le_mul_of_nonneg_left gH n0.le
    have pL := mul_le_mul_of_nonneg_left gL n1.le
    simp only [W] at hW hmid
    have eqH := kH.2 (by
      have h1 := M.G_mono uH
      refine h1.trans (le_of_mul_le_mul_left ?_ n0)
      linarith)
    have eqL := kL.2 (by
      have h1 := M.G_mono uL
      refine h1.trans (le_of_mul_le_mul_left ?_ n1)
      linarith)
    have eR : M.surplus M.θL a = M.surplus M.θL b := by
      have : (1 - M.ν) * M.surplus M.θL a = (1 - M.ν) * M.surplus M.θL b := by
        simp only [UH, UL, resources] at eqH eqL
        linear_combination M.ν * eqH + (1 - M.ν) * eqL
      exact mul_left_cancel₀ n1.ne' this
    have eΦ : M.Phi a = M.Phi b := by simp only [UH, UL] at eqH eqL; linarith
    have hmono : MonotoneOn (fun x => M.Phi x - (1 - M.ρ) * M.ψ x) (Set.Ici 0) := by
      have hd : ∀ x, HasDerivAt (fun x => M.Phi x - (1 - M.ρ) * M.ψ x)
          (M.Phi' x - (1 - M.ρ) * M.ψ' x) x := fun x =>
        (M.Phi_deriv x).sub ((M.effort.deriv x).const_mul _)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact sub_nonneg.2 (M.Phi'_ge (le_of_lt hx))
    have h1 := hmono (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hab.le
    simp only [eΦ] at h1
    simp only [surplus] at eR
    have h2 : M.ψ b - M.ψ a = M.θL * (b - a) := by linarith
    have h3 : 0 < (1 - M.ρ) * (M.ψ b - M.ψ a) := by
      rw [h2]; exact mul_pos (sub_pos.2 M.ρ_lt) (mul_pos M.θL_pos (sub_pos.2 hab))
    linarith
  rintro y ⟨hy0, hy⟩
  rcases lt_trichotomy y e with h | h | h
  · exact (strict _ _ hy0 h hy hbest).elim
  · exact h
  · exact (strict _ _ he.1 h hbest hy).elim

/-- The second-best effort `e^SB` of the less productive agent. -/
noncomputable def eSB : ℝ := M.effort_existsUnique.exists.choose

theorem eSB_spec : 0 ≤ M.eSB ∧ ∀ x, 0 ≤ x → M.W x ≤ M.W M.eSB :=
  M.effort_existsUnique.exists.choose_spec

/-- **(7.62) and its consequences** (Laffont-Martimort, p. 280), with the argument of `Φ'`
corrected: the effort is positive, satisfies the first-order condition, and is below the first best;
the utilities differ, and `Φ` and `Φ'` are positive at this effort. -/
theorem equation_7_62 : 0 < M.eSB ∧
    M.ψ' M.eSB = M.θL - M.ν * (M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB)) /
      (M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB)) * M.Phi' M.eSB ∧
    M.eSB < M.eLs ∧ M.ψ' M.eSB < M.θL ∧ 0 < M.Phi' M.eSB ∧ 0 < M.Phi M.eSB ∧
    M.UL M.eSB < M.UH M.eSB := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  obtain ⟨h0, hm⟩ := M.eSB_spec
  have hpos : 0 < M.eSB := by
    refine lt_of_le_of_ne h0 fun h => ?_
    have hd := M.W_deriv 0
    have e : M.UL 0 = M.UH 0 := by simp only [UL, UH, M.Phi_zero]; ring
    have h1 := right_deriv_nonpos (hd.hasDerivWithinAt (s := Set.Ioi 0)) fun x hx => by
      have := hm x hx.le
      rwa [← h] at this
    rw [e, sub_self, mul_zero, zero_mul, sub_zero] at h1
    have h2 : 0 < (1 - M.ν) * ((M.θL - M.ψ' 0) *
        (M.ν * M.G' (M.UH 0) + (1 - M.ν) * M.G' (M.UH 0))) := by
      refine mul_pos n1 (mul_pos (sub_pos.2 M.start) ?_)
      have := M.G'_pos (M.UH 0)
      have := mul_pos n0 this
      have := mul_pos n1 (M.G'_pos (M.UH 0))
      linarith
    exact absurd h1 (not_le.2 h2)
  have hz : (1 - M.ν) * ((M.θL - M.ψ' M.eSB) *
      (M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB)) -
        M.ν * (M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB)) * M.Phi' M.eSB) = 0 := by
    refine IsLocalMax.hasDerivAt_eq_zero ?_ (M.W_deriv M.eSB)
    filter_upwards [lt_mem_nhds hpos] with x hx using hm x hx.le
  have hz' := (mul_eq_zero.1 hz).resolve_left n1.ne'
  have hμ : 0 < M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB) :=
    add_pos (mul_pos n0 (M.G'_pos _)) (mul_pos n1 (M.G'_pos _))
  have hΦ' : 0 < M.Phi' M.eSB := by
    refine lt_of_le_of_ne (M.Phi'_nonneg h0) fun h => ?_
    rw [← h, mul_zero, sub_zero] at hz'
    have h1 := (mul_eq_zero.1 hz').resolve_right hμ.ne'
    have h2 := M.Phi'_ge h0
    have h3 : M.ψ' M.eSB = M.θL := by linarith
    rw [← h, h3] at h2
    exact absurd h2 (not_le.2 (mul_pos (sub_pos.2 M.ρ_lt) M.θL_pos))
  have hΦ : 0 < M.Phi M.eSB := by
    refine lt_of_le_of_ne (M.Phi_nonneg h0) fun h => hΦ'.ne' ?_
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (M.Phi_deriv M.eSB)
    filter_upwards [lt_mem_nhds hpos] with x hx
    rw [← h]; exact M.Phi_nonneg hx.le
  have hU : M.UL M.eSB < M.UH M.eSB := by simp only [UL, UH]; linarith
  have hG : 0 < M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB) := sub_pos.2 (M.G'_anti hU)
  have hf : M.ψ' M.eSB = M.θL - M.ν * (M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB)) /
      (M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB)) * M.Phi' M.eSB := by
    rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hμ.ne']
    linarith
  have hlt : M.ψ' M.eSB < M.θL := by
    rw [hf]
    linarith [mul_pos (div_pos (mul_pos n0 hG) hμ) hΦ']
  refine ⟨hpos, hf, ?_, hlt, hΦ', hΦ, hU⟩
  by_contra hc
  have := M.effort.mono (not_lt.1 hc)
  rw [M.eLs_spec.2.1] at this
  linarith

/-! ### The optimal menu -/

/-- The second-best tax menu. -/
noncomputable def sbMenu : TaxMenu := M.menuAt M.eSB

/-- **The optimal tax menu** (Laffont-Martimort, pp. 279-280). `sbMenu` is the only menu that is
optimal among all feasible ones. The constraint (7.55), left out by the book for the reader to
check, holds at it. -/
theorem taxation_optimal_iff (m : TaxMenu) : M.Optimal m ↔ m = M.sbMenu := by
  obtain ⟨h0, hm⟩ := M.eSB_spec
  have hle := M.equation_7_62.2.2.1.le
  have hf : M.Feasible M.sbMenu := M.menuAt_feasible h0 hle
  have hW : M.welfare M.sbMenu = M.W M.eSB := by
    obtain ⟨-, -, v3, v4⟩ := M.menuAt_values M.eSB
    simp only [welfare, sbMenu, v3, v4, W]
  constructor
  · rintro ⟨hF, hbest⟩
    obtain ⟨b0, b1, b2⟩ := M.taxation_bound hF
    have h1 := hbest _ hf
    rw [hW] at h1
    have he : m.qL / M.θL = M.eSB := by
      refine M.effort_existsUnique.unique ⟨b0, fun x hx => ?_⟩ M.eSB_spec
      exact ((hm x hx).trans h1).trans b1
    rw [he] at b1 b2
    obtain ⟨c1, c2, c3⟩ := b2 h1
    have d1 : m.qH = M.θH * M.eHs := by
      rw [← c1, mul_div_cancel₀ _ M.θH_pos.ne']
    have d2 : m.qL = M.θL * M.eSB := by
      rw [← he, mul_div_cancel₀ _ M.θL_pos.ne']
    simp only [utility, c1] at c2
    simp only [utility, he] at c3
    obtain ⟨qH, τH, qL, τL⟩ := m
    simp only at d1 d2 c2 c3
    simp only [sbMenu, menuAt, TaxMenu.mk.injEq]
    exact ⟨d1, by linarith, d2, by linarith⟩
  · rintro rfl
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨b0, b1, -⟩ := M.taxation_bound hx
    rw [hW]
    exact b1.trans (hm _ b0)

/-- Existence and uniqueness of the optimal tax menu. -/
theorem taxation_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, (M.taxation_optimal_iff _).2 rfl, fun _ h => (M.taxation_optimal_iff _).1 h⟩

/-- **The second-best taxation optimum** (Laffont-Martimort, pp. 279-280), derived at every optimal
menu: the budget and (7.54) bind, (7.55) is slack, `ψ'(ē) = θ̄`, the effort of the less productive
agent is positive but below its first-best value, and the productive agent is better off. -/
theorem claim_7_taxation_optimum {m : TaxMenu} (h : M.Optimal m) :
    M.ν * m.τH + (1 - M.ν) * m.τL = 0 ∧
      M.utility M.θH m.qH m.τH = M.utility M.θH m.qL m.τL ∧
      M.utility M.θL m.qH m.τH < M.utility M.θL m.qL m.τL ∧
      M.ψ' (m.qH / M.θH) = M.θH ∧ 0 < m.qL / M.θL ∧ m.qL / M.θL < M.eLs ∧
      M.utility M.θL m.qL m.τL < M.utility M.θH m.qH m.τH := by
  rw [(M.taxation_optimal_iff m).1 h]
  obtain ⟨h1, -, h3, -, h5, -, h6⟩ := M.equation_7_62
  obtain ⟨a1, a2, a3, -⟩ := M.equation_7_54_7_56 M.sbMenu
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  change M.utility M.θH M.sbMenu.qH M.sbMenu.τH = _ at v3
  change M.utility M.θL M.sbMenu.qL M.sbMenu.τL = _ at v4
  rw [v2, v4] at a1
  rw [v1, v3] at a2
  rw [v1, v2, v3, v4] at a3
  rw [v1, v2, v3, v4, a1, a2, a3]
  refine ⟨?_, ?_, ?_, M.eHs_spec.2.1, h1, h3, h6⟩
  · simp only [UH, UL, resources, surplus]; ring
  · simp only [UH, UL]; ring
  · have hr : 1 ≤ M.θH / M.θL := (one_le_div M.θL_pos).2 M.θ_lt.le
    have h2 : M.eSB < M.eHs * (M.θH / M.θL) :=
      (h3.trans M.eLs_lt).trans_le (le_mul_of_one_le_right M.eHs_spec.1.le hr)
    have hc := M.claim_7_tax_Phi.2.le_slope_of_hasDerivAt (Set.mem_Ici.2 h1.le)
      (Set.mem_Ici.2 (h1.le.trans h2.le)) h2 (M.Phi_deriv M.eSB)
    have h7 := h5.trans_le hc
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 h2)] at h7
    simp only [UH, UL]; linarith

/-- **(7.57)-(7.61)** (Laffont-Martimort, p. 279). There are multipliers `μ` of the budget (7.56)
and `λ` of (7.54), both positive, for which the first-order conditions hold at the optimum. They are
given by (7.59) and (7.60). -/
theorem equation_7_57_7_61 :
    let gH := M.G' (M.UH M.eSB)
    let gL := M.G' (M.UL M.eSB)
    ∃ μ l : ℝ, M.ν * gH = μ * M.ν - l ∧ (1 - M.ν) * gL = μ * (1 - M.ν) + l ∧
      μ = M.ν * gH + (1 - M.ν) * gL ∧ l = M.ν * (1 - M.ν) * (gL - gH) ∧ 0 < μ ∧ 0 < l ∧
      M.ψ' M.eHs = M.θH ∧ μ * (1 - M.ν) * (M.θL - M.ψ' M.eSB) = l * M.Phi' M.eSB := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  obtain ⟨-, hf, -, -, -, -, hU⟩ := M.equation_7_62
  have hG := sub_pos.2 (M.G'_anti hU)
  have hμ : 0 < M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB) :=
    add_pos (mul_pos n0 (M.G'_pos _)) (mul_pos n1 (M.G'_pos _))
  refine ⟨_, _, by ring, by ring, rfl, rfl, hμ, mul_pos (mul_pos n0 n1) hG, M.eHs_spec.2.1, ?_⟩
  rw [hf]
  field_simp
  ring

/-- **Complete information** (Laffont-Martimort, p. 280). When only the budget constrains the
government, the unique optimum equalises the utilities and gives both agents their first-best
efforts, `ψ'(ē*) = θ̄` and `ψ'(e*) = θ`. -/
theorem claim_7_taxation_firstBest {UH UL eH eL : ℝ}
    (hb : M.ν * UH + (1 - M.ν) * UL ≤
      M.ν * M.surplus M.θH eH + (1 - M.ν) * M.surplus M.θL eL) :
    M.ν * M.G UH + (1 - M.ν) * M.G UL ≤ M.G (M.resources M.eLs) ∧
      (M.ν * M.G UH + (1 - M.ν) * M.G UL = M.G (M.resources M.eLs) ↔
        UH = M.resources M.eLs ∧ UL = M.resources M.eLs ∧ eH = M.eHs ∧ eL = M.eLs) := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  have s1 := mul_le_mul_of_nonneg_left (M.eHs_spec.2.2.1 eH) n0.le
  have s2 := mul_le_mul_of_nonneg_left (M.eLs_spec.2.2.1 eL) n1.le
  set c := M.resources M.eLs with hc
  have hR : M.ν * M.surplus M.θH M.eHs + (1 - M.ν) * M.surplus M.θL M.eLs = c := rfl
  have t1 := M.G_tangent c UH
  have t2 := M.G_tangent c UL
  have u1 := mul_le_mul_of_nonneg_left t1.1 n0.le
  have u2 := mul_le_mul_of_nonneg_left t2.1 n1.le
  have k := mul_nonneg (M.G'_pos c).le
    (show 0 ≤ c - (M.ν * UH + (1 - M.ν) * UL) by linarith)
  refine ⟨by linarith, ⟨fun h => ?_, ?_⟩⟩
  · have e1 := t1.2 (le_of_mul_le_mul_left (by linarith) n0)
    have e2 := t2.2 (le_of_mul_le_mul_left (by linarith) n1)
    rw [e1, e2] at hb
    exact ⟨e1, e2, M.eHs_spec.2.2.2.1 _ (le_of_mul_le_mul_left (by linarith) n0),
      M.eLs_spec.2.2.2.1 _ (le_of_mul_le_mul_left (by linarith) n1)⟩
  · rintro ⟨rfl, h2, -, -⟩
    rw [h2]; ring

/-! ### The income tax -/

/-- An income tax `T(q)` implements the second best when each agent, free to choose any income
`q ≥ 0`, finds the income of the optimal menu best and pays the tax of the optimal menu. -/
def Implements (T : ℝ → ℝ) : Prop :=
  (T M.sbMenu.qH = M.sbMenu.τH ∧ T M.sbMenu.qL = M.sbMenu.τL) ∧
    (∀ q, 0 ≤ q → M.utility M.θH q (T q) ≤ M.UH M.eSB) ∧
    ∀ q, 0 ≤ q → M.utility M.θL q (T q) ≤ M.UL M.eSB

/-- The lowest tax that implements the second best: it leaves each agent at most his second-best
utility at every income. -/
noncomputable def taxSchedule (q : ℝ) : ℝ :=
  q - min (M.UL M.eSB + M.ψ (q / M.θL)) (M.UH M.eSB + M.ψ (q / M.θH))

theorem scaled_eq (q : ℝ) : M.ρ * (q / M.θL) = q / M.θH := by
  have := M.θL_pos.ne'
  have := M.θH_pos.ne'
  simp only [ρ]; field_simp

theorem sb_incomes : M.sbMenu.qL = M.θL * M.eSB ∧ M.sbMenu.qH = M.θH * M.eHs ∧
    0 < M.sbMenu.qL ∧ M.sbMenu.qL < M.sbMenu.qH := by
  obtain ⟨h1, -, h3, -⟩ := M.equation_7_62
  refine ⟨rfl, rfl, mul_pos M.θL_pos h1, ?_⟩
  change M.θL * M.eSB < M.θH * M.eHs
  exact mul_lt_mul M.θ_lt (h3.trans M.eLs_lt).le h1 M.θH_pos.le

/-- Up to the income of the less productive agent the schedule follows his indifference curve, and
from there on the one of the productive agent. -/
theorem taxSchedule_eq {q : ℝ} (hq : 0 ≤ q) :
    (q ≤ M.sbMenu.qL → M.taxSchedule q = q - (M.UL M.eSB + M.ψ (q / M.θL))) ∧
      (M.sbMenu.qL ≤ q → M.taxSchedule q = q - (M.UH M.eSB + M.ψ (q / M.θH))) := by
  have h0 := M.equation_7_62.1.le
  have hx : 0 ≤ q / M.θL := div_nonneg hq M.θL_pos.le
  have hU : M.UH M.eSB = M.UL M.eSB + M.Phi M.eSB := by simp only [UH, UL]; ring
  have hΦ : M.ψ (q / M.θL) = M.ψ (q / M.θH) + M.Phi (q / M.θL) := by
    simp only [Phi, M.scaled_eq]; ring
  constructor <;> intro h
  · have h1 : q / M.θL ≤ M.eSB := by
      rw [div_le_iff₀ M.θL_pos, mul_comm]; exact h
    have := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 h0) h1
    rw [taxSchedule, min_eq_left (by linarith)]
  · have h1 : M.eSB ≤ q / M.θL := by
      rw [le_div_iff₀ M.θL_pos, mul_comm]; exact h
    have := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 hx) h1
    rw [taxSchedule, min_eq_right (by linarith)]

/-- **The optimum can be implemented by an income tax** (Laffont-Martimort, p. 280). -/
theorem taxSchedule_implements : M.Implements M.taxSchedule := by
  obtain ⟨-, -, h3, h4⟩ := M.sb_incomes
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  refine ⟨⟨?_, ?_⟩, fun q _ => ?_, fun q _ => ?_⟩
  · rw [(M.taxSchedule_eq (h3.trans h4).le).2 h4.le, v1]
    simp only [sbMenu, menuAt]; ring
  · rw [(M.taxSchedule_eq h3.le).1 le_rfl, v2]
    simp only [sbMenu, menuAt]; ring
  · have := min_le_right (M.UL M.eSB + M.ψ (q / M.θL)) (M.UH M.eSB + M.ψ (q / M.θH))
    simp only [utility, taxSchedule]; linarith
  · have := min_le_left (M.UL M.eSB + M.ψ (q / M.θL)) (M.UH M.eSB + M.ψ (q / M.θH))
    simp only [utility, taxSchedule]; linarith

theorem psi_income_deriv {θ : ℝ} (q : ℝ) :
    HasDerivAt (fun q => M.ψ (q / θ)) (M.ψ' (q / θ) / θ) q := by
  have h1 : HasDerivAt (fun q : ℝ => q / θ) (1 / θ) q := (hasDerivAt_id q).div_const θ
  exact ((M.effort.deriv (q / θ)).comp q h1).congr_deriv (by ring)

/-- **The first-order condition for an income tax** (Laffont-Martimort, p. 280), corrected. An agent
of productivity `θ` who is best off at an income `q > 0` where the tax is differentiable has
`θ (1 - τ'(q)) = ψ'(q/θ)`. The printed condition `θ - τ'(q) = ψ'(q/θ)` holds only if `τ'(q) = 0` or
`θ = 1`. -/
theorem claim_7_income_tax_foc {T : ℝ → ℝ} {θ q d : ℝ} (hθ : 0 < θ) (hq : 0 < q)
    (hd : HasDerivAt T d q) (hbest : ∀ x, 0 ≤ x → M.utility θ x (T x) ≤ M.utility θ q (T q)) :
    θ * (1 - d) = M.ψ' (q / θ) ∧ (θ - d = M.ψ' (q / θ) ↔ d = 0 ∨ θ = 1) := by
  have h1 : HasDerivAt (fun x => M.utility θ x (T x)) (1 - d - M.ψ' (q / θ) / θ) q :=
    ((hasDerivAt_id q).sub hd).sub (M.psi_income_deriv q)
  have h2 := IsLocalMax.hasDerivAt_eq_zero (by
    filter_upwards [lt_mem_nhds hq] with x hx using hbest x hx.le) h1
  have h3 : θ * (1 - d) = M.ψ' (q / θ) := by
    field_simp at h2; linarith
  refine ⟨h3, ?_⟩
  rw [← h3]
  constructor
  · intro h
    have : d * (θ - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).imp id fun h => by linarith
  · rintro (rfl | rfl) <;> ring

/-- **Marginal tax rates** (Laffont-Martimort, p. 280). For *every* tax that implements the second
best: the marginal rate is zero at the income of the productive agent, if it exists there; and at
the income of the less productive agent a right-hand marginal rate is positive. -/
theorem claim_7_marginal_tax {T : ℝ → ℝ} (hT : M.Implements T) :
    (∀ d, HasDerivAt T d M.sbMenu.qH → d = 0) ∧
      ∀ d, HasDerivWithinAt T d (Set.Ioi M.sbMenu.qL) M.sbMenu.qL →
        1 - M.ψ' (M.ρ * M.eSB) / M.θH ≤ d ∧ 0 < d := by
  obtain ⟨-, -, h3, h4⟩ := M.sb_incomes
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  change M.utility M.θH M.sbMenu.qH M.sbMenu.τH = _ at v3
  change M.utility M.θL M.sbMenu.qL M.sbMenu.τL = _ at v4
  have hH := M.θH_pos
  constructor
  · intro d hd
    have := (M.claim_7_income_tax_foc hH (h3.trans h4) hd fun x hx => by
      rw [hT.1.1, v3]; exact hT.2.1 x hx).1
    rw [v1, M.eHs_spec.2.1] at this
    have h5 : M.θH * d = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hH.ne'
  · intro d hd
    have a1 := (M.equation_7_54_7_56 M.sbMenu).1
    rw [v2, v4] at a1
    have hU : M.UH M.eSB = M.UL M.eSB + M.Phi M.eSB := by simp only [UH, UL]; ring
    have h1 : HasDerivWithinAt (fun x => M.utility M.θH x (T x))
        (1 - d - M.ψ' (M.sbMenu.qL / M.θH) / M.θH) (Set.Ioi M.sbMenu.qL) M.sbMenu.qL :=
      ((hasDerivAt_id _).hasDerivWithinAt.sub hd).sub (M.psi_income_deriv _).hasDerivWithinAt
    have h2 := right_deriv_nonpos h1 fun x hx => by
      rw [hT.1.2, a1, ← hU]; exact hT.2.1 x (h3.trans hx).le
    rw [show M.sbMenu.qL / M.θH = M.ρ * M.eSB by rw [← v2, M.scaled_eq]] at h2
    refine ⟨by linarith, ?_⟩
    have h5 : M.ψ' (M.ρ * M.eSB) < M.θH := by
      have := M.effort.mono (show M.ρ * M.eSB ≤ M.eSB by
        nlinarith [M.ρ_lt, M.equation_7_62.1])
      linarith [M.equation_7_62.2.2.2.1, M.θ_lt]
    linarith [(div_lt_one hH).2 h5]

/-- **The kink at the income of the less productive agent** (Laffont-Martimort, p. 280). No tax that
implements the second best is differentiable there, so the `τ'(q)` of the text does not exist. The
schedule `taxSchedule` has the left-hand marginal rate `1 - ψ'(e^SB)/θ`, the value that the text has
in mind, strictly between zero and one, and the marginal rate zero at the top. -/
theorem claim_7_marginal_tax_kink :
    (∀ T, M.Implements T → ¬ DifferentiableAt ℝ T M.sbMenu.qL) ∧
      HasDerivWithinAt M.taxSchedule (1 - M.ψ' M.eSB / M.θL) (Set.Iio M.sbMenu.qL) M.sbMenu.qL ∧
      0 < 1 - M.ψ' M.eSB / M.θL ∧ 1 - M.ψ' M.eSB / M.θL < 1 ∧
      HasDerivAt M.taxSchedule 0 M.sbMenu.qH := by
  obtain ⟨-, -, h3, h4⟩ := M.sb_incomes
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  change M.utility M.θL M.sbMenu.qL M.sbMenu.τL = _ at v4
  have hH := M.θH_pos
  have hL := M.θL_pos
  obtain ⟨k1, kf, -, k4, k5, -⟩ := M.equation_7_62
  have hψ : 0 < M.ψ' M.eSB := by
    have := mul_nonneg M.ρ_pos.le (M.effort.nonneg (M.ρ * M.eSB))
    rw [Phi'] at k5; linarith
  refine ⟨fun T hT hdiff => ?_, ?_, by linarith [(div_lt_one hL).2 k4],
    by linarith [div_pos hψ hL], ?_⟩
  · have hd := hdiff.hasDerivAt
    have a1 := (M.claim_7_income_tax_foc hL h3 hd fun x hx => by
      rw [hT.1.2, v4]; exact hT.2.2 x hx).1
    have a2 := (M.claim_7_marginal_tax hT).2 _ hd.hasDerivWithinAt
    rw [v2] at a1
    have e1 : deriv T M.sbMenu.qL = 1 - M.ψ' M.eSB / M.θL := by
      field_simp; linarith
    rw [e1] at a2
    have e2 : M.ψ' M.eSB / M.θL ≤ M.ψ' (M.ρ * M.eSB) / M.θH := by linarith [a2.1]
    rw [div_le_div_iff₀ hL hH, ← M.ρ_mul] at e2
    have e3 : M.ψ' M.eSB ≤ M.ρ * M.ψ' (M.ρ * M.eSB) := by nlinarith
    rw [Phi'] at k5; linarith
  · have h1 : HasDerivAt (fun q => q - (M.UL M.eSB + M.ψ (q / M.θL)))
        (1 - M.ψ' (M.sbMenu.qL / M.θL) / M.θL) M.sbMenu.qL :=
      (hasDerivAt_id _).sub ((M.psi_income_deriv _).const_add _)
    rw [v2] at h1
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ((M.taxSchedule_eq h3.le).1 le_rfl)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds h3)] with x hx hx0
    exact (M.taxSchedule_eq hx0.le).1 (le_of_lt hx)
  · have h1 : HasDerivAt (fun q => q - (M.UH M.eSB + M.ψ (q / M.θH)))
        (1 - M.ψ' (M.sbMenu.qH / M.θH) / M.θH) M.sbMenu.qH :=
      (hasDerivAt_id _).sub ((M.psi_income_deriv _).const_add _)
    rw [v1, M.eHs_spec.2.1, div_self hH.ne', sub_self] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h4] with x hx
    exact (M.taxSchedule_eq (h3.trans hx).le).2 hx.le

end TaxModel

end Incentives.MixedModels
