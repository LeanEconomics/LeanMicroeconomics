/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.RiskAverseAgent
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Constant absolute risk aversion: closed form and limits

Laffont and Martimort, p. 67, (2.66)-(2.68) and the discussion of the limits `r → 0`, `r → ∞`.

With `u(x) = (1 - exp(-r x))/r` the risk premium is
`ν d + ln(1 - ν + ν exp(-r d))/r` (`expRent_cara`).

* `equation_2_66` (corrected sign), `equation_2_66_printed_false`, `equation_2_67_68`.
* `equation_2_158_printed_false`: the printed first-order condition of Appendix 2.2 is not
  invariant to the scale of `u`.
* `claim_2_cara_decreasing`: outputs strictly decrease with `r`.
* `claim_2_cara_limit_zero`, `claim_2_cara_limit_top`: limits of output and rents as `r → 0` and
  `r → ∞`; `claim_2_infinite_riskAversion`.
-/

namespace Incentives.RentExtraction

/-- The utility function `u(x) = (1 - exp(-r x))/r` with constant absolute risk aversion `r`. -/
noncomputable def cara (r x : ℝ) : ℝ := (1 - Real.exp (-r * x)) / r

/-- The marginal utility `exp(-r x)`. -/
noncomputable def cara' (r x : ℝ) : ℝ := Real.exp (-r * x)

theorem cara_utilityFn {r : ℝ} (hr : 0 < r) : UtilityFn (cara r) (cara' r) := caraUtility hr

/-- `1 - ν + ν exp(-r d) > 0`. -/
theorem cara_mix_pos {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (x : ℝ) :
    0 < 1 - ν + ν * Real.exp x := by
  have := mul_pos h0 (Real.exp_pos x)
  linarith

/-- The risk premium under constant absolute risk aversion. -/
theorem expRent_cara {ν r : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hr : 0 < r) (d : ℝ) :
    expRent ν (cara r) d = ν * d + Real.log (1 - ν + ν * Real.exp (-r * d)) / r := by
  rw [(cara_utilityFn hr).expRent_eq_iff h0 h1]
  set E := 1 - ν + ν * Real.exp (-r * d) with hE
  have hEp : 0 < E := cara_mix_pos h0 h1 _
  have e1 : Real.exp (-r * (ν * d + Real.log E / r + (1 - ν) * d)) = Real.exp (-r * d) / E := by
    rw [show -r * (ν * d + Real.log E / r + (1 - ν) * d) = -r * d - Real.log E by field_simp; ring,
      Real.exp_sub, Real.exp_log hEp]
  have e2 : Real.exp (-r * (ν * d + Real.log E / r - ν * d)) = 1 / E := by
    rw [show -r * (ν * d + Real.log E / r - ν * d) = 0 - Real.log E by field_simp; ring,
      Real.exp_sub, Real.exp_log hEp, Real.exp_zero]
  simp only [spreadUtility, cara]
  rw [e1, e2]
  field_simp
  rw [hE]; ring_nf

/-- The derivative of the risk premium under constant absolute risk aversion. -/
theorem rentSlope_cara {ν r : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hr : 0 < r) (d : ℝ) :
    rentSlope ν (cara r) (cara' r) d =
      ν * (1 - ν) * (1 - Real.exp (-r * d)) / (1 - ν + ν * Real.exp (-r * d)) := by
  rw [rentSlope, expRent_cara h0 h1 hr]
  set E := 1 - ν + ν * Real.exp (-r * d) with hE
  have hEp : 0 < E := cara_mix_pos h0 h1 _
  have e1 : cara' r (ν * d + Real.log E / r + (1 - ν) * d) = Real.exp (-r * d) / E := by
    rw [cara', show -r * (ν * d + Real.log E / r + (1 - ν) * d) = -r * d - Real.log E by
      field_simp; ring, Real.exp_sub, Real.exp_log hEp]
  have e2 : cara' r (ν * d + Real.log E / r - ν * d) = 1 / E := by
    rw [cara', show -r * (ν * d + Real.log E / r - ν * d) = 0 - Real.log E by field_simp; ring,
      Real.exp_sub, Real.exp_log hEp, Real.exp_zero]
  rw [e1, e2]
  have e3 : ν * (Real.exp (-r * d) / E) + (1 - ν) * (1 / E) = 1 := by
    field_simp; rw [hE]; ring_nf
  rw [e3]; field_simp

/-- The marginal risk premium strictly increases with risk aversion. -/
theorem rentSlope_cara_strictMono {ν r s d : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hr : 0 < r)
    (hrs : r < s) (hd : 0 < d) :
    rentSlope ν (cara r) (cara' r) d < rentSlope ν (cara s) (cara' s) d := by
  have hν := sub_pos.2 h1
  rw [rentSlope_cara h0 h1 hr, rentSlope_cara h0 h1 (hr.trans hrs),
    div_lt_div_iff₀ (cara_mix_pos h0 h1 _) (cara_mix_pos h0 h1 _)]
  have hE : Real.exp (-s * d) < Real.exp (-r * d) := Real.exp_lt_exp.2 (by nlinarith)
  have := mul_pos (mul_pos h0 hν) (sub_pos.2 hE)
  nlinarith

/-- As `r → 0` the marginal risk premium vanishes. -/
theorem rentSlope_cara_tendsto_zero {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (d : ℝ) :
    Filter.Tendsto (fun r => rentSlope ν (cara r) (cara' r) d) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hc : Continuous fun r : ℝ =>
      ν * (1 - ν) * (1 - Real.exp (-r * d)) / (1 - ν + ν * Real.exp (-r * d)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => (cara_mix_pos h0 h1 _).ne'
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_div] at this
  exact this.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr =>
    (rentSlope_cara h0 h1 hr d).symm)

/-- As `r → ∞` the marginal risk premium at a positive spread tends to `ν`. -/
theorem rentSlope_cara_tendsto_top {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) {d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (fun r => rentSlope ν (cara r) (cara' r) d) Filter.atTop (nhds ν) := by
  have hE : Filter.Tendsto (fun r : ℝ => Real.exp (-r * d)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.atBot_mul_const hd Filter.tendsto_neg_atTop_atBot
  have hν := (sub_pos.2 h1).ne'
  have h2 := ((hE.const_sub 1).const_mul (ν * (1 - ν))).div ((hE.const_mul ν).const_add (1 - ν))
    (by simpa using hν)
  have e : ν * (1 - ν) * (1 - 0) / (1 - ν + ν * 0) = ν := by
    rw [sub_zero, mul_one, mul_zero, add_zero, mul_div_assoc, div_self hν, mul_one]
  rw [e] at h2
  exact h2.congr' (Filter.eventually_atTop.2 ⟨1, fun r hr =>
    (rentSlope_cara h0 h1 (one_pos.trans_le hr) d).symm⟩)

namespace BasicModel

variable {M : BasicModel}

/-- **(2.66)** (Laffont-Martimort, p. 67), with the sign of the exponent corrected: under constant
absolute risk aversion `r`, the inefficient type's optimal output satisfies
`S'(q) = θH + ν/(1 - ν) Δθ (1 - 1/(ν + (1 - ν) exp(+r Δθ q)))`. -/
theorem equation_2_66 {r : ℝ} (hr : 0 < r) {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m) (hH : 0 < M.qH) :
    M.S' m.qi = M.θH + M.ν / (1 - M.ν) * M.Δθ *
      (1 - 1 / (M.ν + (1 - M.ν) * Real.exp (r * (M.Δθ * m.qi)))) := by
  have h := cara_utilityFn hr
  obtain ⟨-, e2, -, -⟩ := (proposition_2_4_optimal_iff h).1 hm
  have f := (premObjective_concaveFn h).foc_of_max ((premObjective_max_bounds h e2).2 hH).1 e2
  rw [rentSlope_cara M.ν_pos M.ν_lt hr] at f
  have hE := Real.exp_pos (r * (M.Δθ * m.qi))
  rw [show -r * (M.Δθ * m.qi) = -(r * (M.Δθ * m.qi)) by ring, Real.exp_neg] at f
  set E := Real.exp (r * (M.Δθ * m.qi))
  have hν := M.one_sub_ν_pos
  have hD : 0 < M.ν + (1 - M.ν) * E := add_pos M.ν_pos (mul_pos hν hE)
  have e : 1 - M.ν + M.ν * E⁻¹ = (M.ν + (1 - M.ν) * E) / E := by field_simp; ring
  rw [e] at f
  have hνn := hν.ne'
  have hDn := hD.ne'
  have f' : (1 - M.ν) * (M.S' m.qi - M.θH) =
      M.ν * (1 - M.ν) * (E - 1) / (M.ν + (1 - M.ν) * E) * M.Δθ := by
    rw [sub_eq_zero.1 f]; field_simp
  have g : (1 - M.ν) * (M.ν / (1 - M.ν) * M.Δθ * (1 - 1 / (M.ν + (1 - M.ν) * E))) =
      M.ν * (1 - M.ν) * (E - 1) / (M.ν + (1 - M.ν) * E) * M.Δθ := by
    field_simp; ring
  have := mul_left_cancel₀ hνn (f'.trans g.symm)
  linarith

/-- **(2.66) as printed** (Laffont-Martimort, p. 67) is false for every `r > 0`: with
`exp(-r Δθ q)` in the denominator the bracket is negative and the formula would give an upward
distortion. -/
theorem equation_2_66_printed_false {r : ℝ} (hr : 0 < r) {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m) (hH : 0 < M.qH) :
    M.S' m.qi ≠ M.θH + M.ν / (1 - M.ν) * M.Δθ *
      (1 - 1 / (M.ν + (1 - M.ν) * Real.exp (-r * (M.Δθ * m.qi)))) := by
  have h := cara_utilityFn hr
  obtain ⟨-, p0, p1, -⟩ := proposition_2_4 h hm hH
  have h1 := (M.surplus.net M.θH).deriv_pos_of_lt M.qH_spec p0 p1
  have hν := M.one_sub_ν_pos
  have hE1 : Real.exp (-r * (M.Δθ * m.qi)) < 1 := Real.exp_lt_one_iff.2 (by
    have := mul_pos hr (mul_pos M.Δθ_pos p0); linarith)
  have hE0 := Real.exp_pos (-r * (M.Δθ * m.qi))
  set E := Real.exp (-r * (M.Δθ * m.qi))
  have hD : 0 < M.ν + (1 - M.ν) * E := add_pos M.ν_pos (mul_pos hν hE0)
  have hD1 : 1 < 1 / (M.ν + (1 - M.ν) * E) := by
    rw [lt_div_iff₀ hD]; nlinarith [mul_pos hν (sub_pos.2 hE1)]
  have := mul_pos (mul_pos (div_pos M.ν_pos hν) M.Δθ_pos) (sub_pos.2 hD1)
  intro hc
  linarith

/-- **(2.67), (2.68)** (Laffont-Martimort, p. 67). The ex post rents under constant absolute risk
aversion. -/
theorem equation_2_67_68 {r : ℝ} (hr : 0 < r) {m : Menu ℝ}
    (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m) :
    m.te - M.θL * m.qe = M.Δθ * m.qi +
        1 / r * Real.log (1 - M.ν + M.ν * Real.exp (-r * (M.Δθ * m.qi))) ∧
      m.ti - M.θH * m.qi =
        1 / r * Real.log (1 - M.ν + M.ν * Real.exp (-r * (M.Δθ * m.qi))) := by
  have h := cara_utilityFn hr
  obtain ⟨-, -, e3, e4⟩ := (proposition_2_4_optimal_iff h).1 hm
  have hR : expRent M.ν (cara r) (M.Δθ * m.qi) =
      M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) := by
    rw [h.expRent_eq_iff M.ν_pos M.ν_lt, ← e3, spreadUtility, ← e4]
    congr 3 <;> ring
  rw [expRent_cara M.ν_pos M.ν_lt hr] at hR
  constructor
  · linear_combination (1 - M.ν) * e3 - hR
  · linear_combination -M.ν * e3 - hR

/-- **(2.158) as printed** (Laffont-Martimort, p. 90) is false. For the utility function
`2 (1 - exp(-x))` and every model with `qH > 0`, the optimal menu and its multipliers violate
`S'(qi) = θH + l/(μ (1 - ν)) Δθ`. -/
theorem equation_2_158_printed_false (hH : 0 < M.qH) :
    ∃ u u' : ℝ → ℝ, UtilityFn u u' ∧
      ∀ m, IsBest (M.ExAnteFeasible (exAnteU M.ν u)) M.payoff m → ∀ l μ,
        -M.ν + l + μ * M.ν * u' (m.te - M.θL * m.qe) = 0 →
        -(1 - M.ν) - l + μ * (1 - M.ν) * u' (m.ti - M.θH * m.qi) = 0 →
          M.S' m.qi ≠ M.θH + l / (μ * (1 - M.ν)) * M.Δθ := by
  have h1 := cara_utilityFn one_pos
  have h : UtilityFn (fun x => 2 * cara 1 x) (fun x => 2 * cara' 1 x) :=
    ⟨by simp [h1.zero], fun x => (h1.deriv x).const_mul 2, fun x => mul_pos two_pos (h1.pos x),
      fun x y hxy => mul_lt_mul_of_pos_left (h1.anti hxy) two_pos⟩
  refine ⟨_, _, h, fun m hm l μ a b => ?_⟩
  obtain ⟨-, p0, p1, p2, -, p3, -, p4, p5⟩ := proposition_2_4 h hm hH
  obtain ⟨c1, c2⟩ := (equation_2_153_156 (M := M) h).1.1 ⟨a, b⟩
  have hν := M.one_sub_ν_pos
  simp only [cara, cara', div_one] at p2 p3 c1 c2
  set A := Real.exp (-1 * (m.te - M.θL * m.qe))
  set B := Real.exp (-1 * (m.ti - M.θH * m.qi))
  have hAB : M.ν * A + (1 - M.ν) * B = 1 := by linarith
  have hμ : μ = 1 / 2 := by
    have : μ * (2 * (M.ν * A + (1 - M.ν) * B)) = 1 := by
      linear_combination c1
    rw [hAB] at this; linarith
  have hD : M.ν * (2 * A) + (1 - M.ν) * (2 * B) = 2 := by linarith
  rw [hD] at p2 c2
  have hl : l = M.ν * (1 - M.ν) * (B - A) := by rw [c2]; ring
  have hBA : 0 < B - A := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  rw [p2, hμ, hl]
  have e : M.ν * (1 - M.ν) * (B - A) / (1 / 2 * (1 - M.ν)) = 2 * (M.ν * (B - A)) := by
    have := hν.ne'
    field_simp
  rw [e]
  have := mul_pos (mul_pos M.ν_pos hBA) M.Δθ_pos
  intro hc
  nlinarith

/-- **p. 67** (Laffont-Martimort). The inefficient type's output strictly decreases with absolute
risk aversion. -/
theorem claim_2_cara_decreasing {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hH : 0 < M.qH)
    {m n : Menu ℝ} (hm : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff m)
    (hn : IsBest (M.ExAnteFeasible (exAnteU M.ν (cara s))) M.payoff n) : n.qi < m.qi := by
  have h1 := cara_utilityFn hr
  have h2 := cara_utilityFn (hr.trans hrs)
  obtain ⟨-, e2, -, -⟩ := (proposition_2_4_optimal_iff h1).1 hm
  obtain ⟨-, d2, -, -⟩ := (proposition_2_4_optimal_iff h2).1 hn
  have hn0 := ((premObjective_max_bounds h2 d2).2 hH).1
  refine (premObjective_concaveFn h1).lt_max_of_deriv_pos e2 hn0 ?_
  have f := (premObjective_concaveFn h2).foc_of_max hn0 d2
  have g := mul_lt_mul_of_pos_right (rentSlope_cara_strictMono M.ν_pos M.ν_lt hr hrs
    (mul_pos M.Δθ_pos hn0)) M.Δθ_pos
  linarith

/-- **p. 67** (Laffont-Martimort). As risk aversion goes to zero, the inefficient type's output
converges to its first-best value and the ex post rents converge to those of (2.61). -/
theorem claim_2_cara_limit_zero {m : ℝ → Menu ℝ}
    (hm : ∀ r, 0 < r → IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff (m r)) :
    Filter.Tendsto (fun r => (m r).qi) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.qH) ∧
    Filter.Tendsto (fun r => (m r).te - M.θL * (m r).qe) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - M.ν) * (M.Δθ * M.qH))) ∧
    Filter.Tendsto (fun r => (m r).ti - M.θH * (m r).qi) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(M.ν * (M.Δθ * M.qH)))) := by
  have hq : Filter.Tendsto (fun r => (m r).qi) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.qH) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      rcases lt_or_ge a 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact h0.trans_le ((proposition_2_4_optimal_iff (cara_utilityFn hr)).1 (hm r hr)).2.1.1
      · obtain ⟨x, hax, hx⟩ := exists_between ha
        have hx0 := h0.trans_lt hax
        have hd := mul_pos M.one_sub_ν_pos
          ((M.surplus.net M.θH).deriv_pos_of_lt M.qH_spec hx0 hx)
        have hl := (rentSlope_cara_tendsto_zero M.ν_pos M.ν_lt (M.Δθ * x)).mul_const M.Δθ
        rw [zero_mul] at hl
        filter_upwards [hl.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with r h1 hr
        have h := cara_utilityFn hr
        refine hax.trans ((premObjective_concaveFn h).lt_max_of_deriv_pos
          ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1 hx0 (sub_pos.2 h1))
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h := cara_utilityFn hr
      exact (premObjective_max_bounds h
        ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1).1.trans_lt ha
  -- the risk premium vanishes
  have hP : Filter.Tendsto (fun r => expRent M.ν (cara r) (M.Δθ * (m r).qi))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hl := (rentSlope_cara_tendsto_zero M.ν_pos M.ν_lt (M.Δθ * M.qH)).mul_const (M.Δθ * M.qH)
    rw [zero_mul] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h := cara_utilityFn hr
      rcases eq_or_ne (M.Δθ * (m r).qi) 0 with h0 | h0
      · rw [h0, h.expRent_zero M.ν_pos M.ν_lt]
      · exact (h.expRent_pos M.ν_pos M.ν_lt h0).le
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h := cara_utilityFn hr
      have e2 := ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1
      have a1 := mul_nonneg M.Δθ_pos.le e2.1
      have a2 := mul_le_mul_of_nonneg_left (premObjective_max_bounds h e2).1 M.Δθ_pos.le
      have a3 := (h.expRent_strictMonoOn M.ν_pos M.ν_lt).monotoneOn a1 (a1.trans a2) a2
      have a4 := h.expRent_subgradient M.ν_pos M.ν_lt (M.Δθ * M.qH) 0
      rw [h.expRent_zero M.ν_pos M.ν_lt] at a4
      linarith
  have hr : ∀ r, 0 < r → (m r).te - M.θL * (m r).qe =
      expRent M.ν (cara r) (M.Δθ * (m r).qi) + (1 - M.ν) * (M.Δθ * (m r).qi) ∧
      (m r).ti - M.θH * (m r).qi =
        expRent M.ν (cara r) (M.Δθ * (m r).qi) - M.ν * (M.Δθ * (m r).qi) := fun r hr => by
    obtain ⟨e1, e2⟩ := equation_2_67_68 hr (hm r hr)
    rw [expRent_cara M.ν_pos M.ν_lt hr, e1, e2]
    constructor <;> ring
  refine ⟨hq, ?_, ?_⟩
  · have := hP.add ((hq.const_mul M.Δθ).const_mul (1 - M.ν))
    rw [zero_add] at this
    exact this.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r h => (hr r h).1.symm)
  · have := hP.sub ((hq.const_mul M.Δθ).const_mul M.ν)
    rw [zero_sub] at this
    exact this.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r h => (hr r h).2.symm)

/-- **p. 67** (Laffont-Martimort). As risk aversion goes to infinity, the inefficient type's output
converges to `qSB` of Proposition 2.1 (which may be a corner `0`), and the ex post rents converge
to `Δθ qSB` and `0`. -/
theorem claim_2_cara_limit_top {m : ℝ → Menu ℝ}
    (hm : ∀ r, 0 < r → IsBest (M.ExAnteFeasible (exAnteU M.ν (cara r))) M.payoff (m r)) :
    Filter.Tendsto (fun r => (m r).qi) Filter.atTop (nhds M.qSB) ∧
    Filter.Tendsto (fun r => (m r).te - M.θL * (m r).qe) Filter.atTop (nhds (M.Δθ * M.qSB)) ∧
    Filter.Tendsto (fun r => (m r).ti - M.θH * (m r).qi) Filter.atTop (nhds 0) := by
  have hν := M.one_sub_ν_pos
  have hq : Filter.Tendsto (fun r => (m r).qi) Filter.atTop (nhds M.qSB) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      have h := cara_utilityFn hr
      have e2 := ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1
      rcases M.qSB_nonneg.eq_or_lt with h0 | h0
      · rw [← h0] at ha; exact ha.trans_le e2.1
      · exact ha.trans (claim_2_riskAverse_above_qSB h (hm r hr)
          (h0.trans_le claim_2_downward.1))
    · intro a ha
      have ha0 := M.qSB_nonneg.trans_lt ha
      have hd := (M.surplus.net M.cV).deriv_neg_of_gt M.qSB_spec ha
      have hd' : (1 - M.ν) * (M.S' a - M.θH) < M.ν * M.Δθ := by
        have := mul_neg_of_pos_of_neg hν hd
        have e : (1 - M.ν) * (M.S' a - M.cV) =
            (1 - M.ν) * (M.S' a - M.θH) - M.ν * M.Δθ := by
          unfold cV; field_simp; ring
        linarith
      have hl := (rentSlope_cara_tendsto_top M.ν_pos M.ν_lt (mul_pos M.Δθ_pos ha0)).mul_const M.Δθ
      filter_upwards [hl.eventually (lt_mem_nhds hd'), Filter.eventually_gt_atTop 0] with r h1 hr
      have h := cara_utilityFn hr
      exact (premObjective_concaveFn h).max_lt_of_deriv_neg
        ((proposition_2_4_optimal_iff h).1 (hm r hr)).2.1 ha0 (sub_neg.2 h1)
  -- the logarithmic term vanishes
  have hL : Filter.Tendsto (fun r => 1 / r *
      Real.log (1 - M.ν + M.ν * Real.exp (-r * (M.Δθ * (m r).qi)))) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun r : ℝ => 1 / r * Real.log (1 - M.ν)) Filter.atTop
        (nhds 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (Real.log (1 - M.ν))
      simpa [one_div] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      refine mul_le_mul_of_nonneg_left (Real.log_le_log hν ?_) (by positivity)
      linarith [mul_pos M.ν_pos (Real.exp_pos (-r * (M.Δθ * (m r).qi)))]
    · filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      have e2 := ((proposition_2_4_optimal_iff (cara_utilityFn hr)).1 (hm r hr)).2.1
      have hx : Real.exp (-r * (M.Δθ * (m r).qi)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg hr.le (mul_nonneg M.Δθ_pos.le e2.1); linarith)
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (cara_mix_pos M.ν_pos M.ν_lt _).le ?_)
      nlinarith [mul_le_mul_of_nonneg_left hx M.ν_pos.le]
  refine ⟨hq, ?_, ?_⟩
  · have := (hq.const_mul M.Δθ).add hL
    rw [add_zero] at this
    exact this.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr =>
      (equation_2_67_68 hr (hm r hr)).1.symm)
  · exact hL.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr =>
      (equation_2_67_68 hr (hm r hr)).2.symm)

/-- **p. 67** (Laffont-Martimort). An agent with infinite risk aversion at the zero utility level,
who evaluates a menu by the smaller of the two rents, accepts ex ante exactly the menus that satisfy
the ex post participation constraints. The ex ante problem is then the problem of
Proposition 2.1. -/
theorem claim_2_infinite_riskAversion {m : Menu ℝ} :
    (M.ExAnteFeasible (fun Ue Ui => 0 ≤ min Ue Ui) m ↔ M.IncentiveFeasible m) ∧
      (IsBest (M.ExAnteFeasible fun Ue Ui => 0 ≤ min Ue Ui) M.payoff m ↔ M.Optimal m) := by
  have h : M.ExAnteFeasible (fun Ue Ui => 0 ≤ min Ue Ui) = M.IncentiveFeasible := by
    funext m
    exact propext (and_congr Iff.rfl (and_congr Iff.rfl le_min_iff))
  rw [h]
  exact ⟨Iff.rfl, Iff.rfl⟩

end BasicModel

end Incentives.RentExtraction
