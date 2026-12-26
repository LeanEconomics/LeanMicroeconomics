/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Model
import Mathlib.Analysis.Calculus.LHopital

/-!
# A monetary cost of effort and constant absolute risk aversion

Laffont and Martimort, Section 5.4.2 (pp. 222-224). The agent's utility is `u(t - ψ(e))` with
`u(x) = -exp(-r x)`: there are no wealth effects.

* `riskPremium`, `equation_5_84`: the certainty equivalent of a binary lottery; the two exponents
  of the printed formula have the wrong sign, `equation_5_84_printed_false`.
* `caraPower`: the least power of incentives, in closed form; it exists iff
  `exp(r ψ) < (1 - π₀)/(1 - π₁)`, a condition that the book does not state.
* `caraFeasible_iff`: **the set of incentive-feasible transfer pairs**, for any certainty equivalent
  `w` of the outside option: the difference of the transfers is at least `caraPower` and the
  expected transfer is at least `w + ψ + c(π₁, Δt)`.
* `equation_5_89_5_90`: the unique optimal contract; both constraints bind.
* `claim_5_cara_effort`: the choice of effort; `claim_5_translation`: Remark 2.
* `claim_5_small_risk`, `claim_5_mean_variance`, `claim_5_mean_variance_printed_false`: Remark 3.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- Constant absolute risk aversion, in the form of p. 222. -/
noncomputable def caraU (r x : ℝ) : ℝ := -Real.exp (-(r * x))

/-- The expectation inside the risk premium. -/
noncomputable def premiumArg (r p x : ℝ) : ℝ :=
  p * Real.exp (-(r * ((1 - p) * x))) + (1 - p) * Real.exp (r * (p * x))

/-- The risk premium `c(π, x)` of a lottery with probability `π` of the higher prize and difference
`x` of the prizes. -/
noncomputable def riskPremium (r p x : ℝ) : ℝ := 1 / r * Real.log (premiumArg r p x)

variable {r p : ℝ}

theorem caraU_strictMono (hr : 0 < r) : StrictMono (caraU r) := fun x y h => by
  have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left h hr))
  simp only [caraU]; linarith

/-- The argument of the logarithm is at least one, by `exp y ≥ 1 + y`. -/
theorem one_le_premiumArg (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) : 1 ≤ premiumArg r p x := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r * ((1 - p) * x)))) h0
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * (p * x))) (sub_nonneg.2 h1)
  unfold premiumArg; linarith

theorem riskPremium_nonneg (hr : 0 < r) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) :
    0 ≤ riskPremium r p x :=
  mul_nonneg (one_div_pos.2 hr).le (Real.log_nonneg (one_le_premiumArg h0 h1 x))

theorem riskPremium_zero : riskPremium r p 0 = 0 := by simp [riskPremium, premiumArg]

/-- **Equation (5.84)** (Laffont-Martimort, p. 222), corrected: the certainty equivalent of the
lottery `(a, b; π, 1 - π)` is `π a + (1 - π) b - c(π, a - b)` with
`c(π, x) = (1/r) ln(π exp(-r (1 - π) x) + (1 - π) exp(r π x))`. -/
theorem equation_5_84 (hr : 0 < r) (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : ℝ) :
    p * caraU r a + (1 - p) * caraU r b =
      caraU r (p * a + (1 - p) * b - riskPremium r p (a - b)) := by
  have hF : 0 < premiumArg r p (a - b) := lt_of_lt_of_le one_pos (one_le_premiumArg h0 h1 _)
  have e : -(r * (p * a + (1 - p) * b - riskPremium r p (a - b))) =
      -(r * (p * a + (1 - p) * b)) + Real.log (premiumArg r p (a - b)) := by
    unfold riskPremium; field_simp; ring
  simp only [caraU]
  have e1 : Real.exp (-(r * a)) = Real.exp (-(r * (p * a + (1 - p) * b))) *
      Real.exp (-(r * ((1 - p) * (a - b)))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(r * b)) = Real.exp (-(r * (p * a + (1 - p) * b))) *
      Real.exp (r * (p * (a - b))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, Real.exp_add, Real.exp_log hF, premiumArg, e1, e2]
  ring

/-- **The printed risk premium is wrong**: with `exp(r (1 - π) x)` and `exp(-r π x)`, as printed on
p. 222, (5.84) fails, for instance for `r = 1`, `π = 1/4`, `a = ln 16`, `b = 0`. The printed formula
is `c(π, -x)`. -/
theorem equation_5_84_printed_false :
    (∀ r p x : ℝ, 1 / r * Real.log (p * Real.exp (r * ((1 - p) * x)) +
      (1 - p) * Real.exp (-(r * (p * x)))) = riskPremium r p (-x)) ∧
    ∃ a b : ℝ, 1 / 4 * caraU 1 a + (1 - 1 / 4) * caraU 1 b ≠
      caraU 1 (1 / 4 * a + (1 - 1 / 4) * b - riskPremium 1 (1 / 4) (-(a - b))) := by
  refine ⟨fun r p x => ?_, 4 * Real.log 2, 0, fun h => ?_⟩
  · unfold riskPremium premiumArg
    rw [show -(r * ((1 - p) * -x)) = r * ((1 - p) * x) by ring,
      show r * (p * -x) = -(r * (p * x)) by ring]
  · rw [equation_5_84 one_pos (by norm_num) (by norm_num)] at h
    have h2 := (caraU_strictMono one_pos).injective h
    have h3 : Real.log (premiumArg 1 (1 / 4) (4 * Real.log 2 - 0)) =
        Real.log (premiumArg 1 (1 / 4) (-(4 * Real.log 2 - 0))) := by
      simp only [riskPremium] at h2; linarith
    have h4 := Real.log_injOn_pos
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos (one_le_premiumArg (by norm_num) (by norm_num) _)))
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos (one_le_premiumArg (by norm_num) (by norm_num) _))) h3
    have e2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
    have e3 : Real.exp (3 * Real.log 2) = 8 := by
      rw [show 3 * Real.log 2 = Real.log 2 + Real.log 2 + Real.log 2 by ring, Real.exp_add,
        Real.exp_add, e2]; norm_num
    simp only [premiumArg] at h4
    rw [show -(1 * ((1 - 1 / 4) * (4 * Real.log 2 - 0))) = -(3 * Real.log 2) by ring,
      show 1 * (1 / 4 * (4 * Real.log 2 - 0)) = Real.log 2 by ring,
      show -(1 * ((1 - 1 / 4) * -(4 * Real.log 2 - 0))) = 3 * Real.log 2 by ring,
      show 1 * (1 / 4 * -(4 * Real.log 2 - 0)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_neg,
      e2, e3] at h4
    norm_num at h4

theorem premiumArg_hasDerivAt (r p x : ℝ) : HasDerivAt (premiumArg r p)
    (r * p * (1 - p) * (Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x))))) x := by
  have h1 : HasDerivAt (fun x => -(r * ((1 - p) * x))) (-(r * ((1 - p) * 1))) x :=
    (((hasDerivAt_id x).const_mul (1 - p)).const_mul r).neg
  have h2 : HasDerivAt (fun x => r * (p * x)) (r * (p * 1)) x :=
    ((hasDerivAt_id x).const_mul p).const_mul r
  exact ((h1.exp.const_mul p).add (h2.exp.const_mul (1 - p))).congr_deriv (by ring)

/-- **The risk premium increases with the risk** (p. 222): `c(π, ·)` is strictly increasing on
`x ≥ 0`. -/
theorem riskPremium_strictMonoOn (hr : 0 < r) (h0 : 0 < p) (h1 : p < 1) :
    StrictMonoOn (riskPremium r p) (Set.Ici 0) := by
  have hF : StrictMonoOn (premiumArg r p) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (premiumArg_hasDerivAt r p x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(premiumArg_hasDerivAt r p x).deriv]
    have h2 : -(r * ((1 - p) * x)) < r * (p * x) := by
      have := mul_pos hr (mul_pos h0 hx)
      have := mul_pos hr (mul_pos (sub_pos.2 h1) hx)
      linarith
    exact mul_pos (mul_pos (mul_pos hr h0) (sub_pos.2 h1)) (sub_pos.2 (Real.exp_lt_exp.2 h2))
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (Real.log_lt_log
    (lt_of_lt_of_le one_pos (one_le_premiumArg h0.le h1.le x)) (hF hx hy hxy)) (one_div_pos.2 hr)

/-- The incentive constraint (5.82) and the participation constraint (5.83), for an outside option
with certainty equivalent `w` (`w = 0` in the book until Remark 2). -/
def CaraFeasible (r : ℝ) (B : Binary) (w : ℝ) (t : Pair) : Prop :=
  B.p0 * caraU r t.hi + (1 - B.p0) * caraU r t.lo ≤
      B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi) ∧
    caraU r w ≤ B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi)

/-- Effort can be induced: `exp(r ψ) < (1 - π₀)/(1 - π₁)`. -/
def CaraInducible (r : ℝ) (B : Binary) : Prop :=
  Real.exp (r * B.psi) * (1 - B.p1) < 1 - B.p0

/-- The second-best power of incentives `Δt^SB`, in closed form. -/
noncomputable def caraPower (r : ℝ) (B : Binary) : ℝ :=
  -(1 / r * Real.log ((1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1)) /
    (Real.exp (r * B.psi) * B.p1 - B.p0)))

/-- **Equations (5.85)-(5.86)** (Laffont-Martimort, pp. 222-223): the constraints in certainty
equivalents. -/
theorem equation_5_85_5_86 (hr : 0 < r) (B : Binary) (w : ℝ) (t : Pair) :
    CaraFeasible r B w t ↔
      t.mean B.p0 - riskPremium r B.p0 (t.hi - t.lo) ≤
          t.mean B.p1 - B.psi - riskPremium r B.p1 (t.hi - t.lo) ∧
        w ≤ t.mean B.p1 - B.psi - riskPremium r B.p1 (t.hi - t.lo) := by
  unfold CaraFeasible
  rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, equation_5_84 hr B.p1_pos.le B.p1_lt_one.le,
    (caraU_strictMono hr).le_iff_le, (caraU_strictMono hr).le_iff_le]
  have e : B.p1 * (t.hi - B.psi) + (1 - B.p1) * (t.lo - B.psi) -
      riskPremium r B.p1 (t.hi - B.psi - (t.lo - B.psi)) =
      t.mean B.p1 - B.psi - riskPremium r B.p1 (t.hi - t.lo) := by
    rw [show t.hi - B.psi - (t.lo - B.psi) = t.hi - t.lo by ring]; unfold Pair.mean; ring
  rw [e]; rfl

theorem exp_effort_gt (hr : 0 < r) (B : Binary) : 1 < Real.exp (r * B.psi) :=
  Real.one_lt_exp_iff.2 (mul_pos hr B.psi_pos)

/-- The incentive constraint in terms of `z = exp(-r Δt)`: it is linear. -/
theorem cara_ic_iff (B : Binary) (t : Pair) :
    B.p0 * caraU r t.hi + (1 - B.p0) * caraU r t.lo ≤
        B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi) ↔
      Real.exp (-(r * (t.hi - t.lo))) * (Real.exp (r * B.psi) * B.p1 - B.p0) ≤
        1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := by
  have hL := Real.exp_pos (-(r * t.lo))
  have e1 : caraU r t.hi = -(Real.exp (-(r * t.lo)) * Real.exp (-(r * (t.hi - t.lo)))) := by
    rw [caraU, ← Real.exp_add]; ring_nf
  have e2 : caraU r (t.hi - B.psi) =
      -(Real.exp (-(r * t.lo)) * (Real.exp (-(r * (t.hi - t.lo))) * Real.exp (r * B.psi))) := by
    rw [caraU, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e3 : caraU r (t.lo - B.psi) = -(Real.exp (-(r * t.lo)) * Real.exp (r * B.psi)) := by
    rw [caraU, ← Real.exp_add]; ring_nf
  have e4 : caraU r t.lo = -(Real.exp (-(r * t.lo)) * 1) := by rw [caraU, mul_one]
  rw [e1, e2, e3, e4]
  generalize Real.exp (-(r * t.lo)) = L at *
  generalize Real.exp (-(r * (t.hi - t.lo))) = z
  generalize Real.exp (r * B.psi) = E
  rw [← sub_nonneg, ← sub_nonneg (b := z * (E * B.p1 - B.p0))]
  rw [show B.p1 * -(L * (z * E)) + (1 - B.p1) * -(L * E) -
      (B.p0 * -(L * z) + (1 - B.p0) * -(L * 1)) =
    L * (1 - B.p0 - E * (1 - B.p1) - z * (E * B.p1 - B.p0)) by ring]
  exact mul_nonneg_iff_of_pos_left hL

theorem caraPower_pos (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) : 0 < caraPower r B := by
  have hE := exp_effort_gt hr B
  have hp := B.p1_pos
  have h1 : 0 < Real.exp (r * B.psi) * B.p1 - B.p0 := by
    have := mul_lt_mul_of_pos_right hE hp
    linarith [B.p0_lt_p1]
  have h2 : 0 < 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := sub_pos.2 hi
  have h3 := Real.log_neg (div_pos h2 h1) (by rw [div_lt_one h1]; linarith)
  have := mul_neg_of_pos_of_neg (one_div_pos.2 hr) h3
  unfold caraPower; linarith

/-- **The set of incentive-feasible transfer pairs** (pp. 222-224), for an outside option with
certainty equivalent `w`. If `exp(r ψ) < (1 - π₀)/(1 - π₁)`, a pair is feasible if and only if
`Δt ≥ Δt^SB` and `π₁ t̄ + (1 - π₁) t̲ ≥ w + ψ + c(π₁, Δt)`: the power of incentives does not depend
on `w`, and the agent's wealth moves only the average transfer. Otherwise no pair is feasible. -/
theorem caraFeasible_iff (hr : 0 < r) (B : Binary) (w : ℝ) :
    (CaraInducible r B → ∀ t : Pair, CaraFeasible r B w t ↔ caraPower r B ≤ t.hi - t.lo ∧
        w + B.psi + riskPremium r B.p1 (t.hi - t.lo) ≤ t.mean B.p1) ∧
      (¬ CaraInducible r B → ∀ t, ¬ CaraFeasible r B w t) := by
  have hE := exp_effort_gt hr B
  have h1 : 0 < Real.exp (r * B.psi) * B.p1 - B.p0 := by
    have := mul_lt_mul_of_pos_right hE B.p1_pos
    linarith [B.p0_lt_p1]
  refine ⟨fun hi t => ?_, fun hi t ht => ?_⟩
  · have h2 : 0 < 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := sub_pos.2 hi
    have hpc := (equation_5_85_5_86 hr B w t).1
    have k1 : caraPower r B ≤ t.hi - t.lo ↔
        Real.exp (-(r * (t.hi - t.lo))) * (Real.exp (r * B.psi) * B.p1 - B.p0) ≤
          1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := by
      rw [← le_div_iff₀ h1, ← Real.le_log_iff_exp_le (div_pos h2 h1)]
      unfold caraPower
      set l := Real.log ((1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1)) /
        (Real.exp (r * B.psi) * B.p1 - B.p0))
      have e : r * (1 / r * l) = l := by field_simp
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left h hr.le
        linarith
      · intro h
        refine le_of_mul_le_mul_left ?_ hr
        linarith
    rw [k1, ← cara_ic_iff B t]
    constructor
    · intro h
      exact ⟨h.1, by linarith [(hpc h).2]⟩
    · rintro ⟨h3, h4⟩
      refine ⟨h3, ?_⟩
      rw [equation_5_84 hr B.p1_pos.le B.p1_lt_one.le, (caraU_strictMono hr).le_iff_le,
        show t.hi - B.psi - (t.lo - B.psi) = t.hi - t.lo by ring]
      unfold Pair.mean at h4; linarith
  · have h2 : 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) ≤ 0 := sub_nonpos.2 (not_lt.1 hi)
    have := (cara_ic_iff B t).1 ht.1
    have := mul_pos (Real.exp_pos (-(r * (t.hi - t.lo)))) h1
    linarith

/-- **Equations (5.87)-(5.88)** (Laffont-Martimort, p. 223): the incentive constraint is
`Δπ Δt ≥ ψ + c(π₁, Δt) - c(π₀, Δt)`; it holds iff `Δt ≥ Δt^SB`, and `Δt^SB > 0` is the only solution
of the equation. -/
theorem equation_5_87_5_88 (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) :
    0 < caraPower r B ∧
      (∀ x, B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x ≤ B.dp * x ↔ caraPower r B ≤ x) ∧
      ∀ x, B.dp * x = B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x ↔ x = caraPower r B := by
  have hE := exp_effort_gt hr B
  have h1 : 0 < Real.exp (r * B.psi) * B.p1 - B.p0 := by
    have := mul_lt_mul_of_pos_right hE B.p1_pos
    linarith [B.p0_lt_p1]
  have hiff : ∀ x, B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x ≤ B.dp * x ↔
      caraPower r B ≤ x := by
    intro x
    -- a pair with this difference and a high enough mean satisfies the participation constraint
    set m := B.psi + riskPremium r B.p1 x with hm
    have h2 := (caraFeasible_iff hr B 0).1 hi ⟨m + (1 - B.p1) * x, m - B.p1 * x⟩
    have h3 := equation_5_85_5_86 hr B 0 ⟨m + (1 - B.p1) * x, m - B.p1 * x⟩
    have e1 : (⟨m + (1 - B.p1) * x, m - B.p1 * x⟩ : Pair).mean B.p1 = m := by
      simp only [Pair.mean]; ring
    have e0 : (⟨m + (1 - B.p1) * x, m - B.p1 * x⟩ : Pair).mean B.p0 = m - B.dp * x := by
      simp only [Pair.mean, Binary.dp]; ring
    have e2 : m + (1 - B.p1) * x - (m - B.p1 * x) = x := by ring
    simp only [e0, e1, e2] at h2 h3
    rw [h2] at h3
    constructor
    · intro h
      exact (h3.2 ⟨by linarith, by linarith⟩).1
    · intro h
      linarith [(h3.1 ⟨h, by linarith⟩).1]
  refine ⟨caraPower_pos hr hi, hiff, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- equality in the constraint is equality in the linear form
    have hle := (hiff x).1 h.ge
    refine le_antisymm (not_lt.1 fun hlt => ?_) hle
    have hm : (Pair.mk x 0).mean B.p1 - (Pair.mk x 0).mean B.p0 = B.dp * x := by
      simp only [Pair.mean, Binary.dp]; ring
    have e : B.p0 * caraU r x + (1 - B.p0) * caraU r 0 =
        B.p1 * caraU r (x - B.psi) + (1 - B.p1) * caraU r (0 - B.psi) := by
      rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, equation_5_84 hr B.p1_pos.le B.p1_lt_one.le,
        show x - B.psi - (0 - B.psi) = x - 0 by ring, sub_zero]
      congr 1
      simp only [Pair.mean] at hm; linarith
    set D := (caraPower r B : ℝ) with hD
    have hz : Real.exp (-(r * x)) < Real.exp (-(r * D)) :=
      Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hlt hr))
    have i1 := (cara_ic_iff B ⟨D, 0⟩).1 (((caraFeasible_iff hr B
      (D * B.p1 - B.psi - riskPremium r B.p1 D)).1 hi ⟨D, 0⟩).2 ⟨by simp [hD], by
        simp only [Pair.mean, sub_zero]; linarith⟩).1
    simp only [sub_zero] at i1
    have i2 := mul_lt_mul_of_pos_right hz h1
    have e1 : caraU r (x - B.psi) = -(Real.exp (-(r * x)) * Real.exp (r * B.psi)) := by
      rw [caraU, ← Real.exp_add]; ring_nf
    have e3 : caraU r (0 - B.psi) = -Real.exp (r * B.psi) := by rw [caraU]; ring_nf
    have e4 : caraU r 0 = -1 := by simp [caraU]
    rw [e1, e3, e4, caraU] at e
    linarith
  · subst h
    refine le_antisymm ?_ ((hiff _).2 le_rfl)
    -- just below the threshold the constraint fails; pass to the limit
    have hc : ∀ q, 0 ≤ q → q ≤ 1 → Continuous (riskPremium r q) := fun q a b =>
      continuous_const.mul ((continuous_iff_continuousAt.2 fun x =>
        (premiumArg_hasDerivAt r q x).continuousAt).log fun x =>
          (lt_of_lt_of_le one_pos (one_le_premiumArg a b x)).ne')
    have hcl : IsClosed {x : ℝ | B.dp * x ≤ B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x} :=
      isClosed_le (by fun_prop) ((continuous_const.add (hc _ B.p1_pos.le B.p1_lt_one.le)).sub
        (hc _ B.p0_nonneg B.p0_lt_one.le))
    have hsub : Set.Iio (caraPower r B) ⊆
        {x : ℝ | B.dp * x ≤ B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x} := fun x hx =>
      (not_le.1 fun h => absurd ((hiff x).1 h) (not_le.2 hx)).le
    have := closure_minimal hsub hcl
    rw [closure_Iio] at this
    exact this (Set.mem_Iic.2 le_rfl)

/-- The optimal contract (5.89)-(5.90) for an outside option of certainty equivalent `w`. -/
noncomputable def caraContract (r : ℝ) (B : Binary) (w : ℝ) : Pair :=
  ⟨w + B.psi + riskPremium r B.p1 (caraPower r B) + (1 - B.p1) * caraPower r B,
    w + B.psi + riskPremium r B.p1 (caraPower r B) - B.p1 * caraPower r B⟩

/-- **Equations (5.89)-(5.90)** (Laffont-Martimort, p. 223), for any `w`: this contract is feasible,
costs `w + ψ + c(π₁, Δt^SB)`, and is the only one of least cost among all feasible contracts. Both
constraints bind. -/
theorem equation_5_89_5_90 (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) (w : ℝ) :
    CaraFeasible r B w (caraContract r B w) ∧
      (caraContract r B w).mean B.p1 = w + B.psi + riskPremium r B.p1 (caraPower r B) ∧
      (∀ t, CaraFeasible r B w t → (caraContract r B w).mean B.p1 ≤ t.mean B.p1 ∧
        (t.mean B.p1 ≤ (caraContract r B w).mean B.p1 → t = caraContract r B w)) ∧
      B.p1 * caraU r ((caraContract r B w).hi - B.psi) +
        (1 - B.p1) * caraU r ((caraContract r B w).lo - B.psi) = caraU r w ∧
      B.p0 * caraU r (caraContract r B w).hi + (1 - B.p0) * caraU r (caraContract r B w).lo =
        caraU r w := by
  have hD := caraPower_pos hr hi
  have hiff := (caraFeasible_iff hr B w).1 hi
  have e1 : (caraContract r B w).mean B.p1 = w + B.psi + riskPremium r B.p1 (caraPower r B) := by
    simp only [caraContract, Pair.mean]; ring
  have e2 : (caraContract r B w).hi - (caraContract r B w).lo = caraPower r B := by
    simp only [caraContract]; ring
  have hmono := riskPremium_strictMonoOn (p := B.p1) hr B.p1_pos B.p1_lt_one
  refine ⟨(hiff _).2 ⟨e2.ge, by rw [e1, e2]⟩, e1, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hiff t).1 ht
    have h3 := hmono.monotoneOn (Set.mem_Ici.2 hD.le) (Set.mem_Ici.2 (hD.le.trans h1)) h1
    refine ⟨by rw [e1]; linarith, fun h4 => ?_⟩
    rw [e1] at h4
    have h5 : caraPower r B = t.hi - t.lo :=
      hmono.injOn (Set.mem_Ici.2 hD.le) (Set.mem_Ici.2 (hD.le.trans h1)) (by linarith)
    have h6 : t.mean B.p1 = w + B.psi + riskPremium r B.p1 (caraPower r B) :=
      le_antisymm h4 (by rw [h5]; exact h2)
    unfold Pair.mean at h6
    ext
    · simp only [caraContract]; rw [← h6, h5]; ring
    · simp only [caraContract]; rw [← h6, h5]; ring
  · rw [equation_5_84 hr B.p1_pos.le B.p1_lt_one.le,
      show (caraContract r B w).hi - B.psi - ((caraContract r B w).lo - B.psi) =
        (caraContract r B w).hi - (caraContract r B w).lo by ring, e2]
    congr 1
    unfold Pair.mean at e1; linarith
  · rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, e2]
    congr 1
    have h1 := ((equation_5_87_5_88 hr hi).2.2 _).2 rfl
    have h2 := (caraContract r B w).mean_sub_mean B.p1 B.p0
    rw [e2, e1] at h2
    unfold Binary.dp at h1
    unfold Pair.mean at h2
    linarith

/-- **Equation (5.91) and the choice of effort** (Laffont-Martimort, p. 223). Without effort the
least expected transfer is `w`, paid as a constant wage; under complete information effort costs
`w + ψ`. So the principal induces effort in the second best iff `Δπ ΔS ≥ ψ + c(π₁, Δt^SB)` and in
the first best iff `Δπ ΔS ≥ ψ`; the difference is strictly positive. -/
theorem claim_5_cara_effort (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) (w : ℝ) (S : Pair) :
    (∀ t : Pair, caraU r w ≤ B.p0 * caraU r t.hi + (1 - B.p0) * caraU r t.lo → w ≤ t.mean B.p0) ∧
      (∀ t : Pair,
        caraU r w ≤ B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi) →
          w + B.psi ≤ t.mean B.p1) ∧
      (S.mean B.p0 - w ≤ S.mean B.p1 - (caraContract r B w).mean B.p1 ↔
        B.psi + riskPremium r B.p1 (caraPower r B) ≤ B.benefit S) ∧
      (S.mean B.p0 - w ≤ S.mean B.p1 - (w + B.psi) ↔ B.psi ≤ B.benefit S) ∧
      0 < riskPremium r B.p1 (caraPower r B) := by
  have e : S.mean B.p1 - S.mean B.p0 = B.benefit S := S.mean_sub_mean _ _
  have e1 := (equation_5_89_5_90 hr hi w).2.1
  have hD := caraPower_pos hr hi
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, (caraU_strictMono hr).le_iff_le] at ht
    have := riskPremium_nonneg hr B.p0_nonneg B.p0_lt_one.le (t.hi - t.lo)
    unfold Pair.mean; linarith
  · rw [equation_5_84 hr B.p1_pos.le B.p1_lt_one.le, (caraU_strictMono hr).le_iff_le] at ht
    have := riskPremium_nonneg hr B.p1_pos.le B.p1_lt_one.le (t.hi - B.psi - (t.lo - B.psi))
    unfold Pair.mean; linarith
  · rw [e1]; constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · have := riskPremium_strictMonoOn (p := B.p1) hr B.p1_pos B.p1_lt_one (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hD.le) hD
    rwa [riskPremium_zero] at this

/-- **Remark 2** (Laffont-Martimort, p. 224): with an outside option of certainty equivalent `w` the
optimal transfers are those for `w = 0` plus `w`. More generally the whole feasible set is
translated. -/
theorem claim_5_translation (hr : 0 < r) (B : Binary) (w : ℝ) :
    caraContract r B w = (caraContract r B 0).map (fun x => x + w) ∧
      ∀ t : Pair, CaraFeasible r B 0 t ↔ CaraFeasible r B w (t.map fun x => x + w) := by
  constructor
  · ext <;> simp only [caraContract, Pair.map] <;> ring
  · intro t
    rw [equation_5_85_5_86 hr, equation_5_85_5_86 hr]
    have e : ∀ q, (t.map fun x => x + w).mean q = t.mean q + w := fun q => by
      simp only [Pair.map, Pair.mean]; ring
    have e2 : (t.map fun x => x + w).hi - (t.map fun x => x + w).lo = t.hi - t.lo := by
      simp only [Pair.map]; ring
    rw [e, e, e2]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **Remark 3** (Laffont-Martimort, p. 224): as `r → 0` the risk premium is `r π (1 - π) x²/2` to
the first order. -/
theorem claim_5_small_risk (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) :
    Filter.Tendsto (fun r => riskPremium r p x / r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (p * (1 - p) * x ^ 2 / 2)) := by
  have hpos : ∀ r, 0 < premiumArg r p x := fun r =>
    lt_of_lt_of_le one_pos (one_le_premiumArg h0 h1 x)
  have hF : ∀ r, HasDerivAt (fun r => premiumArg r p x)
      (p * (1 - p) * x * (Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x))))) r := by
    intro r
    have a1 : HasDerivAt (fun r : ℝ => -(r * ((1 - p) * x))) (-(1 * ((1 - p) * x))) r :=
      ((hasDerivAt_id r).mul_const _).neg
    have a2 : HasDerivAt (fun r : ℝ => r * (p * x)) (1 * (p * x)) r :=
      (hasDerivAt_id r).mul_const _
    exact ((a1.exp.const_mul p).add (a2.exp.const_mul (1 - p))).congr_deriv (by ring)
  have hcont : ContinuousAt (fun r => premiumArg r p x) 0 := (hF 0).continuousAt
  have hF0 : premiumArg 0 p x = 1 := by simp [premiumArg]
  have hlog : Filter.Tendsto (fun r => Real.log (premiumArg r p x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have := (hcont.log (hpos 0).ne').tendsto
    rw [hF0, Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun r : ℝ => r ^ 2) (nhds 0) (nhds (0 ^ 2)) :=
      (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hslope : Filter.Tendsto
      (fun r => (Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x)))) / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have a1 : HasDerivAt (fun r : ℝ => -(r * ((1 - p) * x))) (-(1 * ((1 - p) * x))) 0 :=
      ((hasDerivAt_id 0).mul_const _).neg
    have a2 : HasDerivAt (fun r : ℝ => r * (p * x)) (1 * (p * x)) 0 :=
      (hasDerivAt_id 0).mul_const _
    have a3 : HasDerivAt (fun r => Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x)))) x 0 :=
      (a2.exp.sub a1.exp).congr_deriv (by simp only [zero_mul, neg_zero, Real.exp_zero]; ring)
    have a4 := (hasDerivAt_iff_tendsto_slope.1 a3).mono_left
      (nhdsWithin_mono 0 (fun y (hy : (0 : ℝ) < y) => hy.ne' : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
    refine a4.congr fun r => ?_
    simp [slope_def_field]
  have key : Filter.Tendsto (fun r => Real.log (premiumArg r p x) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p * (1 - p) * x ^ 2 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun r => p * (1 - p) * x * (Real.exp (r * (p * x)) -
        Real.exp (-(r * ((1 - p) * x)))) / premiumArg r p x) (g' := fun r => 2 * r)
      (Filter.Eventually.of_forall fun r => (hF r).log (hpos r).ne')
      (Filter.Eventually.of_forall fun r => by simpa using hasDerivAt_pow 2 r)
      ?_ hlog hsq ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero two_ne_zero (ne_of_gt hr)
    · have h2 : Filter.Tendsto (fun r => premiumArg r p x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := hcont.tendsto
        rw [hF0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h3 := (hslope.const_mul (p * (1 - p) * x / 2)).div h2 one_ne_zero
      rw [show p * (1 - p) * x / 2 * x / 1 = p * (1 - p) * x ^ 2 / 2 by ring] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : r ≠ 0 := ne_of_gt hr
      have := (hpos r).ne'
      simp only [Pi.div_apply]
      field_simp
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  unfold riskPremium; field_simp

/-- **Remark 3**, continued: `Δt^SB → ψ/Δπ` as `r → 0`; in particular effort can be induced for all
small `r`. -/
theorem claim_5_small_risk_power (B : Binary) :
    (∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), CaraInducible r B) ∧
      Filter.Tendsto (fun r => caraPower r B) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (B.psi / B.dp)) := by
  have hd := B.dp_pos
  have hE : HasDerivAt (fun r : ℝ => Real.exp (r * B.psi)) B.psi 0 := by
    have a2 : HasDerivAt (fun r : ℝ => r * B.psi) (1 * B.psi) 0 := (hasDerivAt_id 0).mul_const _
    exact a2.exp.congr_deriv (by simp)
  have hN : HasDerivAt (fun r : ℝ => 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1))
      (-(B.psi * (1 - B.p1))) 0 := (hE.mul_const _).const_sub _
  have hM : HasDerivAt (fun r : ℝ => Real.exp (r * B.psi) * B.p1 - B.p0) (B.psi * B.p1) 0 :=
    (hE.mul_const _).sub_const _
  have eN : 1 - B.p0 - Real.exp (0 * B.psi) * (1 - B.p1) = B.dp := by
    simp only [zero_mul, Real.exp_zero, Binary.dp]; ring
  have eM : Real.exp (0 * B.psi) * B.p1 - B.p0 = B.dp := by
    simp only [zero_mul, Real.exp_zero, Binary.dp]; ring
  constructor
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h1 : 0 < 1 - B.p0 - Real.exp (0 * B.psi) * (1 - B.p1) := by rw [eN]; exact hd
    filter_upwards [hN.continuousAt.eventually_const_lt h1] with r hr
    exact sub_pos.1 hr
  · have hQ := (hN.div hM (by rw [eM]; exact hd.ne')).log (by
      simp only [Pi.div_apply]; rw [eN, eM]; exact (div_pos hd hd).ne')
    have hQ' : HasDerivAt (fun r : ℝ => Real.log ((1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1)) /
        (Real.exp (r * B.psi) * B.p1 - B.p0))) (-(B.psi / B.dp)) 0 := by
      refine hQ.congr_deriv ?_
      simp only [Pi.div_apply]
      rw [eN, eM]
      field_simp; ring
    have h4 := (hasDerivAt_iff_tendsto_slope.1 hQ'.neg).mono_left
      (nhdsWithin_mono 0 (fun y (hy : (0 : ℝ) < y) => hy.ne' : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
    rw [neg_neg] at h4
    refine h4.congr fun r => ?_
    have h0 : Real.log ((1 - B.p0 - Real.exp (0 * B.psi) * (1 - B.p1)) /
        (Real.exp (0 * B.psi) * B.p1 - B.p0)) = 0 := by
      rw [eN, eM, div_self hd.ne', Real.log_one]
    simp only [slope_def_field, Pi.neg_apply, h0, caraPower]
    ring

/-- The power of incentives with mean-variance preferences `E t - ψ - (r/2) var t`, corrected. -/
noncomputable def meanVariancePower (r : ℝ) (B : Binary) : ℝ :=
  (1 - Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))) / (r * (1 - B.p1 - B.p0))

/-- **Remark 3, the explicit solution** (Laffont-Martimort, p. 224), corrected. With mean-variance
preferences the binding incentive constraint is
`Δπ x = ψ + r π₁ (1 - π₁) x²/2 - r π₀ (1 - π₀) x²/2`, and
`x = (1 - √(1 - (2 r ψ/Δπ)(1 - π₁ - π₀)))/(r (1 - π₁ - π₀))` solves it when the root exists and
`π₀ + π₁ ≠ 1`; for `π₀ + π₁ = 1` the solution is `ψ/Δπ`. The solution tends to `ψ/Δπ` as `r → 0`. -/
theorem claim_5_mean_variance (B : Binary) :
    (∀ r, 0 < r → 1 - B.p1 - B.p0 ≠ 0 → 0 ≤ 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0) →
      0 < meanVariancePower r B ∧ B.dp * meanVariancePower r B = B.psi +
        r * (B.p1 * (1 - B.p1) * meanVariancePower r B ^ 2 / 2) -
        r * (B.p0 * (1 - B.p0) * meanVariancePower r B ^ 2 / 2)) ∧
      (1 - B.p1 - B.p0 = 0 → ∀ r, B.dp * (B.psi / B.dp) = B.psi +
        r * (B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2 / 2) -
        r * (B.p0 * (1 - B.p0) * (B.psi / B.dp) ^ 2 / 2)) ∧
      (1 - B.p1 - B.p0 ≠ 0 → Filter.Tendsto (fun r => meanVariancePower r B)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.psi / B.dp))) := by
  have hd := B.dp_pos
  have hpsi := B.psi_pos
  -- the root in the form without a difference
  have hroot : ∀ r, r ≠ 0 → 1 - B.p1 - B.p0 ≠ 0 →
      0 ≤ 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0) → meanVariancePower r B =
        2 * B.psi / B.dp / (1 + Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))) := by
    intro r hr hs hq
    have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
    unfold meanVariancePower
    set q := Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
    rw [div_eq_div_iff (mul_ne_zero hr hs) (by linarith)]
    linear_combination -h1
  refine ⟨fun r hr hs hq => ?_, fun hs r => ?_, fun hs => ?_⟩
  · have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
    constructor
    · rw [hroot r hr.ne' hs hq]
      exact div_pos (div_pos (by linarith) hd) (by linarith)
    · unfold meanVariancePower
      set q := Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
      have h3 : B.dp * q ^ 2 = B.dp - 2 * r * B.psi * (1 - B.p1 - B.p0) := by
        rw [h1]; field_simp
      have h4 : B.p1 * (1 - B.p1) - B.p0 * (1 - B.p0) = B.dp * (1 - B.p1 - B.p0) := by
        unfold Binary.dp; ring
      have h5 : ∀ y : ℝ, r * (B.p1 * (1 - B.p1) * y ^ 2 / 2) - r * (B.p0 * (1 - B.p0) * y ^ 2 / 2) =
          r * (B.dp * (1 - B.p1 - B.p0)) * y ^ 2 / 2 := fun y => by rw [← h4]; ring
      rw [add_sub_assoc, h5]
      generalize 1 - B.p1 - B.p0 = s at *
      have hr0 := hr.ne'
      field_simp
      linear_combination -h3
  · have h4 : B.p1 * (1 - B.p1) = B.p0 * (1 - B.p0) := by
      have : B.p1 * (1 - B.p1) - B.p0 * (1 - B.p0) = (B.p1 - B.p0) * (1 - B.p1 - B.p0) := by ring
      rw [hs, mul_zero] at this; linarith
    rw [mul_div_cancel₀ _ hd.ne', h4]; ring
  · have hc : ContinuousAt (fun r : ℝ => 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)) 0 := by
      fun_prop
    have h0 : (1 : ℝ) - 2 * 0 * B.psi / B.dp * (1 - B.p1 - B.p0) = 1 := by ring
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hc.eventually_const_lt (lt_of_lt_of_eq one_pos h0.symm))
    have h5 : Filter.Tendsto (fun r : ℝ => 2 * B.psi / B.dp /
        (1 + Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)))) (nhds 0)
        (nhds (B.psi / B.dp)) := by
      have h6 : ContinuousAt (fun r : ℝ => 2 * B.psi / B.dp /
          (1 + Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)))) 0 := by
        refine continuousAt_const.div (continuousAt_const.add hc.sqrt) ?_
        rw [h0, Real.sqrt_one]; norm_num
      have := h6.tendsto
      rw [h0, Real.sqrt_one, show 2 * B.psi / B.dp / (1 + 1) = B.psi / B.dp by ring] at this
      exact this
    refine (h5.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    exact (hroot r (ne_of_gt hr0) hs hr.le).symm

/-- **The printed solution of Remark 3 is wrong**: `(-1 + √(1 + (2 r ψ/Δπ)(1 - π₁ - π₀)))/(r (1 -
π₁ - π₀))` never solves the binding incentive constraint with mean-variance preferences. -/
theorem claim_5_mean_variance_printed_false (B : Binary) (hr : 0 < r) (hs : 1 - B.p1 - B.p0 ≠ 0)
    (hq : 0 ≤ 1 + 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)) :
    let x := (-1 + Real.sqrt (1 + 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))) /
      (r * (1 - B.p1 - B.p0))
    B.dp * x ≠ B.psi + r * (B.p1 * (1 - B.p1) * x ^ 2 / 2) -
      r * (B.p0 * (1 - B.p0) * x ^ 2 / 2) := by
  intro x h
  have hd := B.dp_pos
  have h1 := Real.sq_sqrt hq
  set q := Real.sqrt (1 + 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
  have h3 : B.dp * q ^ 2 = B.dp + 2 * r * B.psi * (1 - B.p1 - B.p0) := by
    rw [h1]; field_simp
  have h4 : B.p1 * (1 - B.p1) - B.p0 * (1 - B.p0) = B.dp * (1 - B.p1 - B.p0) := by
    unfold Binary.dp; ring
  have hx : r * (1 - B.p1 - B.p0) * x = -1 + q := mul_div_cancel₀ _ (mul_ne_zero hr.ne' hs)
  have h6 : B.dp * x = B.psi - r * (B.dp * (1 - B.p1 - B.p0)) * x ^ 2 / 2 := by
    have h7 : 2 * r * (1 - B.p1 - B.p0) * (B.dp * x) = 2 * r * (1 - B.p1 - B.p0) *
        (B.psi - r * (B.dp * (1 - B.p1 - B.p0)) * x ^ 2 / 2) := by
      have e : q = 1 + r * (1 - B.p1 - B.p0) * x := by linarith
      rw [e] at h3
      linear_combination h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hs) h7
  have h8 : r * (B.dp * (1 - B.p1 - B.p0)) * x ^ 2 = 0 := by
    rw [← h4] at h6 ⊢; linarith
  have h9 : x = 0 := by
    rcases mul_eq_zero.1 h8 with h | h
    · exact absurd h (mul_ne_zero hr.ne' (mul_ne_zero hd.ne' hs))
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  rw [h9] at h6
  have := B.psi_pos
  simp at h6; linarith

/-- An instance: for `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`, effort can be induced iff `r < ln(3/2)`. -/
theorem caraInducible_instance (r : ℝ) :
    CaraInducible r Binary.instanceA ↔ r < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  simp only [CaraInducible, Binary.instanceA, mul_one]
  constructor <;> intro h <;> linarith

end Incentives.MoralHazardConstraints
