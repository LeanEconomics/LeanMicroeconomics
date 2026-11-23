/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGPrincipalAgent.ExampleHA

/-!
# Grossman-Hart: with three profit levels the wage slope need not lie in `[0, 1]`

Tirole, *The Theory of the Firm*, §3, pp. 54-55.

"A reasonable prediction would be that a `$1` increase in profit results in an increase in the
manager's wage of between `$0` and `$1`. However, this need not hold. Even for a separable utility
function … Only when there are two possible profit levels … does one necessarily have
`0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`."

A finite model with three profit levels `Π = (0, 4, 8)`, two efforts (`true` = high, `false` =
low), probabilities `(1/4, 1/2, 1/4)` (high) and `(1/2, 1/4, 1/4)` (low), separable utility
`u(w) - Φ(e)` with `u(w) = -e^{-w}`, `Φ(high) = 3/20`, `Φ(low) = 0`, and reservation utility
`U₀ = -29/40`. The likelihoods are MWG's Figure 14.B.1 example `exA` (relabelled profit levels).

* `gh_costMin`: the scheme `w = (0, log (5/2), log 2)` is the cheapest way to induce high effort,
  by a bridge (`ghStep`, `gh_EU_bridge`, `gh_EW_bridge`) to MWG's `exA_optimal`.
* `claim_3_h`: inducing high effort with `w` is optimal for the shareholders (among all efforts
  and all schemes satisfying incentive compatibility and participation), and between the second
  and third profit levels a `$1` increase in profit LOWERS the wage:
  `(w₃ - w₂)/(Π₃ - Π₂) = (log 2 - log (5/2))/4 < 0`. (Two-level slope: `claim_3_g`.)
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory MWG.PrincipalAgent

/-- The probabilities of the three profit levels under high (`true`) and low (`false`) effort. -/
noncomputable def ghProb (e : Bool) : Fin 3 → ℝ :=
  if e then ![1 / 4, 1 / 2, 1 / 4] else ![1 / 2, 1 / 4, 1 / 4]

/-- The three profit levels `Π₁ < Π₂ < Π₃`. -/
def ghProfit : Fin 3 → ℝ := ![0, 4, 8]

/-- The manager's expected utility `∑ pᵢ(e) u(wᵢ) - Φ(e)`, `u(w) = -e^{-w}`. -/
noncomputable def ghEU (e : Bool) (w : Fin 3 → ℝ) : ℝ :=
  ∑ i, ghProb e i * -Real.exp (-w i) - if e then 3 / 20 else 0

/-- Incentive compatibility and participation (`U₀ = -29/40`) for inducing `e` with `w`. -/
def GHFeasible (e : Bool) (w : Fin 3 → ℝ) : Prop :=
  -29 / 40 ≤ ghEU e w ∧ ∀ e', ghEU e' w ≤ ghEU e w

/-- The shareholders' expected profit `∑ pᵢ(e)(Πᵢ - wᵢ)`. -/
noncomputable def ghValue (e : Bool) (w : Fin 3 → ℝ) : ℝ := ∑ i, ghProb e i * (ghProfit i - w i)

/-- The optimal scheme for high effort: `w = (0, log (5/2), log 2)`. -/
noncomputable def ghW : Fin 3 → ℝ := ![0, Real.log (5 / 2), Real.log 2]

/-- A wage vector as a step function on MWG's profit points `0, 1, 2`. -/
noncomputable def ghStep (w : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  if x < 1 / 2 then w 0 else if x < 3 / 2 then w 1 else w 2

theorem ghStep_adm (w : Fin 3 → ℝ) : exA.Adm (ghStep w) :=
  ⟨Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const), fun _ => ⟨dmeas_integrable _ _, dmeas_integrable _ _⟩⟩

theorem ghStep_pts (w : Fin 3 → ℝ) :
    ghStep w 0 = w 0 ∧ ghStep w 1 = w 1 ∧ ghStep w 2 = w 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ghStep]

/-- Bridge: MWG's expected utility of the step function is `ghEU`. -/
theorem gh_EU_bridge (e : Bool) (w : Fin 3 → ℝ) : exA.EU e (ghStep w) = ghEU e w := by
  have hc : exA.EU e (ghStep w) = ∫ x, -Real.exp (-ghStep w x) * exF e x ∂dmeas exPts -
      (if e then 3 / 20 else 0) := rfl
  obtain ⟨h0, h1, h2⟩ := ghStep_pts w
  rw [hc, exA_integral, h0, h1, h2, ghEU, Fin.sum_univ_three]
  cases e <;> simp [exF, ghProb] <;> ring

/-- Bridge: MWG's expected wage of the step function is `∑ pᵢ(e) wᵢ`. -/
theorem gh_EW_bridge (e : Bool) (w : Fin 3 → ℝ) :
    exA.EW e (ghStep w) = ∑ i, ghProb e i * w i := by
  have hc : exA.EW e (ghStep w) = ∫ x, ghStep w x * exF e x ∂dmeas exPts := rfl
  obtain ⟨h0, h1, h2⟩ := ghStep_pts w
  rw [hc, exA_integral, h0, h1, h2, Fin.sum_univ_three]
  cases e <;> simp [exF, ghProb] <;> ring

theorem ghStep_ghW : ghStep ghW = exW := by
  funext x
  simp [ghStep, ghW, exW]

/-- `w = (0, log (5/2), log 2)` minimizes the expected wage among schemes that induce high
effort and satisfy participation (bridge to MWG's `exA_optimal`, Figure 14.B.1). -/
theorem gh_costMin : GHFeasible true ghW ∧
    ∀ w, GHFeasible true w → ∑ i, ghProb true i * ghW i ≤ ∑ i, ghProb true i * w i := by
  obtain ⟨⟨⟨_, hpart⟩, hic⟩, hmin⟩ := exA_optimal
  rw [← ghStep_ghW] at hpart hic hmin
  refine ⟨⟨?_, fun e' => ?_⟩, fun w hw => ?_⟩
  · rw [← gh_EU_bridge]; exact hpart
  · rw [← gh_EU_bridge, ← gh_EU_bridge]; exact hic e'
  · rw [← gh_EW_bridge, ← gh_EW_bridge]
    refine hmin (ghStep w) ⟨⟨ghStep_adm w, ?_⟩, fun e' => ?_⟩
    · rw [gh_EU_bridge]; exact hw.1
    · rw [gh_EU_bridge, gh_EU_bridge]; exact hw.2 e'

/-- **Claim** (Tirole, §3, pp. 54-55; Grossman and Hart 1983). "A `$1` increase in profit results
in an increase in the manager's wage of between `$0` and `$1`" need not hold with three profit
levels, even with separable utility. In the model above, the shareholders' optimum is to induce
high effort with `w = (0, log (5/2), log 2)`: it is feasible and every feasible pair (effort,
scheme) gives them at most as much expected profit. Yet the wage falls between the second and
third profit levels: `(w₃ - w₂)/(Π₃ - Π₂) < 0`. -/
theorem claim_3_h : GHFeasible true ghW ∧
    (∀ e w, GHFeasible e w → ghValue e w ≤ ghValue true ghW) ∧
    (ghW 2 - ghW 1) / (ghProfit 2 - ghProfit 1) < 0 := by
  obtain ⟨hfeas, hmin⟩ := gh_costMin
  have hl1 : Real.log (5 / 2) ≤ 5 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hl2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hval : ghValue true ghW = 4 - (1 / 2 * Real.log (5 / 2) + 1 / 4 * Real.log 2) := by
    simp [ghValue, ghProb, ghProfit, ghW, Fin.sum_univ_three]
    ring
  refine ⟨hfeas, fun e w hw => ?_, ?_⟩
  · cases e
    · -- low effort: participation forces an expected wage of at least `11/40`
      have hp := hw.1
      simp only [ghEU, ghProb, Fin.sum_univ_three] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hp
      have e0 := Real.add_one_le_exp (-w 0)
      have e1 := Real.add_one_le_exp (-w 1)
      have e2 := Real.add_one_le_exp (-w 2)
      rw [hval]
      simp only [ghValue, ghProb, ghProfit, Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      nlinarith
    · have h := hmin w hw
      have hs : ∀ v : Fin 3 → ℝ, ghValue true v = 4 - ∑ i, ghProb true i * v i := by
        intro v
        simp [ghValue, ghProb, ghProfit, Fin.sum_univ_three]
        ring
      rw [hs, hs]
      linarith
  · have : Real.log 2 < Real.log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    simp only [ghW, ghProfit, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    apply div_neg_of_neg_of_pos <;> norm_num
    linarith

end TIO.TheoryOfTheFirm
