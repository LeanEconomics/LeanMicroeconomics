/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicOptimal

/-!
# The public good example with two agents and uniform types

Börgers, *An Introduction to the Theory of Mechanism Design*, Example 3.3 with Propositions 3.10 and
3.11 (pp. 58-63).

* `publicUniform`: two agents with independent types, uniform on `[0, 1]`; `thresholdRule s`:
  produce iff `θ_1 + θ_2 > s`; `equation_3_37`.
* `equation_3_38`, ..., `equation_3_51`: cost, revenue and surplus `D(s)` of the rule with threshold
  `s`; `example_3_3_two_solutions`: `D(s) = 0` has exactly two solutions in `(0, 2]`.
* `IsUtilitarianThreshold c s` is the condition of Proposition 3.10. For `0 < c < 2` exactly one `s`
  satisfies it (`utilitarianThreshold_unique`), and `c < s < 1 + c/2` (`utilitarianThreshold_mem`).
* `proposition_3_10`, `proposition_3_11`: the mechanisms that maximise expected welfare, or expected
  profit, are those with the threshold `s`, or `1 + c/2`, up to events of probability zero, and with
  the payments determined by incentive compatibility. Such mechanisms exist.
* `figure_3_2`: the comparison of the thresholds, and their limits as `c → 0` and `c → 2`.
* `claim_3_3_kkt_printed_false`: the conditions (3.31), (3.32) as printed on p. 55 are satisfied by
  a rule that is not optimal (`c = 1`, `λ = 1`).

**Correction.** The rewriting of the derivative in (3.50) and the bound `-1/4` are wrong
(`equation_3_50_printed_false`): the derivative is `-(1 - c/2)² / 2` (`equation_3_50`). It is
negative for `c < 2`, so that the conclusion `D(1 + c/2) > 0` is correct (`equation_3_49`).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 uniform01_integral uniform01_cdf)

/-! ### The environment -/

/-- Two agents whose types are uniform on `[0, 1]` (Börgers, p. 58). -/
noncomputable def publicUniform : Fin 2 → TypeDensity := fun _ => uniform01

theorem publicUniform_profile {θ : Fin 2 → ℝ} :
    IsProfile publicUniform θ ↔ ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem publicUniform_dens {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : uniform01.dens x = 1 := by
  change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) x = 1
  rw [Set.indicator_of_mem hx]; norm_num

/-- `ψ(x) = 2x - 1` for the uniform distribution. -/
theorem publicUniform_virtual {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniform01.virtualValue x = 2 * x - 1 := by
  rw [TypeDensity.virtualValue, publicUniform_dens hx, uniform01_cdf hx]; ring

/-- Assumption 3.2 holds in Example 3.3. -/
theorem publicUniform_regular (i : Fin 2) : StrictMonoOn (publicUniform i).virtualValue
    (Set.Icc (publicUniform i).lo (publicUniform i).hi) := by
  intro x hx y hy hxy
  change uniform01.virtualValue x < uniform01.virtualValue y
  rw [publicUniform_virtual hx, publicUniform_virtual hy]
  linarith

theorem publicUniform_sums : ∑ i, (publicUniform i).lo = 0 ∧ ∑ i, (publicUniform i).hi = 2 := by
  constructor
  · change ∑ _i : Fin 2, (0 : ℝ) = 0; simp
  · change ∑ _i : Fin 2, (1 : ℝ) = 2; simp

/-- Produce iff `θ_1 + θ_2 > s`. -/
noncomputable def thresholdRule (s : ℝ) : (Fin 2 → ℝ) → ℝ := {θ | s < ∑ i, θ i}.indicator 1

theorem thresholdRule_apply (s : ℝ) (θ : Fin 2 → ℝ) :
    thresholdRule s θ = if s < θ 0 + θ 1 then 1 else 0 := by
  simp only [thresholdRule, Set.indicator, Set.mem_ofPred_eq, Fin.sum_univ_two, Pi.one_apply]

theorem thresholdRule_facts (s : ℝ) : IsDecisionRule publicUniform (thresholdRule s) ∧
    IsDeterministic publicUniform (thresholdRule s) :=
  sumRule_facts (w := fun _ x => x) (fun _ => measurable_id) publicUniform s

theorem thresholdRule_monotone (s : ℝ) (i : Fin 2) :
    MonotoneOn (interimAlloc publicUniform (fun θ (_ : Fin 2) => thresholdRule s θ) i)
      (Set.Icc (publicUniform i).lo (publicUniform i).hi) :=
  sumRule_monotone (w := fun _ x => x) (fun _ => measurable_id)
    (fun _ _ _ _ _ h => h) s i

/-- **(3.37)** (Börgers, p. 58): rule (3.34) for the multiplier `l` has the threshold
`((1 + l) c + 2 l) / (1 + 2 l)`. -/
theorem equation_3_37 (c : ℝ) {l : ℝ} (hl : 0 ≤ l) {θ : Fin 2 → ℝ}
    (hθ : IsProfile publicUniform θ) : secondBestRule publicUniform c l θ =
      thresholdRule ((1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2) θ := by
  have h : c + ∑ i, l / (1 + l) * ((1 - (publicUniform i).cdf (θ i)) /
      (publicUniform i).dens (θ i)) < ∑ i, θ i ↔
      (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 < ∑ i, θ i := by
    have e : ∀ i, (1 - (publicUniform i).cdf (θ i)) / (publicUniform i).dens (θ i) = 1 - θ i :=
      fun i => by
        change (1 - uniform01.cdf (θ i)) / uniform01.dens (θ i) = _
        rw [publicUniform_dens (hθ i), uniform01_cdf (hθ i), div_one]
    simp only [e, Fin.sum_univ_two]
    have h1 : 0 < 1 + l := by linarith
    have h2 : 0 < 1 + 2 * l := by linarith
    have e1 : c + (l / (1 + l) * (1 - θ 0) + l / (1 + l) * (1 - θ 1)) =
        ((1 + l) * c + l * (2 - (θ 0 + θ 1))) / (1 + l) := by field_simp; ring
    have e2 : (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 =
        ((1 + l) * c + 2 * l) / (1 + 2 * l) := by field_simp
    rw [e1, e2, div_lt_iff₀ h1, div_lt_iff₀ h2]
    constructor <;> intro h <;> linarith
  simp only [secondBestRule, thresholdRule, Set.indicator, Set.mem_ofPred_eq, h]

/-! ### Expected cost and revenue -/

/-- The interim probability `Q_i(z)` of production for the threshold `s`: the probability that the
other type exceeds `s - z`. -/
noncomputable def thresholdProb (s z : ℝ) : ℝ := max 0 (min 1 (1 - s + z))

theorem continuous_thresholdProb (s : ℝ) : Continuous (thresholdProb s) := by
  unfold thresholdProb; fun_prop

/-- The probability that a uniform type exceeds `a`. -/
theorem uniform01_exceeds (a : ℝ) :
    ∫ x, (if a < x then (1 : ℝ) else 0) ∂uniform01.measure = max 0 (min 1 (1 - a)) := by
  rw [uniform01_integral]
  have hm : Monotone fun x : ℝ => if a < x then (1 : ℝ) else 0 := fun x y hxy => by
    by_cases h : a < x
    · simp [h, h.trans_le hxy]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have h1 : ∀ {u v : ℝ}, u ≤ v → a ≤ u →
      ∫ x in u..v, (if a < x then (1 : ℝ) else 0) = v - u := fun {u v} huv hau => by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le huv] at hx
      simp [hau.trans_lt hx.1]
  have h2 : ∀ {u v : ℝ}, u ≤ v → v ≤ a →
      ∫ x in u..v, (if a < x then (1 : ℝ) else 0) = 0 := fun {u v} huv hva => by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le huv] at hx
      simp [(hx.2.trans hva).not_gt]
  rcases le_total a 0 with h | h
  · rw [h1 zero_le_one h, min_eq_left (by linarith), max_eq_right zero_le_one, sub_zero]
  rcases le_total 1 a with h' | h'
  · rw [h2 zero_le_one h', min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) hm.intervalIntegrable
      hm.intervalIntegrable, h2 h le_rfl, h1 h' le_rfl, min_eq_right (by linarith),
      max_eq_right (by linarith), zero_add]

theorem thresholdRule_interim (s : ℝ) (i : Fin 2) (z : ℝ) :
    interimAlloc publicUniform (fun θ (_ : Fin 2) => thresholdRule s θ) i z =
      thresholdProb s z := by
  have e : ∀ y : Fin 2 → ℝ, thresholdRule s (Function.update y i z) =
      (fun x => if s - z < x then (1 : ℝ) else 0) (y (1 - i)) := fun y => by
    rw [thresholdRule_apply]
    fin_cases i
    · simp [sub_lt_iff_lt_add']
    · simp [sub_lt_iff_lt_add]
  simp only [interimAlloc, e]
  have hm : Measurable fun x : ℝ => if s - z < x then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have h := integral_map (μ := prior publicUniform) (measurable_pi_apply (1 - i)).aemeasurable
    (f := fun x : ℝ => if s - z < x then (1 : ℝ) else 0) hm.aestronglyMeasurable
  rw [(measurePreserving_type publicUniform (1 - i)).map_eq] at h
  rw [← h]
  change ∫ x, (if s - z < x then (1 : ℝ) else 0) ∂uniform01.measure = _
  rw [uniform01_exceeds, thresholdProb, sub_sub_eq_add_sub, add_sub_right_comm]

theorem integral_quadratic (a b A B C : ℝ) : ∫ z in a..b, (A + B * z + C * z ^ 2) =
    A * (b - a) + B * (b ^ 2 - a ^ 2) / 2 + C * (b ^ 3 - a ^ 3) / 3 := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => A * x + B * x ^ 2 / 2 + C * x ^ 3 / 3)
      (A + B * x + C * x ^ 2) x := fun x _ => by
    have h1 := ((hasDerivAt_id' x).const_mul A).add
      ((((hasDerivAt_pow 2 x).const_mul B).div_const 2).add
        (((hasDerivAt_pow 3 x).const_mul C).div_const 3))
    convert h1 using 1
    · funext y; simp only [Pi.add_apply]; ring
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x => A + B * x + C * x ^ 2).intervalIntegrable _ _)]
  ring

/-- The integrals behind (3.38)-(3.40), `s ≤ 1`. -/
theorem thresholdProb_integral_low {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (A B : ℝ) :
    ∫ z in (0 : ℝ)..1, (A + B * z) * thresholdProb s z =
      A * (1 - s ^ 2 / 2) + B * (1 / 2 - s ^ 3 / 6) := by
  have hc : Continuous fun z => (A + B * z) * thresholdProb s z :=
    (by fun_prop : Continuous fun z => A + B * z).mul (continuous_thresholdProb s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ z in (0 : ℝ)..s, (A + B * z) * thresholdProb s z =
      ∫ z in (0 : ℝ)..s, (A * (1 - s) + (A + B * (1 - s)) * z + B * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le h0] at hz
    simp only [thresholdProb]
    rw [min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
    ring
  have e2 : ∫ z in s..(1 : ℝ), (A + B * z) * thresholdProb s z =
      ∫ z in s..(1 : ℝ), (A + B * z + 0 * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le h1] at hz
    simp only [thresholdProb]
    rw [min_eq_left (by linarith [hz.1]), max_eq_right zero_le_one]
    ring
  rw [e1, e2, integral_quadratic, integral_quadratic]
  ring

/-- The integrals behind (3.41)-(3.43), `1 ≤ s ≤ 2`. -/
theorem thresholdProb_integral_high {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) (A B : ℝ) :
    ∫ z in (0 : ℝ)..1, (A + B * z) * thresholdProb s z =
      A * (2 - s) ^ 2 / 2 + B * ((2 - s) ^ 2 / 2 - (2 - s) ^ 3 / 6) := by
  have hc : Continuous fun z => (A + B * z) * thresholdProb s z :=
    (by fun_prop : Continuous fun z => A + B * z).mul (continuous_thresholdProb s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ z in (0 : ℝ)..(s - 1), (A + B * z) * thresholdProb s z =
      ∫ z in (0 : ℝ)..(s - 1), (0 + 0 * z + 0 * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    simp only [thresholdProb]
    rw [max_eq_left (min_le_of_right_le (by linarith [hz.2]))]
    ring
  have e2 : ∫ z in (s - 1)..(1 : ℝ), (A + B * z) * thresholdProb s z =
      ∫ z in (s - 1)..(1 : ℝ), (A * (1 - s) + (A + B * (1 - s)) * z + B * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    simp only [thresholdProb]
    rw [min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
    ring
  rw [e1, e2, integral_quadratic, integral_quadratic]
  ring

/-- `E[g(θ_i) q(θ)]` for a function that is linear in the type of agent `i`. -/
theorem thresholdRule_expect (s : ℝ) (i : Fin 2) {g : ℝ → ℝ} (A B : ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = A + B * x) (hgi : Integrable g uniform01.measure) :
    ∫ θ, g (θ i) * thresholdRule s θ ∂prior publicUniform =
      ∫ z in (0 : ℝ)..1, (A + B * z) * thresholdProb s z := by
  have h := ((thresholdRule_facts s).1.isAdmissibleRule.integral_mul_eq_interim (i := i)
    (g := g) hgi).2.2
  refine h.trans ?_
  change ∫ z, g z * interimAlloc publicUniform _ i z ∂uniform01.measure = _
  simp only [thresholdRule_interim]
  rw [uniform01_integral]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le zero_le_one] at hz
  simp only [hg z hz]

theorem thresholdRule_prob (s : ℝ) : ∫ θ, thresholdRule s θ ∂prior publicUniform =
    ∫ z in (0 : ℝ)..1, (1 + 0 * z) * thresholdProb s z := by
  have := uniform01.isProbabilityMeasure
  have h := thresholdRule_expect s 0 (g := fun _ => 1) 1 0 (fun x _ => by ring)
    (integrable_const _)
  simpa using h

/-- **(3.38)** and **(3.41)** (Börgers, pp. 58-59): the expected cost `C(s)`. -/
noncomputable def exampleCost (c s : ℝ) : ℝ :=
  if s ≤ 1 then (1 - s ^ 2 / 2) * c else (2 - s) ^ 2 / 2 * c

/-- **(3.40)** and **(3.43)** (Börgers, p. 59): the expected revenue `R(s)`. -/
noncomputable def exampleRevenue (s : ℝ) : ℝ :=
  if s ≤ 1 then -(2 / 3) * s ^ 3 + s ^ 2 else 1 / 3 - (s - 1) ^ 2 + 2 / 3 * (s - 1) ^ 3

/-- `D(s) = R(s) - C(s)` (Börgers, p. 59). -/
noncomputable def exampleSurplus (c s : ℝ) : ℝ := exampleRevenue s - exampleCost c s

/-- **(3.38)**, **(3.41)** (Börgers, pp. 58-59): the expected cost for the threshold
`s`. -/
theorem equation_3_38 (c : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    ∫ θ, c * thresholdRule s θ ∂prior publicUniform = exampleCost c s := by
  rw [integral_const_mul, thresholdRule_prob, exampleCost]
  split_ifs with h
  · rw [thresholdProb_integral_low h0 h]; ring
  · rw [thresholdProb_integral_high (not_le.1 h).le h2]; ring

/-- **(3.39)**, **(3.42)** (Börgers, p. 59): the expected payment of each agent,
`E[q(θ) (θ_i - (1 - F_i) / f_i)]`, is `-s³/3 + s²/2` for `s ≤ 1` and
`1/6 - (s-1)²/2 + (s-1)³/3` for `s > 1`. -/
theorem equation_3_39 {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) (i : Fin 2) :
    ∫ θ, uniform01.virtualValue (θ i) * thresholdRule s θ ∂prior publicUniform =
      if s ≤ 1 then -(1 / 3) * s ^ 3 + 1 / 2 * s ^ 2
      else 1 / 6 - 1 / 2 * (s - 1) ^ 2 + 1 / 3 * (s - 1) ^ 3 := by
  rw [thresholdRule_expect s i (-1) 2 (fun x hx => by rw [publicUniform_virtual hx]; ring)
    (MWG.MechanismDesign.mss_integrable_virtualValue uniform01)]
  split_ifs with h
  · rw [thresholdProb_integral_low h0 h]; ring
  · rw [thresholdProb_integral_high (not_le.1 h).le h2]; ring

/-- **(3.40)**, **(3.43)** (Börgers, p. 59) and the definition of `D`: the expected budget surplus
of the rule with threshold `s`, if the lowest types have utility zero, is `D(s) = R(s) - C(s)`. -/
theorem equation_3_40 (c : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    ∫ θ, thresholdRule s θ * virtualSurplus publicUniform c θ ∂prior publicUniform =
      exampleSurplus c s := by
  have hg := (thresholdRule_facts s).1
  have h := PublicMechanism.integral_mul_virtualSurplus (c := c)
    (M := ⟨thresholdRule s, fun _ _ => 0⟩) hg
  refine h.trans ?_
  rw [integral_finsetSum _ fun i _ => hg.isAdmissibleRule.integrable_virtualValue_mul i]
  change ∑ i : Fin 2, ∫ θ, uniform01.virtualValue (θ i) * thresholdRule s θ ∂prior publicUniform -
    ∫ θ, c * thresholdRule s θ ∂prior publicUniform = _
  rw [equation_3_38 c h0 h2]
  simp only [equation_3_39 h0 h2, Fin.sum_univ_two, exampleSurplus, exampleRevenue]
  split_ifs <;> ring

/-- Börgers, p. 58: for `0 < c < 2` the threshold in (3.37) is in `(c, 2)` for every `l > 0`. -/
theorem equation_3_37_range {c l : ℝ} (hc2 : c < 2) (hl : 0 < l) :
    (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 ∈ Set.Ioo c 2 := by
  have h : 0 < 1 + 2 * l := by linarith
  have e : (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 =
      ((1 + l) * c + 2 * l) / (1 + 2 * l) := by field_simp
  rw [e]
  exact ⟨(lt_div_iff₀ h).2 (by nlinarith), (div_lt_iff₀ h).2 (by nlinarith)⟩

/-- Börgers, p. 58: in Example 3.3 with `0 < c < 2` the first best rule produces the good with a
probability strictly between zero and one, and no incentive compatible, individually rational and
ex ante budget balanced mechanism has this rule with probability one. -/
theorem example_3_3_first_best {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    ∫ θ, firstBestRule c θ ∂prior publicUniform ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ M : PublicMechanism (Fin 2), M.IsFeasible publicUniform c →
        ¬∀ᵐ θ ∂prior publicUniform, M.q θ = firstBestRule c θ := by
  refine ⟨?_, fun M hM => proposition_3_7_ae (by rw [publicUniform_sums.1]; exact hc)
    (by rw [publicUniform_sums.2]; exact hc2) hM⟩
  have h1 : ∫ θ, firstBestRule c θ ∂prior publicUniform =
      ∫ θ, thresholdRule c θ ∂prior publicUniform := by
    refine integral_congr_ae ?_
    filter_upwards [sum_strictMono_ne (D := publicUniform) (w := fun _ x => x)
      (fun _ => measurable_id) (fun _ _ _ _ _ h => h) c] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [firstBestRule_of_lt h, thresholdRule, Set.indicator_of_notMem]
      exact not_lt.2 h.le
    · rw [firstBestRule_of_le h.le, thresholdRule, Set.indicator_of_mem]
      · rfl
      · exact h
  rw [h1, thresholdRule_prob]
  rcases le_total c 1 with h | h
  · rw [thresholdProb_integral_low hc.le h]
    constructor <;> nlinarith
  · rw [thresholdProb_integral_high h hc2.le]
    constructor <;> nlinarith

/-! ### The equation `D(s) = 0` -/

/-- **(3.44)** (Börgers, p. 59): `D'(s) = s (2 (1 - s) + c) > 0` for `0 < s < 1`, `c > 0`. -/
theorem equation_3_44 {c s : ℝ} (hc : 0 < c) (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt (exampleSurplus c) (s * (2 * (1 - s) + c)) s ∧ 0 < s * (2 * (1 - s) + c) := by
  refine ⟨?_, mul_pos h0 (by linarith)⟩
  have h2 : HasDerivAt (fun s => -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c)
      (s * (2 * (1 - s) + c)) s := by
    have h3 := (((hasDerivAt_pow 3 s).const_mul (-(2 / 3))).add (hasDerivAt_pow 2 s)).sub
      ((((hasDerivAt_pow 2 s).div_const 2).const_sub 1).mul_const c)
    convert h3 using 1
    norm_num; ring
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h1] with x hx
  simp [exampleSurplus, exampleRevenue, exampleCost, (Set.mem_Iio.1 hx).le]

/-- **(3.45)**, **(3.46)** (Börgers, pp. 59-60): `D'(s) = (2 - s) (c - 2 (s - 1))` for `1 < s < 2`,
which is positive iff `s < 1 + c/2`. -/
theorem equation_3_45 (c : ℝ) {s : ℝ} (h1 : 1 < s) (h2 : s < 2) :
    HasDerivAt (exampleSurplus c) ((2 - s) * (c - 2 * (s - 1))) s ∧
      (0 < (2 - s) * (c - 2 * (s - 1)) ↔ s < 1 + c / 2) := by
  constructor
  · have h0 : HasDerivAt (fun s : ℝ => s - 1) 1 s := (hasDerivAt_id' s).sub_const 1
    have h0' : HasDerivAt (fun s : ℝ => 2 - s) (-1) s := (hasDerivAt_id' s).const_sub 2
    have h3 : HasDerivAt
        (fun s => 1 / 3 - (s - 1) ^ 2 + 2 / 3 * (s - 1) ^ 3 - (2 - s) ^ 2 / 2 * c)
        ((2 - s) * (c - 2 * (s - 1))) s := by
      have h4 := (((h0.fun_pow 2).const_sub (1 / 3)).add ((h0.fun_pow 3).const_mul (2 / 3))).sub
        (((h0'.fun_pow 2).div_const 2).mul_const c)
      convert h4 using 1
      norm_num; ring
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with x hx
    simp [exampleSurplus, exampleRevenue, exampleCost, not_le.2 (Set.mem_Ioi.1 hx)]
  · rw [mul_pos_iff_of_pos_left (by linarith)]
    constructor <;> intro h <;> linarith

/-- For `s ≥ 1`, `D(s) = (2 - s)² (1 - (2/3) (2 - s) - c/2)`. -/
theorem exampleSurplus_high (c : ℝ) {s : ℝ} (h1 : 1 ≤ s) :
    exampleSurplus c s = (2 - s) ^ 2 * (1 - 2 / 3 * (2 - s) - c / 2) := by
  rcases h1.eq_or_lt with rfl | h
  · simp only [exampleSurplus, exampleRevenue, exampleCost, le_refl, ↓reduceIte]; ring
  · simp only [exampleSurplus, exampleRevenue, exampleCost, not_le.2 h, ↓reduceIte]; ring

theorem exampleSurplus_low (c : ℝ) {s : ℝ} (h1 : s ≤ 1) :
    exampleSurplus c s = -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c := by
  simp only [exampleSurplus, exampleRevenue, exampleCost, h1, ↓reduceIte]

/-- **(3.47)**, **(3.48)** (Börgers, p. 60): `D(0) = -c` and `D(2) = 0`. -/
theorem equation_3_47 (c : ℝ) : exampleSurplus c 0 = -c ∧ exampleSurplus c 2 = 0 := by
  constructor
  · rw [exampleSurplus_low c zero_le_one]; ring
  · rw [exampleSurplus_high c (by norm_num)]; ring

/-- **(3.49)** (Börgers, p. 60): the value of `D` at `1 + c/2`. It is `(1 - c/2)³ / 3`, which is
positive for `c < 2`. -/
theorem equation_3_49 {c : ℝ} (hc : 0 ≤ c) :
    exampleSurplus c (1 + c / 2) =
        1 / 3 - 1 / 2 * c + (c / 2) ^ 2 - 1 / 3 * (c / 2) ^ 3 ∧
      exampleSurplus c (1 + c / 2) = (1 - c / 2) ^ 3 / 3 ∧
      (c < 2 → 0 < exampleSurplus c (1 + c / 2)) := by
  have h := exampleSurplus_high c (s := 1 + c / 2) (by linarith)
  refine ⟨by rw [h]; ring, by rw [h]; ring, fun h2 => ?_⟩
  have e : exampleSurplus c (1 + c / 2) = (1 - c / 2) ^ 3 / 3 := by rw [h]; ring
  rw [e]
  have : 0 < 1 - c / 2 := by linarith
  positivity

/-- **(3.50), corrected** (Börgers, p. 60): the derivative of the expression (3.49) with respect to
`c` is `-1/2 + c/2 - (c/2)²/2 = -(1 - c/2)²/2`, which is negative for `c < 2`. -/
theorem equation_3_50 (c : ℝ) :
    HasDerivAt (fun c : ℝ => 1 / 3 - 1 / 2 * c + (c / 2) ^ 2 - 1 / 3 * (c / 2) ^ 3)
        (-(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2) c ∧
      -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 = -(1 / 2) * (1 - c / 2) ^ 2 ∧
      (c < 2 → -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 < 0) := by
  have e : -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 = -(1 / 2) * (1 - c / 2) ^ 2 := by ring
  refine ⟨?_, e, fun h => ?_⟩
  · have h0 : HasDerivAt (fun c : ℝ => c / 2) (1 / 2) c := (hasDerivAt_id' c).div_const 2
    have h1 := ((((hasDerivAt_id' c).const_mul (1 / 2)).const_sub (1 / 3)).add
      (h0.fun_pow 2)).sub ((h0.fun_pow 3).const_mul (1 / 3))
    convert h1 using 1
    norm_num; ring
  · rw [e]
    have : 0 < 1 - c / 2 := by linarith
    nlinarith [pow_pos this 2]

/-- **(3.50) is wrong as printed** (Börgers, p. 60): the derivative is not
`(c/2) (1 - c/2) - 1/2`, and it is not at most `-1/4`; both fail at `c = 1`, where the derivative
is `-1/8`. -/
theorem equation_3_50_printed_false :
    ¬(∀ c : ℝ, 0 < c → c < 2 →
      -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 = c / 2 * (1 - c / 2) - 1 / 2) ∧
    ¬∀ c : ℝ, 0 < c → c < 2 → -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 ≤ -(1 / 4) := by
  constructor
  · intro h; have := h 1 (by norm_num) (by norm_num); norm_num at this
  · intro h; have := h 1 (by norm_num) (by norm_num); norm_num at this

/-- **(3.51)** (Börgers, p. 60): `D(1) = 1/3 - c/2`, which is positive iff `c < 2/3`. -/
theorem equation_3_51 (c : ℝ) :
    exampleSurplus c 1 = 1 / 3 - 1 / 2 * c ∧ (0 < exampleSurplus c 1 ↔ c < 2 / 3) := by
  have h : exampleSurplus c 1 = 1 / 3 - 1 / 2 * c := by
    rw [exampleSurplus_low c le_rfl]; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h <;> linarith

/-- The threshold of Proposition 3.10 (Börgers, p. 61): (i) for `c < 2/3` the solution in `[0, 1]`
of `-(2/3) s³ + s² - (1 - s²/2) c = 0`, (ii) for `c ≥ 2/3` the number `1/2 + (3/4) c`. -/
def IsUtilitarianThreshold (c s : ℝ) : Prop :=
  (c < 2 / 3 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
    -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c = 0) ∨ (2 / 3 ≤ c ∧ s = 1 / 2 + 3 / 4 * c)

/-- `D` is strictly increasing on `[0, 1]`. -/
theorem exampleSurplus_strictMono {c : ℝ} (hc : 0 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : -(2 / 3) * a ^ 3 + a ^ 2 - (1 - a ^ 2 / 2) * c <
      -(2 / 3) * b ^ 3 + b ^ 2 - (1 - b ^ 2 / 2) * c := by
  have e : (-(2 / 3) * b ^ 3 + b ^ 2 - (1 - b ^ 2 / 2) * c) -
      (-(2 / 3) * a ^ 3 + a ^ 2 - (1 - a ^ 2 / 2) * c) =
      (b - a) * ((a + b) - 2 / 3 * (a ^ 2 + a * b + b ^ 2) + c / 2 * (a + b)) := by ring
  have h1 : 0 < b := by linarith
  have h2 : a ^ 2 ≤ a := by nlinarith
  have h3 : b ^ 2 ≤ b := by nlinarith
  have h4 : a * b ≤ a := by nlinarith
  have h5 : 0 ≤ c / 2 * (a + b) := by positivity
  have h6 : 0 < (a + b) - 2 / 3 * (a ^ 2 + a * b + b ^ 2) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; nlinarith
    · have h7 : a * b < b := by nlinarith
      nlinarith
  have := mul_pos (sub_pos.2 hab) (show 0 < (a + b) - 2 / 3 * (a ^ 2 + a * b + b ^ 2) +
    c / 2 * (a + b) by linarith)
  linarith

/-- For `0 ≤ c` exactly one number satisfies the condition of Proposition 3.10; in particular the
solution in (i) is unique in `[0, 1]`. -/
theorem utilitarianThreshold_unique {c : ℝ} (hc : 0 ≤ c) : ∃! s, IsUtilitarianThreshold c s := by
  rcases lt_or_ge c (2 / 3) with h | h
  · have hcont : ContinuousOn (fun s : ℝ => -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c)
        (Set.Icc 0 1) := by fun_prop
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc zero_le_one hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; exact hc, by norm_num; linarith⟩)
    refine ⟨s, Or.inl ⟨h, hs, h0⟩, ?_⟩
    rintro s' (⟨-, hs', h0'⟩ | ⟨h', -⟩)
    · have h0 : -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c = 0 := h0
      rcases lt_trichotomy s' s with h1 | h1 | h1
      · have := exampleSurplus_strictMono hc hs'.1 h1 hs.2; linarith
      · exact h1
      · have := exampleSurplus_strictMono hc hs.1 h1 hs'.2; linarith
    · linarith
  · refine ⟨1 / 2 + 3 / 4 * c, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro s' (⟨h', -⟩ | ⟨-, h'⟩)
    · linarith
    · exact h'

/-- For `0 < c < 2` the threshold of Proposition 3.10 is larger than the first best threshold `c`
and smaller than `1 + c/2`, and `D(s) = 0`. -/
theorem utilitarianThreshold_mem {c s : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs : IsUtilitarianThreshold c s) :
    c < s ∧ s < 1 + c / 2 ∧ exampleSurplus c s = 0 := by
  rcases hs with ⟨h, h1, h2⟩ | ⟨h, h1⟩
  · refine ⟨?_, by linarith [h1.2], by rw [exampleSurplus_low c h1.2]; exact h2⟩
    by_contra! h3
    have h4 : -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c ≤
        -(2 / 3) * c ^ 3 + c ^ 2 - (1 - c ^ 2 / 2) * c := by
      rcases h3.eq_or_lt with h5 | h5
      · rw [h5]
      · exact (exampleSurplus_strictMono hc.le h1.1 h5 (by linarith)).le
    have h5 : -(2 / 3) * c ^ 3 + c ^ 2 - (1 - c ^ 2 / 2) * c = c * (c - c ^ 2 / 6 - 1) := by ring
    have h6 : c * (c - c ^ 2 / 6 - 1) < 0 := mul_neg_of_pos_of_neg hc (by nlinarith)
    linarith
  · subst h1
    refine ⟨by linarith, by linarith, ?_⟩
    rw [exampleSurplus_high c (by linarith)]
    ring

/-- Börgers, p. 60: for `0 < c < 2` the equation `D(s) = 0` has exactly two solutions in `(0, 2]`:
the threshold of Proposition 3.10, which is in `(0, 1 + c/2)`, and `s = 2`. The first solution is
smaller than `1` iff `c < 2/3` (p. 61). -/
theorem example_3_3_two_solutions {c s₀ : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs₀ : IsUtilitarianThreshold c s₀) :
    (∀ s, 0 < s → s ≤ 2 → (exampleSurplus c s = 0 ↔ s = s₀ ∨ s = 2)) ∧
      s₀ ∈ Set.Ioo 0 (1 + c / 2) ∧ (s₀ < 1 ↔ c < 2 / 3) := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs₀
  have huniq : ∀ {a b : ℝ}, IsUtilitarianThreshold c a → IsUtilitarianThreshold c b → a = b :=
    fun ha hb => (utilitarianThreshold_unique hc.le).unique ha hb
  refine ⟨fun s hs hs2 => ⟨fun h => ?_, ?_⟩, ⟨hc.trans h1, h2⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases le_total s 1 with h4 | h4
    · rcases lt_or_ge c (2 / 3) with h5 | h5
      · exact Or.inl (huniq (Or.inl ⟨h5, ⟨hs.le, h4⟩, by rwa [exampleSurplus_low c h4] at h⟩) hs₀)
      · have h6 : s = 1 := by
          by_contra hne
          have := exampleSurplus_strictMono hc.le hs.le (lt_of_le_of_ne h4 hne) le_rfl
          rw [exampleSurplus_low c h4] at h
          linarith
        rw [h6, (equation_3_51 c).1] at h
        exact Or.inl (huniq (Or.inr ⟨h5, by linarith⟩) hs₀)
    · rw [exampleSurplus_high c h4] at h
      rcases mul_eq_zero.1 h with h5 | h5
      · exact Or.inr (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5])
      · rcases lt_or_ge c (2 / 3) with h6 | h6
        · linarith
        · exact Or.inl (huniq (Or.inr ⟨h6, by linarith⟩) hs₀)
  · rintro (h | h)
    · rw [h, h3]
    · rw [h, (equation_3_47 c).2]
  · by_contra! h4
    rcases hs₀ with ⟨h5, -⟩ | ⟨-, h5⟩ <;> linarith
  · rcases hs₀ with ⟨-, h5, h6⟩ | ⟨h5, -⟩
    · refine lt_of_le_of_ne h5.2 fun h7 => ?_
      rw [h7] at h6
      linarith
    · linarith

/-! ### Propositions 3.10 and 3.11 -/

/-- The multiplier for the threshold `s ∈ (c, 1 + c/2)` is `(s - c) / (2 + c - 2 s)`. -/
theorem secondBestRule_threshold {c s : ℝ} (h1 : c < s) (h2 : s < 1 + c / 2) :
    0 < (s - c) / (2 + c - 2 * s) ∧ ∀ θ, IsProfile publicUniform θ →
      secondBestRule publicUniform c ((s - c) / (2 + c - 2 * s)) θ = thresholdRule s θ := by
  have h3 : 0 < 2 + c - 2 * s := by linarith
  have hl : 0 < (s - c) / (2 + c - 2 * s) := div_pos (by linarith) h3
  refine ⟨hl, fun θ hθ => ?_⟩
  rw [equation_3_37 c hl.le hθ]
  congr 1
  have h4 : 0 < 2 - c := by linarith
  have e1 : 1 + 2 * ((s - c) / (2 + c - 2 * s)) = (2 - c) / (2 + c - 2 * s) := by
    field_simp; ring
  have e2 : 1 + (s - c) / (2 + c - 2 * s) = (2 - s) / (2 + c - 2 * s) := by
    rw [eq_div_iff h3.ne', add_mul, div_mul_cancel₀ _ h3.ne']; ring
  rw [e1, e2, div_div_div_cancel_right₀ h3.ne', div_div_div_cancel_right₀ h3.ne']
  field_simp
  ring

/-- **Proposition 3.10** (Börgers, p. 61). Let `0 < c < 2`, and let `s` be the solution in `[0, 1]`
of `-(2/3) s³ + s² - (1 - s²/2) c = 0` if `c < 2/3`, and `s = 1/2 + (3/4) c` if `c ≥ 2/3`. A
mechanism maximises expected welfare among the incentive compatible, individually rational and
ex ante budget balanced mechanisms iff, with probability one, the good is produced exactly if
`θ_1 + θ_2 > s`, every `Q_i` is increasing, and `T_i(θ_i) = θ_i Q_i(θ_i) - ∫_0^{θ_i} Q_i`. -/
theorem proposition_3_10 {c s : ℝ} (hc : 0 < c) (hc2 : c < 2) (hs : IsUtilitarianThreshold c s)
    {M : PublicMechanism (Fin 2)} (hg : IsDecisionRule publicUniform M.q)
    (hA : M.toDirect.IsAdmissible publicUniform) :
    IsSecondBest publicUniform c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q publicUniform i) (Set.Icc 0 1)) ∧
      (∀ᵐ θ ∂prior publicUniform, M.q θ = if s < θ 0 + θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, M.toDirect.T publicUniform i x =
        x * M.toDirect.Q publicUniform i x -
          ∫ z in (0 : ℝ)..x, M.toDirect.Q publicUniform i z := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs
  obtain ⟨hl, h4⟩ := secondBestRule_threshold h1 h2
  have h4' : ∀ᵐ θ ∂prior publicUniform,
      secondBestRule publicUniform c ((s - c) / (2 + c - 2 * s)) θ = thresholdRule s θ :=
    (ae_isProfile publicUniform).mono h4
  have hbind : ∫ θ, secondBestRule publicUniform c ((s - c) / (2 + c - 2 * s)) θ *
      virtualSurplus publicUniform c θ ∂prior publicUniform = 0 := by
    rw [← h3, ← equation_3_40 c (by linarith) (by linarith : s ≤ 2)]
    refine integral_congr_ae ?_
    filter_upwards [h4'] with θ hθ
    rw [hθ]
  refine (isSecondBest_iff publicUniform_regular hl hbind hg hA).trans
    (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  constructor
  · intro h
    filter_upwards [h, h4'] with θ h5 h6
    rw [h5, h6, thresholdRule_apply]
  · intro h
    filter_upwards [h, h4'] with θ h5 h6
    rw [h5, h6, thresholdRule_apply]

/-- The existence part of Proposition 3.10: "the utilitarian mechanism designer will choose" a
mechanism with this rule, and she can balance the budget at every type vector. -/
theorem proposition_3_10_exists {c s : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs : IsUtilitarianThreshold c s) : ∃ M : PublicMechanism (Fin 2), M.q = thresholdRule s ∧
      IsSecondBest publicUniform c M ∧ ∀ θ, ∑ i, M.t θ i = c * M.q θ := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs
  have h0 : ∑ _i : Fin 2, (0 : ℝ) = ∫ θ, thresholdRule s θ *
      virtualSurplus publicUniform c θ ∂prior publicUniform := by
    rw [equation_3_40 c (by linarith) (by linarith), h3]; simp
  obtain ⟨M, h4, h5, h6, -, h7, h8⟩ := exists_balanced_mechanism (thresholdRule_facts s).1
    (thresholdRule_monotone s) h0
  refine ⟨M, h4, (proposition_3_10 hc hc2 hs (h4 ▸ (thresholdRule_facts s).1) h5).2
    ⟨fun i => DirectMechanism.lemma_3_1 h6 i, Eventually.of_forall fun θ => ?_,
      (isIC_and_lowest_zero_iff.1 ⟨h6, h7⟩).2⟩, fun θ => by rw [h8, h4]⟩
  rw [h4, thresholdRule_apply]

theorem profitRule_publicUniform (c : ℝ) {θ : Fin 2 → ℝ} (hθ : IsProfile publicUniform θ) :
    profitRule publicUniform c θ = if 1 + c / 2 < θ 0 + θ 1 then 1 else 0 := by
  rw [profitRule_eq_sumRule]
  have e : ∑ i, (publicUniform i).virtualValue (θ i) = 2 * (θ 0 + θ 1) - 2 := by
    rw [Fin.sum_univ_two]
    change uniform01.virtualValue (θ 0) + uniform01.virtualValue (θ 1) = _
    rw [publicUniform_virtual (hθ 0), publicUniform_virtual (hθ 1)]; ring
  simp only [Set.indicator, Set.mem_ofPred_eq, e, Pi.one_apply]
  congr 1
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Proposition 3.11** (Börgers, p. 62). A mechanism maximises expected profit among the incentive
compatible and individually rational mechanisms iff, with probability one, the good is produced
exactly if `θ_1 + θ_2 > 1 + c/2`, every `Q_i` is increasing, and the payments are determined as in
Proposition 3.9. The cost may be any number. -/
theorem proposition_3_11 (c : ℝ) {M : PublicMechanism (Fin 2)}
    (hg : IsDecisionRule publicUniform M.q) (hA : M.toDirect.IsAdmissible publicUniform) :
    IsProfitMaximizing publicUniform c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q publicUniform i) (Set.Icc 0 1)) ∧
      (∀ᵐ θ ∂prior publicUniform, M.q θ = if 1 + c / 2 < θ 0 + θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, M.toDirect.T publicUniform i x =
        x * M.toDirect.Q publicUniform i x -
          ∫ z in (0 : ℝ)..x, M.toDirect.Q publicUniform i z := by
  refine (proposition_3_9 publicUniform_regular hg hA).trans
    (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  constructor
  · intro h
    filter_upwards [h, ae_isProfile publicUniform] with θ h5 h6
    rw [h5, profitRule_publicUniform c h6]
  · intro h
    filter_upwards [h, ae_isProfile publicUniform] with θ h5 h6
    rw [h5, profitRule_publicUniform c h6]

/-- The existence part of Proposition 3.11. -/
theorem proposition_3_11_exists (c : ℝ) : ∃ M : PublicMechanism (Fin 2),
    IsProfitMaximizing publicUniform c M ∧
      ∀ θ, IsProfile publicUniform θ → M.q θ = if 1 + c / 2 < θ 0 + θ 1 then 1 else 0 := by
  obtain ⟨M, h1, -, h2, -⟩ := proposition_3_9_exists publicUniform_regular c
  exact ⟨M, h2, fun θ hθ => by rw [h1, profitRule_publicUniform c hθ]⟩

/-- **Figure 3.2** (Börgers, pp. 61-63). For `0 < c < 2` the first best threshold `c`, the second
best threshold `s` and the profit maximising threshold `1 + c/2` satisfy `c < s < 1 + c/2`. The
inefficiency of the second best is small near `c = 0`, because `s² ≤ 3 c`, and near `c = 2`, where
`s - c = (2 - c)/4`. At `c = 0` the thresholds are `0`, `0` and `1`, at `c = 2` all are `2`. -/
theorem figure_3_2 :
    (∀ c s, 0 < c → c < 2 → IsUtilitarianThreshold c s →
      c < s ∧ s < 1 + c / 2 ∧ (c < 2 / 3 → s ^ 2 ≤ 3 * c) ∧ (2 / 3 ≤ c → s - c = (2 - c) / 4)) ∧
    (∀ s, IsUtilitarianThreshold 0 s ↔ s = 0) ∧ (∀ s, IsUtilitarianThreshold 2 s ↔ s = 2) ∧
    (1 : ℝ) + 0 / 2 = 1 ∧ (1 : ℝ) + 2 / 2 = 2 := by
  refine ⟨fun c s hc hc2 hs => ?_, fun s => ?_, fun s => ?_, by norm_num, by norm_num⟩
  · obtain ⟨h1, h2, -⟩ := utilitarianThreshold_mem hc hc2 hs
    refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
    · rcases hs with ⟨-, h3, h4⟩ | ⟨h3, -⟩
      · have h5 : 0 ≤ s ^ 2 * (1 - s) := mul_nonneg (sq_nonneg s) (by linarith [h3.2])
        have h6 : 0 ≤ s ^ 2 * c := mul_nonneg (sq_nonneg s) hc.le
        nlinarith
      · linarith
    · rcases hs with ⟨h3, -⟩ | ⟨-, h3⟩ <;> linarith
  · have h0 : IsUtilitarianThreshold 0 0 := Or.inl ⟨by norm_num, by norm_num, by norm_num⟩
    exact ⟨fun h => (utilitarianThreshold_unique le_rfl).unique h h0, fun h => h ▸ h0⟩
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · norm_num at h
      · rw [h]; norm_num
    · rintro rfl
      exact Or.inr ⟨by norm_num, by norm_num⟩

/-- **Figure 3.2, limits**: along costs `c → 0`, or `c → 2`, in `(0, 2)` the difference between the
second best and the first best threshold tends to zero. -/
theorem figure_3_2_limits {s : ℝ → ℝ}
    (hs : ∀ c ∈ Set.Ioo (0 : ℝ) 2, IsUtilitarianThreshold c (s c)) :
    Tendsto (fun c => s c - c) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun c => s c - c) (𝓝[<] 2) (𝓝 0) := by
  constructor
  · have h1 : Tendsto (fun c : ℝ => √(3 * c)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun c : ℝ => √(3 * c) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with c hc
      linarith [(figure_3_2.1 c _ hc.1 hc.2 (hs c hc)).1]
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / 3 by norm_num)] with c hc
      have h2 := figure_3_2.1 c _ hc.1 (by linarith [hc.2]) (hs c ⟨hc.1, by linarith [hc.2]⟩)
      have h3 := Real.le_sqrt_of_sq_le (h2.2.2.1 hc.2)
      linarith [hc.1]
  · have h1 : Tendsto (fun c : ℝ => (2 - c) / 4) (𝓝[<] 2) (𝓝 0) := by
      have : Continuous fun c : ℝ => (2 - c) / 4 := by fun_prop
      have h := (this.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Iio 2))
      simpa using h
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 2 by norm_num)] with c hc
    have h2 := figure_3_2.1 c _ (by linarith [hc.1]) hc.2 (hs c ⟨by linarith [hc.1], hc.2⟩)
    exact (h2.2.2.2 hc.1.le).symm

/-! ### The printed Kuhn-Tucker conditions -/

/-- **(3.31), (3.32) are wrong as printed** (Börgers, p. 55). In Example 3.3 with `c = 1` the rule
(3.34) for `λ = 1`, with threshold `4/3`, maximises the Lagrange function (3.31), satisfies (3.30)
with strict inequality, and satisfies "`λ = 0` only if (3.32)"; but it does not maximise (3.26)
subject to (3.30). -/
theorem claim_3_3_kkt_printed_false : ∃ g : (Fin 2 → ℝ) → ℝ, ∃ l : ℝ,
    IsDecisionRule publicUniform g ∧ 0 ≤ l ∧
    (∀ g', IsUnitRule (prior publicUniform) g' →
      ∫ θ, g' θ * socialSurplus 1 θ ∂prior publicUniform +
          l * ∫ θ, g' θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform ≤
        ∫ θ, g θ * socialSurplus 1 θ ∂prior publicUniform +
          l * ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform) ∧
    (l = 0 → 0 < ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform) ∧
    0 < ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform ∧
    ¬IsConstrainedMax (prior publicUniform) (socialSurplus 1) (virtualSurplus publicUniform 1)
      g := by
  set g := secondBestRule publicUniform 1 1
  have hg := (secondBestRule_isDecisionRule publicUniform 1 1).1
  have hpos : 0 < ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform := by
    have h1 : ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform =
        exampleSurplus 1 (4 / 3) := by
      rw [← equation_3_40 1 (by norm_num) (by norm_num)]
      refine integral_congr_ae ?_
      filter_upwards [ae_isProfile publicUniform] with θ hθ
      have h2 := equation_3_37 1 (l := 1) zero_le_one hθ
      have h3 : (1 + 1 : ℝ) / (1 + 2 * 1) * 1 + 1 / (1 + 2 * 1) * 2 = 4 / 3 := by norm_num
      rw [h3] at h2
      rw [← h2]
    rw [h1, exampleSurplus_high 1 (by norm_num)]
    norm_num
  refine ⟨g, 1, hg, zero_le_one, fun g' hg' => ?_, fun h => absurd h one_ne_zero, hpos,
    fun h => ?_⟩
  · have := (lagrangeRule_max (measurable_socialSurplus 1)
      (measurable_virtualSurplus publicUniform 1) (integrable_socialSurplus publicUniform 1)
      (integrable_virtualSurplus publicUniform 1) 1 hg').1
    rwa [← secondBestRule_eq publicUniform 1 zero_le_one] at this
  · obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier (D := publicUniform) (c := 1)
      (by rw [publicUniform_sums.1]; norm_num) (by rw [publicUniform_sums.2]; norm_num)
      publicUniform_regular
    have hr := (secondBestRule_isDecisionRule publicUniform 1 l).1.isUnitRule
    have h1 := h.2.2 _ hr hbind.ge
    rw [secondBestRule_eq publicUniform 1 hl.le] at h1 hbind
    obtain ⟨h2, h3⟩ := lagrangeRule_optimal (measurable_socialSurplus 1)
      (measurable_virtualSurplus publicUniform 1) (integrable_socialSurplus publicUniform 1)
      (integrable_virtualSurplus publicUniform 1) hl hbind h.1 h.2.1
    refine hpos.ne' ?_
    rw [← hbind]
    refine integral_congr_ae ?_
    filter_upwards [h3 (le_antisymm h2 h1), lagrange_ne publicUniform_regular 1 hl.le]
      with θ h4 h5
    rw [h4 h5]

end Borgers.BayesianExamples
