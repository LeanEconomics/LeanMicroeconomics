/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicExample

/-!
# Payments and indirect mechanisms for the public good example

Börgers, *An Introduction to the Theory of Mechanism Design*, the public goods parts of Problems (c)
and (d) of Section 3.6 (p. 75). The environment is that of Example 3.3: two agents with types
uniform on `[0, 1]`, and the cost `0 < c < 2`.

* `problem_3_c_public`: for every cost, explicit payments that add up to the cost at every type
  vector and make the rule of Proposition 3.10 second best:
  `t_i(θ) = c q(θ)/2 + a(θ_i) - a(θ_j)` with `a = T - c Q/2`.
* `problem_3_c_public_high`: for `c ≥ 2/3` there are simpler ones: if the good is produced, agent
  `i` pays `c/2 + (θ_i - θ_j)/3`; otherwise nobody pays anything.
* `problem_3_d_public_welfare`: for `c ≥ 2/3` the second best is an equilibrium outcome of a simple
  game, the contribution game. Both agents announce a contribution, the good is produced if the
  contributions exceed the cost, and the excess is returned in equal parts. In equilibrium type
  `θ_i` announces `(2/3) θ_i + c/4 - 1/6`.
* `problem_3_d_public_profit`: for every `c` the profit maximum is an equilibrium outcome of the
  subscription game. Both agents pledge an amount; the pledges are collected, and the good is
  produced, only if their sum exceeds the target `1/2 + (3/4) c`. In equilibrium type `θ_i` pledges
  `θ_i/2 + c/4`.

For `c < 2/3` the equilibrium strategies of the contribution game found here do not apply, and no
simple game for the second best is given.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 uniform01_integral)

/-! ### Integrals over the other agent's type -/

/-- The expectation of a function of one agent's type in the example. -/
theorem publicUniform_expect (j : Fin 2) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ y, F (y j) ∂prior publicUniform = ∫ x in (0 : ℝ)..1, F x := by
  have h := integral_map (μ := prior publicUniform) (measurable_pi_apply j).aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [(measurePreserving_type publicUniform j).map_eq] at h
  rw [← h, ← uniform01_integral]
  rfl

theorem update_other (y : Fin 2 → ℝ) (i : Fin 2) (z : ℝ) :
    Function.update y i z (1 - i) = y (1 - i) := by
  refine Function.update_of_ne ?_ _ _
  fin_cases i <;> decide

theorem sum_eq_own_other (θ : Fin 2 → ℝ) (i : Fin 2) : θ 0 + θ 1 = θ i + θ (1 - i) := by
  fin_cases i
  · rfl
  · exact add_comm _ _

/-- The integral over `[0, 1]` of a linear function that is cut off below `a`. -/
theorem integral_cut (a A B : ℝ) :
    (1 ≤ a → ∫ x in (0 : ℝ)..1, (if a < x then A + B * x else 0) = 0) ∧
    (0 ≤ a → a ≤ 1 → ∫ x in (0 : ℝ)..1, (if a < x then A + B * x else 0) =
      A * (1 - a) + B * (1 - a ^ 2) / 2) ∧
    (a ≤ 0 → ∫ x in (0 : ℝ)..1, (if a < x then A + B * x else 0) = A + B / 2) := by
  have h1 : ∀ {u v : ℝ}, u ≤ v → a ≤ u → Set.EqOn
      (fun x => if a < x then A + B * x else 0) (fun x => A + B * x + 0 * x ^ 2)
      (Set.uIoc u v) := fun {u v} huv hau x hx => by
    rw [Set.uIoc_of_le huv] at hx
    simp [hau.trans_lt hx.1]
  have h2 : ∀ {u v : ℝ}, u ≤ v → v ≤ a → Set.EqOn
      (fun x => if a < x then A + B * x else 0) (fun x => 0 + 0 * x + 0 * x ^ 2)
      (Set.uIoc u v) := fun {u v} huv hva x hx => by
    rw [Set.uIoc_of_le huv] at hx
    simp [(hx.2.trans hva).not_gt]
  have e1 : ∀ {u v : ℝ}, u ≤ v → a ≤ u → ∫ x in u..v, (if a < x then A + B * x else 0) =
      A * (v - u) + B * (v ^ 2 - u ^ 2) / 2 := fun {u v} huv hau => by
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => h1 huv hau hx),
      integral_quadratic]
    ring
  have e2 : ∀ {u v : ℝ}, u ≤ v → v ≤ a → ∫ x in u..v, (if a < x then A + B * x else 0) = 0 :=
    fun {u v} huv hva => by
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => h2 huv hva hx),
        integral_quadratic]
      ring
  have hc : Continuous fun x : ℝ => A + B * x + 0 * x ^ 2 := by fun_prop
  have hc' : Continuous fun x : ℝ => (0 : ℝ) + 0 * x + 0 * x ^ 2 := by fun_prop
  refine ⟨fun h => e2 zero_le_one h, fun h h' => ?_, fun h => ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
      ((hc'.intervalIntegrable _ _).congr fun x hx => (h2 h le_rfl hx).symm)
      ((hc.intervalIntegrable _ _).congr fun x hx => (h1 h' le_rfl hx).symm), e2 h le_rfl,
      e1 h' le_rfl]
    ring
  · rw [e1 zero_le_one h]; ring

/-- The interim payments `T(x) = x Q(x) - ∫_0^x Q` for the threshold `s`: `min(x, s)² / 2` if
`s ≤ 1`, and `(x² - (s - 1)²) / 2` for `x ≥ s - 1`, zero below, if `s > 1`. -/
noncomputable def thresholdPayment (s x : ℝ) : ℝ :=
  if s ≤ 1 then min x s ^ 2 / 2 else if x ≤ s - 1 then 0 else (x ^ 2 - (s - 1) ^ 2) / 2

theorem thresholdPayment_eq {s x : ℝ} (h0 : 0 ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * thresholdProb s x - ∫ z in (0 : ℝ)..x, thresholdProb s z = thresholdPayment s x := by
  have hc := continuous_thresholdProb s
  have low : ∀ {u v : ℝ}, u ≤ v → s - 1 ≤ u → v ≤ s → ∫ z in u..v, thresholdProb s z =
      (1 - s) * (v - u) + (v ^ 2 - u ^ 2) / 2 := fun {u v} huv hu hv => by
    rw [intervalIntegral.integral_congr (g := fun z => (1 - s) + 1 * z + 0 * z ^ 2),
      integral_quadratic]
    · ring
    · intro z hz
      rw [Set.uIcc_of_le huv] at hz
      simp only [thresholdProb]
      rw [min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
      ring
  have one : ∀ {u v : ℝ}, u ≤ v → s ≤ u → ∫ z in u..v, thresholdProb s z = v - u :=
    fun {u v} huv hu => by
      rw [intervalIntegral.integral_congr (g := fun z => 1 + 0 * z + 0 * z ^ 2),
        integral_quadratic]
      · ring
      · intro z hz
        rw [Set.uIcc_of_le huv] at hz
        simp only [thresholdProb]
        rw [min_eq_left (by linarith [hz.1]), max_eq_right zero_le_one]
        ring
  have zero : ∀ {u v : ℝ}, u ≤ v → v ≤ s - 1 → ∫ z in u..v, thresholdProb s z = 0 :=
    fun {u v} huv hv => by
      rw [intervalIntegral.integral_congr (g := fun z => 0 + 0 * z + 0 * z ^ 2),
        integral_quadratic]
      · ring
      · intro z hz
        rw [Set.uIcc_of_le huv] at hz
        simp only [thresholdProb]
        rw [max_eq_left (min_le_of_right_le (by linarith [hz.2]))]
        ring
  obtain ⟨hx0, hx1⟩ := hx
  rw [thresholdPayment]
  split_ifs with h1 h2
  · rcases le_total x s with h | h
    · rw [low hx0 (by linarith) h, thresholdProb, min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_left h]
      ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), low h0 (by linarith) le_rfl,
        one h le_rfl, thresholdProb, min_eq_left (by linarith), max_eq_right zero_le_one,
        min_eq_right h]
      ring
  · rw [zero hx0 h2, thresholdProb, max_eq_left (min_le_of_right_le (by linarith))]
    ring
  · have h1 := not_le.1 h1
    have h2 := not_le.1 h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - 1)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), zero (by linarith) le_rfl,
      low h2.le le_rfl (by linarith), thresholdProb, min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

theorem measurable_thresholdPayment (s : ℝ) : Measurable (thresholdPayment s) := by
  unfold thresholdPayment
  split_ifs with h
  · fun_prop
  · exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

theorem thresholdPayment_mem {s x : ℝ} (h0 : 0 ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    thresholdPayment s x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  rw [thresholdPayment]
  split_ifs with h1 h2
  · have h3 : 0 ≤ min x s := le_min hx0 h0
    have h4 : min x s ≤ 1 := (min_le_left _ _).trans hx1
    constructor
    · positivity
    · nlinarith
  · exact ⟨le_rfl, zero_le_one⟩
  · have h1 := not_le.1 h1
    have h2 := not_le.1 h2
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (s - 1)]

/-- `2 E[T] = R(s)`. -/
theorem integral_thresholdPayment {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    2 * ∫ x in (0 : ℝ)..1, thresholdPayment s x = exampleRevenue s := by
  have cont : ∀ A B C : ℝ, Continuous fun x : ℝ => A + B * x + C * x ^ 2 := fun A B C => by
    fun_prop
  by_cases h1 : s ≤ 1
  · have e1 : Set.EqOn (thresholdPayment s) (fun x => 0 + 0 * x + 1 / 2 * x ^ 2)
        (Set.uIoc 0 s) := fun x hx => by
      rw [Set.uIoc_of_le h0] at hx
      simp only [thresholdPayment, h1, ↓reduceIte, min_eq_left hx.2]; ring
    have e2 : Set.EqOn (thresholdPayment s) (fun x => s ^ 2 / 2 + 0 * x + 0 * x ^ 2)
        (Set.uIoc s 1) := fun x hx => by
      rw [Set.uIoc_of_le h1] at hx
      simp only [thresholdPayment, h1, ↓reduceIte, min_eq_right hx.1.le]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e1 hx).symm)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e2 hx).symm),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e1 hx),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e2 hx),
      integral_quadratic, integral_quadratic]
    simp only [exampleRevenue, h1, ↓reduceIte]
    ring
  · have h1' := not_le.1 h1
    have e1 : Set.EqOn (thresholdPayment s) (fun x => 0 + 0 * x + 0 * x ^ 2)
        (Set.uIoc 0 (s - 1)) := fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      simp only [thresholdPayment, h1, ↓reduceIte, hx.2]; ring
    have e2 : Set.EqOn (thresholdPayment s)
        (fun x => -(s - 1) ^ 2 / 2 + 0 * x + 1 / 2 * x ^ 2) (Set.uIoc (s - 1) 1) :=
      fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        simp only [thresholdPayment, h1, ↓reduceIte, not_le.2 hx.1]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - 1)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e1 hx).symm)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e2 hx).symm),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e1 hx),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e2 hx),
      integral_quadratic, integral_quadratic]
    simp only [exampleRevenue, h1, ↓reduceIte]
    ring

/-- A mechanism with the threshold rule is second best, or profit maximising, as soon as its
interim payments are `thresholdPayment s`. -/
theorem threshold_payment_formula {M : PublicMechanism (Fin 2)} {s : ℝ} (h0 : 0 ≤ s)
    (hq : M.q = thresholdRule s) (hT : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      M.toDirect.T publicUniform i x = thresholdPayment s x) :
    (∀ i, MonotoneOn (M.toDirect.Q publicUniform i) (Set.Icc 0 1)) ∧
    (∀ᵐ θ ∂prior publicUniform, M.q θ = if s < θ 0 + θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, M.toDirect.T publicUniform i x =
        x * M.toDirect.Q publicUniform i x -
          ∫ z in (0 : ℝ)..x, M.toDirect.Q publicUniform i z := by
  have hQ : ∀ i z, M.toDirect.Q publicUniform i z = thresholdProb s z := fun i z => by
    rw [← thresholdRule_interim s i z, ← hq]; rfl
  refine ⟨fun i => ?_, Eventually.of_forall fun θ => by rw [hq, thresholdRule_apply],
    fun i x hx => ?_⟩
  · have := thresholdRule_monotone s i
    rw [← hq] at this
    exact this
  · simp only [hQ]
    rw [hT i x hx, thresholdPayment_eq h0 hx]

/-! ### Problem (c) -/

/-- The function `a = T - (c/2) Q` in the payments of `secondBestPayments`. -/
noncomputable def paymentShift (c s x : ℝ) : ℝ :=
  thresholdPayment s x - c / 2 * thresholdProb s x

/-- Payments for the threshold rule (Problem (c)): the cost is shared equally, and agent `i` pays
`a(θ_i)` to the other agent and receives `a(θ_j)` from her. -/
noncomputable def secondBestPayments (c s : ℝ) : PublicMechanism (Fin 2) where
  q := thresholdRule s
  t θ i := c / 2 * thresholdRule s θ + (paymentShift c s (θ i) - paymentShift c s (θ (1 - i)))

/-- **Problem (c), public good** (Börgers, p. 75). For `0 < c < 2` and the threshold `s` of
Proposition 3.10, the payments `t_i(θ) = c q(θ)/2 + a(θ_i) - a(θ_j)`, where
`a(x) = T(x) - (c/2) Q(x)`, `Q(x) = min(1, 1 - s + x)⁺` and `T = thresholdPayment s`, make the
second best rule incentive compatible, individually rational and ex post budget balanced: their sum
is `c q(θ)` at every `θ`. -/
theorem problem_3_c_public {c s : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs : IsUtilitarianThreshold c s) :
    IsSecondBest publicUniform c (secondBestPayments c s) ∧
      IsExPostBalanced publicUniform (secondBestPayments c s).toDirect
        (fun θ => c * (secondBestPayments c s).q θ) ∧
      ∀ θ, ∑ i, (secondBestPayments c s).t θ i = c * (secondBestPayments c s).q θ := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs
  have h0 : 0 ≤ s := by linarith
  have hs2 : s ≤ 2 := by linarith
  have := isProbabilityMeasure_prior publicUniform
  have hr := thresholdRule_facts s
  have ham : Measurable (paymentShift c s) := (measurable_thresholdPayment s).sub
    ((continuous_thresholdProb s).measurable.const_mul _)
  have hP : ∀ x, thresholdProb s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hab : ∀ x ∈ Set.Icc (0 : ℝ) 1, |paymentShift c s x| ≤ 1 + c / 2 := fun x hx => by
    have h4 := thresholdPayment_mem h0 hx
    have h5 := hP x
    rw [abs_le, paymentShift]
    constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2]
  have hsum : ∀ θ, ∑ i, (secondBestPayments c s).t θ i = c * (secondBestPayments c s).q θ :=
    fun θ => by
      have e0 : (1 : Fin 2) - 0 = 1 := by decide
      have e1 : (1 : Fin 2) - 1 = 0 := by decide
      simp only [secondBestPayments, Fin.sum_univ_two, e0, e1]
      ring
  have hA : (secondBestPayments c s).toDirect.IsAdmissible publicUniform := by
    refine admissible_of_bounded hr.1.isAdmissibleRule (fun i => ?_) fun i => ?_
    · exact (hr.1.measurable.const_mul _).add ((ham.comp (measurable_pi_apply i)).sub
        (ham.comp (measurable_pi_apply (1 - i))))
    · refine ⟨c / 2 * 1 + ((1 + c / 2) + (1 + c / 2)), fun θ hθ => ?_⟩
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans
        (add_le_add (hab _ (hθ i)) (hab _ (hθ (1 - i))))))
      have h4 := hr.1.mem_Icc θ hθ
      rw [abs_mul, abs_of_pos (by linarith : 0 < c / 2), abs_of_nonneg h4.1]
      exact mul_le_mul_of_nonneg_left h4.2 (by linarith)
  have hai : ∀ j : Fin 2, Integrable (fun y : Fin 2 → ℝ => paymentShift c s (y j))
      (prior publicUniform) := fun j => by
    refine Integrable.of_bound (ham.comp (measurable_pi_apply j)).aestronglyMeasurable
      (1 + c / 2) ?_
    filter_upwards [ae_isProfile publicUniform] with θ hθ using hab _ (hθ j)
  have hEa : ∀ j : Fin 2, ∫ y, paymentShift c s (y j) ∂prior publicUniform = 0 := fun j => by
    have ii : ∀ {f : ℝ → ℝ}, Measurable f → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntervalIntegrable f volume 0 1 := fun {f} hf hb => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      have := hb x (Set.Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
    have i1 := ii (measurable_thresholdPayment s) fun x hx => thresholdPayment_mem h0 hx
    have i2 := ii (continuous_thresholdProb s).measurable fun x _ => hP x
    rw [publicUniform_expect j ham]
    simp only [paymentShift]
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul]
    have h4 := integral_thresholdPayment h0 hs2
    have h5 := equation_3_38 c h0 hs2
    rw [integral_const_mul, thresholdRule_prob] at h5
    simp only [zero_mul, add_zero, one_mul] at h5
    simp only [exampleSurplus] at h3
    linarith
  refine ⟨(proposition_3_10 hc hc2 hs hr.1 hA).2 (threshold_payment_formula h0 rfl ?_),
    fun θ _ => (hsum θ).ge, hsum⟩
  intro i x hx
  have hx' : x ∈ Set.Icc (publicUniform i).lo (publicUniform i).hi := hx
  have e : ∀ y : Fin 2 → ℝ, (secondBestPayments c s).toDirect.t (Function.update y i x) i =
      c / 2 * thresholdRule s (Function.update y i x) +
        (paymentShift c s x - paymentShift c s (y (1 - i))) := fun y => by
    simp only [secondBestPayments, PublicMechanism.toDirect, Function.update_self, update_other]
  have i1 := (hr.1.isAdmissibleRule.integrable_interim hx').const_mul (c / 2)
  have hQ : ∫ y, thresholdRule s (Function.update y i x) ∂prior publicUniform =
      thresholdProb s x := thresholdRule_interim s i x
  simp only [DirectMechanism.T, e]
  have i2 : Integrable (fun y : Fin 2 → ℝ => paymentShift c s x - paymentShift c s (y (1 - i)))
      (prior publicUniform) := (integrable_const _).sub (hai (1 - i))
  rw [integral_add i1 i2, integral_const_mul, hQ,
    integral_sub (integrable_const _) (hai (1 - i)), hEa]
  simp [paymentShift]

/-! ### Problem (d): simple games -/

/-- A symmetric game with two agents who announce a number each: `q x x'` is the decision after the
announcements `x` of an agent and `x'` of the other one, `t x x'` the payment of the first. Type
`θ` who announces `x` against the strategy `β` of the other agent gets this expected utility. -/
noncomputable def biddingPayoff (q t : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (θ * q x (β y) - t x (β y))

/-- `β` is a symmetric Bayesian Nash equilibrium of the game: no type can gain by announcing any
other real number. -/
def IsBiddingEquilibrium (q t : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, biddingPayoff q t β θ x ≤ biddingPayoff q t β θ (β θ)

/-- The outcome of the strategies `β`, as a direct mechanism. -/
def biddingOutcome (q t : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : PublicMechanism (Fin 2) where
  q θ := q (β (θ 0)) (β (θ 1))
  t θ i := t (β (θ i)) (β (θ (1 - i)))

/-- The good is produced iff the announcements add up to more than `K`. -/
noncomputable def targetDecision (K x x' : ℝ) : ℝ := if K < x + x' then 1 else 0

/-- The subscription game with target `K`: the pledges are collected only if the good is
produced. -/
noncomputable def subscriptionPayment (K x x' : ℝ) : ℝ := if K < x + x' then x else 0

/-- The contribution game: if the good is produced, the excess of the contributions over the cost
`c` is returned in equal parts. -/
noncomputable def contributionPayment (c x x' : ℝ) : ℝ :=
  if c < x + x' then x - (x + x' - c) / 2 else 0

/-- In the subscription game with target `1/2 + (3/4) c` the strategies `θ/2 + c/4` are an
equilibrium. -/
theorem subscription_equilibrium {c : ℝ} (hc : 0 ≤ c) :
    IsBiddingEquilibrium (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) fun θ => θ / 2 + c / 4 := by
  intro θ hθ x
  have e : ∀ x, biddingPayoff (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) (fun θ => θ / 2 + c / 4) θ x =
      ∫ y in (0 : ℝ)..1, (if 1 + c - 2 * x < y then (θ - x) + 0 * y else 0) := fun x => by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [targetDecision, subscriptionPayment]
    by_cases h : 1 + c - 2 * x < y
    · have h' : 1 / 2 + 3 / 4 * c < x + (y / 2 + c / 4) := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬1 / 2 + 3 / 4 * c < x + (y / 2 + c / 4) := fun h'' => h (by linarith)
      simp only [h, h', ↓reduceIte]; ring
  rw [e, e]
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hown : 0 ≤ ∫ y in (0 : ℝ)..1,
      (if 1 + c - 2 * (θ / 2 + c / 4) < y then (θ - (θ / 2 + c / 4)) + 0 * y else 0) ∧
      (θ - c / 2) ^ 2 / 2 * (if c / 2 ≤ θ then 1 else 0) ≤ ∫ y in (0 : ℝ)..1,
      (if 1 + c - 2 * (θ / 2 + c / 4) < y then (θ - (θ / 2 + c / 4)) + 0 * y else 0) := by
    split_ifs with h
    · rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith)]
      have e : (θ - (θ / 2 + c / 4)) * (1 - (1 + c - 2 * (θ / 2 + c / 4))) +
          0 * (1 - (1 + c - 2 * (θ / 2 + c / 4)) ^ 2) / 2 = (θ - c / 2) ^ 2 / 2 := by ring
      rw [e, mul_one]
      exact ⟨by positivity, le_rfl⟩
    · rw [(integral_cut _ _ _).1 (by linarith [not_le.1 h])]
      simp
  obtain ⟨h1, h2⟩ := hown
  rcases le_total 1 (1 + c - 2 * x) with h | h
  · rw [(integral_cut _ _ _).1 h]
    exact h1
  have key : (θ - x) * (2 * x - c) ≤ (θ - c / 2) ^ 2 / 2 * (if c / 2 ≤ θ then 1 else 0) := by
    split_ifs with h3
    · nlinarith [sq_nonneg (θ + c / 2 - 2 * x)]
    · rw [mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h3]) (by linarith)
  rcases le_total 0 (1 + c - 2 * x) with h' | h'
  · rw [(integral_cut _ _ _).2.1 h' h]
    refine le_trans (le_of_eq ?_) (key.trans h2)
    ring
  · rw [(integral_cut _ _ _).2.2 h', zero_div, add_zero]
    rcases le_total θ x with h3 | h3
    · exact (sub_nonpos.2 h3).trans h1
    · refine le_trans ?_ (key.trans h2)
      nlinarith

/-- In the contribution game with `2/3 ≤ c ≤ 2` the strategies `(2/3) θ + c/4 - 1/6` are an
equilibrium. -/
theorem contribution_equilibrium {c : ℝ} (hc : 2 / 3 ≤ c) :
    IsBiddingEquilibrium (targetDecision c) (contributionPayment c)
      fun θ => 2 / 3 * θ + c / 4 - 1 / 6 := by
  intro θ hθ x
  have e : ∀ x, biddingPayoff (targetDecision c) (contributionPayment c)
      (fun θ => 2 / 3 * θ + c / 4 - 1 / 6) θ x =
      ∫ y in (0 : ℝ)..1, (if 9 / 8 * c + 1 / 4 - 3 / 2 * x < y then
        (θ - 3 / 8 * c - x / 2 - 1 / 12) + 1 / 3 * y else 0) := fun x => by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [targetDecision, contributionPayment]
    by_cases h : 9 / 8 * c + 1 / 4 - 3 / 2 * x < y
    · have h' : c < x + (2 / 3 * y + c / 4 - 1 / 6) := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬c < x + (2 / 3 * y + c / 4 - 1 / 6) := fun h'' => h (by linarith)
      simp only [h, h', ↓reduceIte]; ring
  rw [e, e]
  obtain ⟨hθ0, hθ1⟩ := hθ
  set d := θ - 3 / 4 * c with hd
  have hθd : θ = d + 3 / 4 * c := by rw [hd]; ring
  -- the cut-off for the equilibrium announcement is `1/2 - d`
  have hown : (d + 1 / 2) ^ 2 / 2 * (if 0 ≤ d + 1 / 2 then 1 else 0) ≤ ∫ y in (0 : ℝ)..1,
      (if 9 / 8 * c + 1 / 4 - 3 / 2 * (2 / 3 * θ + c / 4 - 1 / 6) < y then
        (θ - 3 / 8 * c - (2 / 3 * θ + c / 4 - 1 / 6) / 2 - 1 / 12) + 1 / 3 * y else 0) := by
    split_ifs with h
    · rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith)]
      refine le_of_eq ?_
      rw [hθd]; ring
    · rw [(integral_cut _ _ _).1 (by linarith [not_le.1 h])]
      simp
  refine le_trans ?_ hown
  set a := 9 / 8 * c + 1 / 4 - 3 / 2 * x with ha
  have hxa : x = 3 / 4 * c + 1 / 6 - 2 / 3 * a := by rw [ha]; ring
  rcases le_total 1 a with h | h
  · rw [(integral_cut _ _ _).1 h]
    split_ifs
    · positivity
    · simp
  rcases le_total 0 a with h' | h'
  · rw [(integral_cut _ _ _).2.1 h' h]
    have e1 : (θ - 3 / 8 * c - x / 2 - 1 / 12) * (1 - a) + 1 / 3 * (1 - a ^ 2) / 2 =
        (1 - a) * (d + a / 2) := by rw [hθd, hxa]; ring
    rw [e1]
    split_ifs with h3
    · nlinarith [sq_nonneg (a - (1 / 2 - d))]
    · rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [not_le.1 h3])
  · rw [(integral_cut _ _ _).2.2 h']
    have e1 : θ - 3 / 8 * c - x / 2 - 1 / 12 + 1 / 3 / 2 = d + a / 3 := by
      rw [hθd, hxa]; ring
    rw [e1]
    split_ifs with h3
    · nlinarith [sq_nonneg (d - 1 / 2)]
    · rw [mul_zero]; linarith [not_le.1 h3]

/-- **Problem (d), profit maximisation in Example 3.3** (Börgers, p. 75). For `0 ≤ c < 2` the
subscription game with target `1/2 + (3/4) c` has the equilibrium `θ_i/2 + c/4`, and its outcome is
a profit maximising mechanism. -/
theorem problem_3_d_public_profit {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 2) :
    IsBiddingEquilibrium (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) (fun θ => θ / 2 + c / 4) ∧
    IsProfitMaximizing publicUniform c (biddingOutcome (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) fun θ => θ / 2 + c / 4) := by
  refine ⟨subscription_equilibrium hc, ?_⟩
  set M := biddingOutcome (targetDecision (1 / 2 + 3 / 4 * c))
    (subscriptionPayment (1 / 2 + 3 / 4 * c)) fun θ => θ / 2 + c / 4 with hM
  have hcut : ∀ u v : ℝ, 1 / 2 + 3 / 4 * c < u / 2 + c / 4 + (v / 2 + c / 4) ↔
      1 + c / 2 < u + v := fun u v => by constructor <;> intro h <;> linarith
  have hq : M.q = thresholdRule (1 + c / 2) := by
    funext θ
    rw [thresholdRule_apply]
    simp only [hM, biddingOutcome, targetDecision, hcut]
  have ht : ∀ θ i, M.t θ i = (θ i / 2 + c / 4) * thresholdRule (1 + c / 2) θ := fun θ i => by
    rw [thresholdRule_apply]
    simp only [hM, biddingOutcome, subscriptionPayment, hcut, ← sum_eq_own_other θ i, mul_ite,
      mul_one, mul_zero]
  have hr := (thresholdRule_facts (1 + c / 2)).1
  have hA : M.toDirect.IsAdmissible publicUniform := by
    refine admissible_of_bounded (?_ : IsAdmissibleRule publicUniform fun θ _ => M.q θ)
      (fun i => ?_) fun i => ⟨(1 / 2 + c / 4) * 1, fun θ hθ => ?_⟩
    · rw [hq]; exact hr.isAdmissibleRule
    · simp only [PublicMechanism.toDirect, ht]
      exact (((measurable_pi_apply i).div_const 2).add_const _).mul hr.measurable
    · simp only [PublicMechanism.toDirect, ht]
      have h1 := hr.mem_Icc θ hθ
      have h2 : θ i ∈ Set.Icc (0 : ℝ) 1 := hθ i
      have h3 : 0 ≤ θ i / 2 + c / 4 := by linarith [h2.1]
      rw [abs_of_nonneg (mul_nonneg h3 h1.1)]
      exact mul_le_mul (by linarith [h2.2]) h1.2 h1.1 (by linarith)
  refine (proposition_3_11 c (hq ▸ hr) hA).2 (threshold_payment_formula (by linarith) hq ?_)
  intro i x hx
  have hQ : ∫ y, thresholdRule (1 + c / 2) (Function.update y i x) ∂prior publicUniform =
      thresholdProb (1 + c / 2) x := thresholdRule_interim _ i x
  simp only [DirectMechanism.T, PublicMechanism.toDirect, ht, Function.update_self]
  rw [integral_const_mul, hQ, thresholdPayment, thresholdProb]
  obtain ⟨hx0, hx1⟩ := hx
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [zero_div, add_zero, le_refl, ↓reduceIte, min_eq_left hx1]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have h1 : ¬1 + c / 2 ≤ 1 := by linarith
    simp only [h1, ↓reduceIte]
    split_ifs with h2
    · rw [max_eq_left (min_le_of_right_le (by linarith)), mul_zero]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith [not_le.1 h2])]
      ring

/-- The outcome of the contribution game: the threshold `1/2 + (3/4) c`, and the payments
`c/2 + (θ_i - θ_j)/3` if the good is produced. -/
theorem contribution_outcome (c : ℝ) :
    (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).q = thresholdRule (1 / 2 + 3 / 4 * c) ∧
      ∀ θ i, (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).t θ i =
          if 1 / 2 + 3 / 4 * c < θ 0 + θ 1 then c / 2 + (θ i - θ (1 - i)) / 3 else 0 := by
  have hcut : ∀ u v : ℝ, c < 2 / 3 * u + c / 4 - 1 / 6 + (2 / 3 * v + c / 4 - 1 / 6) ↔
      1 / 2 + 3 / 4 * c < u + v := fun u v => by constructor <;> intro h <;> linarith
  constructor
  · funext θ
    rw [thresholdRule_apply]
    simp only [biddingOutcome, targetDecision, hcut]
  · intro θ i
    simp only [biddingOutcome, contributionPayment, hcut, ← sum_eq_own_other θ i]
    split_ifs
    · ring
    · rfl

/-- **Problem (d), welfare maximisation in Example 3.3** (Börgers, p. 75). For `2/3 ≤ c < 2` the
contribution game has the equilibrium `(2/3) θ_i + c/4 - 1/6`, its outcome is a second best
mechanism, and the payments are equal to the cost whatever the types are. -/
theorem problem_3_d_public_welfare {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2) :
    IsBiddingEquilibrium (targetDecision c) (contributionPayment c)
      (fun θ => 2 / 3 * θ + c / 4 - 1 / 6) ∧
    IsSecondBest publicUniform c (biddingOutcome (targetDecision c) (contributionPayment c)
      fun θ => 2 / 3 * θ + c / 4 - 1 / 6) ∧
    ∀ θ, ∑ i, (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).t θ i =
      c * (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).q θ := by
  refine ⟨contribution_equilibrium hc, ?_⟩
  obtain ⟨hq, ht⟩ := contribution_outcome c
  set M := biddingOutcome (targetDecision c) (contributionPayment c)
    fun θ => 2 / 3 * θ + c / 4 - 1 / 6
  have hs : IsUtilitarianThreshold c (1 / 2 + 3 / 4 * c) := Or.inr ⟨hc, rfl⟩
  have hr := (thresholdRule_facts (1 / 2 + 3 / 4 * c)).1
  constructor
  swap
  · intro θ
    have e0 : (1 : Fin 2) - 0 = 1 := by decide
    have e1 : (1 : Fin 2) - 1 = 0 := by decide
    rw [hq, thresholdRule_apply, Fin.sum_univ_two, ht, ht, e0, e1]
    split_ifs <;> ring
  have ht' : ∀ θ i, M.t θ i =
      thresholdRule (1 / 2 + 3 / 4 * c) θ * (c / 2 + (θ i - θ (1 - i)) / 3) := fun θ i => by
    rw [ht, thresholdRule_apply, ite_mul, one_mul, zero_mul]
  have hA : M.toDirect.IsAdmissible publicUniform := by
    refine admissible_of_bounded (?_ : IsAdmissibleRule publicUniform fun θ _ => M.q θ)
      (fun i => ?_) fun i => ⟨1 * (c / 2 + 1 / 3), fun θ hθ => ?_⟩
    · rw [hq]; exact hr.isAdmissibleRule
    · simp only [PublicMechanism.toDirect, ht']
      exact hr.measurable.mul ((((measurable_pi_apply i).sub
        (measurable_pi_apply (1 - i))).div_const 3).const_add _)
    · simp only [PublicMechanism.toDirect, ht']
      have h1 := hr.mem_Icc θ hθ
      have h2 : θ i ∈ Set.Icc (0 : ℝ) 1 := hθ i
      have h3 : θ (1 - i) ∈ Set.Icc (0 : ℝ) 1 := hθ (1 - i)
      rw [abs_mul, abs_of_nonneg h1.1]
      refine mul_le_mul h1.2 ?_ (abs_nonneg _) zero_le_one
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  refine (proposition_3_10 (by linarith) hc2 hs (hq ▸ hr) hA).2
    (threshold_payment_formula (by linarith) hq ?_)
  intro i x hx
  have hF : ∀ y : Fin 2 → ℝ, M.toDirect.t (Function.update y i x) i =
      (fun v => if 1 / 2 + 3 / 4 * c - x < v then (c / 2 + x / 3) + -(1 / 3) * v else 0)
        (y (1 - i)) := fun y => by
    simp only [PublicMechanism.toDirect, ht]
    rw [sum_eq_own_other _ i, Function.update_self, update_other]
    by_cases h : 1 / 2 + 3 / 4 * c - x < y (1 - i)
    · have h' : 1 / 2 + 3 / 4 * c < x + y (1 - i) := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬1 / 2 + 3 / 4 * c < x + y (1 - i) := fun h'' => h (by linarith)
      simp only [h, h', ↓reduceIte]
  simp only [DirectMechanism.T, hF]
  rw [publicUniform_expect (1 - i) (F := fun v => if 1 / 2 + 3 / 4 * c - x < v then
    (c / 2 + x / 3) + -(1 / 3) * v else 0)
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const), thresholdPayment]
  obtain ⟨hx0, hx1⟩ := hx
  split_ifs with h1 h2
  · have h3 : c = 2 / 3 := by linarith
    subst h3
    rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith), min_eq_left (by linarith)]
    ring
  · exact (integral_cut _ _ _).1 (by linarith)
  · rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith [not_le.1 h2])]
    ring

/-- **Problem (c), public good, `c ≥ 2/3`**: simple payments for case (ii) of Proposition 3.10. If
`θ_1 + θ_2 > 1/2 + (3/4) c`, the good is produced and agent `i` pays `c/2 + (θ_i - θ_j)/3`; if not,
nobody pays. These payments are equal to the cost at every type vector, and the mechanism is second
best. -/
theorem problem_3_c_public_high {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2) :
    ∃ M : PublicMechanism (Fin 2), M.q = thresholdRule (1 / 2 + 3 / 4 * c) ∧
      (∀ θ i, M.t θ i =
        if 1 / 2 + 3 / 4 * c < θ 0 + θ 1 then c / 2 + (θ i - θ (1 - i)) / 3 else 0) ∧
      IsSecondBest publicUniform c M ∧ ∀ θ, ∑ i, M.t θ i = c * M.q θ := by
  obtain ⟨-, h1, h2⟩ := problem_3_d_public_welfare hc hc2
  obtain ⟨h3, h4⟩ := contribution_outcome c
  exact ⟨_, h3, h4, h1, h2⟩

end Borgers.BayesianExamples
