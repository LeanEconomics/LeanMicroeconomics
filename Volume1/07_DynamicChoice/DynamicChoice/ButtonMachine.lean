/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.BinaryControlPaths

/-!
# The two-button machine

Kreps I, Appendix 6, Example 6, pp. 488 and 514–516; Problem 8, p. 530.
False denotes button X and signal A; true denotes button Y and signal B.
Histories record both the chosen button and the observed signal. The parameter
`dependent = true` gives the original action-and-signal transition; false gives
Problem 8(a)'s action-only transition. All four literal rewards are retained.
-/

namespace Kreps.DynamicChoice.ButtonMachine

open BinaryControl MeasureTheory
open scoped ENNReal

/-- The state determining the next signal probability, including the initial AX condition. -/
def high (dependent : Bool) : List (Bool × Bool) → Bool
  | [] => true
  | (a, b) :: _ => !a && (!dependent || !b)

/-- Probability of signal A in the two possible predictive states. -/
noncomputable def probability (s : Bool) : Set.Icc (0 : ℝ) 1 :=
  if s then ⟨3 / 4, by constructor <;> norm_num⟩
  else ⟨1 / 5, by constructor <;> norm_num⟩

/-- The four payments in the book's table. -/
def payment (a b : Bool) : ℝ := if a then (if b then 5 else 15) else (if b then 0 else 10)

/-- State resulting from the chosen action and the as-yet unobserved signal. -/
def nextHigh (dependent a b : Bool) : Bool := !a && (!dependent || !b)

/-- Expected current reward and discounted continuation before observing the signal. -/
noncomputable def oneStep (δ : ℝ) (dependent s a : Bool) (V : Bool → ℝ) : ℝ :=
  (probability s : ℝ) * (payment a false + δ * V (nextHigh dependent a false)) +
    (1 - (probability s : ℝ)) * (payment a true + δ * V (nextHigh dependent a true))

/-- Value of always pressing Y, for either transition specification. -/
noncomputable def valueY (δ : ℝ) (s : Bool) : ℝ :=
  7 / (1 - δ) + if s then 11 / 2 else 0

/-- Value of always pressing X in the action-only version of Problem 8(a). -/
noncomputable def valueX (δ : ℝ) (s : Bool) : ℝ :=
  (2 + 11 * δ / 2) / (1 - δ) + if s then 11 / 2 else 0

/-- The constant-Y strategy solves its exact Bellman equations in both versions. -/
theorem valueY_equation {δ : ℝ} (hδ : δ < 1) (dependent s : Bool) :
    oneStep δ dependent s true (valueY δ) = valueY δ s := by
  have hd : 1 - δ ≠ 0 := ne_of_gt (sub_pos.mpr hδ)
  cases dependent <;> cases s <;>
    simp [oneStep, probability, payment, nextHigh, valueY] <;> field_simp <;> ring

/-- With signal-dependent transitions, Y dominates X in the Bellman comparison at every discount. -/
theorem valueY_bellman_dependent {δ : ℝ} (hδ' : δ < 1) (s a : Bool) :
    oneStep δ true s a (valueY δ) ≤ valueY δ s := by
  have he : (1 - δ) * (7 / (1 - δ)) = (7 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hδ')]
  cases s <;> cases a <;> norm_num [oneStep, probability, payment, nextHigh, valueY] <;>
    nlinarith

/-- In the action-only version, Y is optimal when the discount is at most 10/11. -/
theorem valueY_bellman_action {δ : ℝ} (hδ' : δ < 1)
    (hc : δ ≤ 10 / 11) (s a : Bool) :
    oneStep δ false s a (valueY δ) ≤ valueY δ s := by
  have he : (1 - δ) * (7 / (1 - δ)) = (7 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hδ')]
  cases s <;> cases a <;> norm_num [oneStep, probability, payment, nextHigh, valueY] <;>
    nlinarith

/-- The constant-X strategy solves the action-only Bellman equations. -/
theorem valueX_equation {δ : ℝ} (hδ : δ < 1) (s : Bool) :
    oneStep δ false s false (valueX δ) = valueX δ s := by
  have hd : 1 - δ ≠ 0 := ne_of_gt (sub_pos.mpr hδ)
  cases s <;> simp [oneStep, probability, payment, nextHigh, valueX] <;> field_simp <;> ring

/-- In the action-only version, X is optimal when the discount is at least 10/11. -/
theorem valueX_bellman_action {δ : ℝ} (hδ' : δ < 1)
    (hc : 10 / 11 ≤ δ) (s a : Bool) :
    oneStep δ false s a (valueX δ) ≤ valueX δ s := by
  have he : (1 - δ) * ((2 + 11 * δ / 2) / (1 - δ)) = (2 + 11 * δ / 2 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hδ')]
  cases s <;> cases a <;> norm_num [oneStep, probability, payment, nextHigh, valueX] <;>
    nlinarith

/-- Every finite history can determine its own button choice. -/
abbrev Policy := List (Bool × Bool) → Bool

/-- The observed history includes the chosen action and the random signal. -/
def step (σ : Policy) (h : List (Bool × Bool)) (b : Bool) : List (Bool × Bool) :=
  (σ h, b) :: h

/-- Expected current payment before the random signal is observed. -/
noncomputable def reward (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) : ℝ :=
  (probability (high dependent h) : ℝ) * payment (σ h) false +
    (1 - (probability (high dependent h) : ℝ)) * payment (σ h) true

/-- The history transition induces exactly the two-state Bellman expression. -/
theorem history_bellman (δ : ℝ) (dependent : Bool) (σ : Policy) (V : Bool → ℝ)
    (h : List (Bool × Bool)) :
    reward dependent σ h + δ *
      ((probability (high dependent h) : ℝ) * V (high dependent (step σ h false)) +
       (1 - (probability (high dependent h) : ℝ)) * V (high dependent (step σ h true))) =
      oneStep δ dependent (high dependent h) (σ h) V := by
  simp only [reward, step, high, nextHigh, oneStep]
  ring

/-- The literal expected payment is nonnegative for every history policy. -/
theorem reward_nonneg (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    0 ≤ reward dependent σ h := by
  unfold reward
  cases high dependent h <;> cases σ h <;> norm_num [probability, payment]

/-- Expected discounted payoff as the sum of all finite-date expectations. -/
noncomputable def total (δ : ℝ) (dependent : Bool) (σ : Policy)
    (h : List (Bool × Bool)) : ℝ :=
  ∑' n, δ ^ n * expectation (fun k => probability (high dependent k)) (step σ) n
    (reward dependent σ) h

/-- Every full-history policy is bounded by the two-state Bellman certificate. -/
theorem total_le_certificate {δ : ℝ} (hδ : 0 ≤ δ) (dependent : Bool) (V : Bool → ℝ)
    (hV : ∀ s, 0 ≤ V s) (hb : ∀ s a, oneStep δ dependent s a V ≤ V s)
    (σ : Policy) (h : List (Bool × Bool)) : total δ dependent σ h ≤ V (high dependent h) := by
  apply BinaryControl.total_le _ _ (fun k => (probability (high dependent k)).property)
    hδ _ _ (reward_nonneg dependent σ) (fun k => hV _) _ h
  intro k
  rw [history_bellman]
  exact hb _ _

/-- Equality policies attain a bounded two-state Bellman certificate on the infinite horizon. -/
theorem total_eq_certificate {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (dependent : Bool) (V : Bool → ℝ) (hV : ∀ s, 0 ≤ V s) (hM : ∀ s, V s ≤ M)
    (a : Bool) (hb : ∀ s, oneStep δ dependent s a V = V s)
    (h : List (Bool × Bool)) : total δ dependent (fun _ => a) h = V (high dependent h) := by
  apply BinaryControl.total_eq _ _ (fun k => (probability (high dependent k)).property)
    hδ hδ' _ _ (reward_nonneg dependent _) (fun k => hV _) (fun k => hM _) _ h
  intro k
  rw [history_bellman]
  exact hb _

/-- Nonnegative boundedness of the constant-Y candidate follows from the discount bound. -/
theorem valueY_bounds {δ : ℝ} (hδ : δ < 1) (s : Bool) :
    0 ≤ valueY δ s ∧ valueY δ s ≤ 7 / (1 - δ) + 11 / 2 := by
  have hp : 0 ≤ (7 : ℝ) / (1 - δ) := div_nonneg (by norm_num) (sub_nonneg.mpr hδ.le)
  cases s <;> norm_num [valueY] <;> linarith

/-- The constant-X candidate is also bounded and nonnegative. -/
theorem valueX_bounds {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (s : Bool) :
    0 ≤ valueX δ s ∧ valueX δ s ≤ (2 + 11 * δ / 2) / (1 - δ) + 11 / 2 := by
  have hp : 0 ≤ (2 + 11 * δ / 2) / (1 - δ) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hδ'.le)
  cases s <;> norm_num [valueX] <;> linarith

/-- Always Y attains its exact infinite value in either transition specification. -/
theorem alwaysY_total {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (dependent : Bool)
    (h : List (Bool × Bool)) : total δ dependent (fun _ => true) h = valueY δ (high dependent h) :=
  total_eq_certificate hδ hδ' dependent _ (fun s => (valueY_bounds hδ' s).1)
    (fun s => (valueY_bounds hδ' s).2) true (valueY_equation hδ' dependent) h

/-- Always X attains its exact infinite value in the action-only version. -/
theorem alwaysX_total {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (h : List (Bool × Bool)) :
    total δ false (fun _ => false) h = valueX δ (high false h) :=
  total_eq_certificate hδ hδ' false _ (fun s => (valueX_bounds hδ hδ' s).1)
    (fun s => (valueX_bounds hδ hδ' s).2) false (valueX_equation hδ') h

/-- Original Example 6 and Problem 8(b): always Y is optimal at every admissible discount. -/
theorem signal_dependent_optimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (σ : Policy) (h : List (Bool × Bool)) : total δ true σ h ≤ total δ true (fun _ => true) h := by
  rw [alwaysY_total hδ hδ']
  exact total_le_certificate hδ true _ (fun s => (valueY_bounds hδ' s).1)
    (valueY_bellman_dependent hδ') σ h

/-- Problem 8(a), lower-discount regime, including the zero-discount endpoint and tie. -/
theorem action_only_Y_optimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (hc : δ ≤ 10 / 11)
    (σ : Policy) (h : List (Bool × Bool)) :
    total δ false σ h ≤ total δ false (fun _ => true) h := by
  rw [alwaysY_total hδ hδ']
  exact total_le_certificate hδ false _ (fun s => (valueY_bounds hδ' s).1)
    (valueY_bellman_action hδ' hc) σ h

/-- Problem 8(a), higher-discount regime, with both constant actions optimal at the threshold. -/
theorem action_only_X_optimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (hc : 10 / 11 ≤ δ)
    (σ : Policy) (h : List (Bool × Bool)) :
    total δ false σ h ≤ total δ false (fun _ => false) h := by
  rw [alwaysX_total hδ hδ']
  exact total_le_certificate hδ false _ (fun s => (valueX_bounds hδ hδ' s).1)
    (valueX_bellman_action hδ' hc) σ h

/-- Realized payment recorded after the button and signal have been observed. -/
def realizedPayment : List (Bool × Bool) → ℝ
  | [] => 0
  | (a, b) :: _ => payment a b

/-- All four realized payments are nonnegative. -/
theorem realizedPayment_nonneg (h : List (Bool × Bool)) : 0 ≤ realizedPayment h := by
  cases h with
  | nil => simp [realizedPayment]
  | cons a h => rcases a with ⟨a, b⟩; cases a <;> cases b <;> norm_num [realizedPayment, payment]

/-- Expected payments are uniformly at most the largest literal payment, fifteen. -/
theorem reward_le (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    reward dependent σ h ≤ 15 := by
  unfold reward
  cases high dependent h <;> cases σ h <;> norm_num [probability, payment]

/-- Every history-dependent policy has a finite discounted expectation series. -/
theorem total_summable {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    Summable (fun n => δ ^ n * expectation (fun k => probability (high dependent k))
      (step σ) n (reward dependent σ) h) := by
  apply ((summable_geometric_of_lt_one hδ hδ').mul_right (15 : ℝ)).of_norm_bounded
  intro n
  have hp k := (probability (high dependent k)).property
  have hnon := expectation_nonneg _ (step σ) hp n (reward_nonneg dependent σ) h
  have hbound := expectation_mono _ (step σ) hp n (reward_le dependent σ) h
  rw [expectation_const] at hbound
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hδ, Real.norm_of_nonneg hnon]
  exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hδ n)

variable [MeasurableSpace (List (Bool × Bool))]
  [MeasurableSingletonClass (List (Bool × Bool))]

/-- Actual expected infinite discounted payments under the law generated by the policy. -/
noncomputable def expectedPayoff (δ : ℝ) (dependent : Bool) (σ : Policy)
    (h : List (Bool × Bool)) : ℝ≥0∞ :=
  ∫⁻ ω, pathPayoff δ realizedPayment ω
    ∂pathLaw (fun k => probability (high dependent k)) (step σ) h

/-- Finite-date calculations agree with the constructed law of full infinite observed histories. -/
theorem expectedPayoff_eq {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (dependent : Bool) (σ : Policy) (h : List (Bool × Bool)) :
    expectedPayoff δ dependent σ h = ENNReal.ofReal (total δ dependent σ h) := by
  exact pathPayoff_expectation _ _ hδ realizedPayment realizedPayment_nonneg h
    (total_summable hδ hδ' dependent σ h)

/-- Example 6: always pressing Y maximizes the actual expected infinite payoff at discount .98. -/
theorem example_6_optimal (σ : Policy) :
    expectedPayoff (49 / 50) true σ [] ≤ expectedPayoff (49 / 50) true (fun _ => true) [] := by
  rw [expectedPayoff_eq (by norm_num) (by norm_num),
    expectedPayoff_eq (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (signal_dependent_optimal (by norm_num) (by norm_num) σ [])

/-- Example 6 starts from AX and has optimal expected payoff $355.50. -/
theorem example_6_value :
    expectedPayoff (49 / 50) true (fun _ => true) [] = ENNReal.ofReal (711 / 2) := by
  rw [expectedPayoff_eq (by norm_num) (by norm_num), alwaysY_total (by norm_num) (by norm_num)]
  norm_num [high, valueY]

/-- Problem 8(b) for every discount in [0,1), and after every observed history. -/
theorem problem_8b {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (σ : Policy) (h : List (Bool × Bool)) :
    expectedPayoff δ true σ h ≤ expectedPayoff δ true (fun _ => true) h := by
  rw [expectedPayoff_eq hδ hδ', expectedPayoff_eq hδ hδ']
  exact ENNReal.ofReal_le_ofReal (signal_dependent_optimal hδ hδ' σ h)

/-- Problem 8(a): the action-only model switches at discount 10/11, with the tie included. -/
theorem problem_8a {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (σ : Policy) (h : List (Bool × Bool)) :
    (δ ≤ 10 / 11 → expectedPayoff δ false σ h ≤ expectedPayoff δ false (fun _ => true) h) ∧
    (10 / 11 ≤ δ → expectedPayoff δ false σ h ≤ expectedPayoff δ false (fun _ => false) h) := by
  simp only [expectedPayoff_eq hδ hδ']
  exact ⟨fun hc => ENNReal.ofReal_le_ofReal (action_only_Y_optimal hδ hδ' hc σ h),
    fun hc => ENNReal.ofReal_le_ofReal (action_only_X_optimal hδ hδ' hc σ h)⟩

end Kreps.DynamicChoice.ButtonMachine
