/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.BinaryExpectations

/-!
# Binary transitions with history-dependent probabilities

Kreps I, Appendix 6, pp. 488, 510 and 530. Repeated branching and Bellman
verification retain arbitrary history dependence of the state, transitions and
rewards. Nonnegative bounded candidate values suffice for infinite-horizon
attainment when the discount factor is below one.
-/

namespace Kreps.DynamicChoice.BinaryControl

open Filter
open scoped Topology BigOperators

variable {H : Type*}

/-- Finite expectations under a binary transition with state-dependent probabilities. -/
noncomputable def expectation (p : H → ℝ) (step : H → Bool → H) :
    ℕ → (H → ℝ) → H → ℝ
  | 0, f, h => f h
  | n + 1, f, h => p h * expectation p step n f (step h false) +
      (1 - p h) * expectation p step n f (step h true)

variable (p : H → ℝ) (step : H → Bool → H)

/-- Every finite transition preserves constants. -/
theorem expectation_const (n : ℕ) (c : ℝ) (h : H) :
    expectation p step n (fun _ => c) h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

/-- Finite expectations preserve addition. -/
theorem expectation_add (n : ℕ) (f g : H → ℝ) (h : H) :
    expectation p step n (fun k => f k + g k) h =
      expectation p step n f h + expectation p step n g h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

/-- Finite expectations commute with scalar multiplication. -/
theorem expectation_mul (n : ℕ) (c : ℝ) (f : H → ℝ) (h : H) :
    expectation p step n (fun k => c * f k) h = c * expectation p step n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

/-- The last transition can be integrated after all preceding transitions. -/
theorem expectation_succ_end (n : ℕ) (f : H → ℝ) (h : H) :
    expectation p step n (fun k => p k * f (step k false) +
      (1 - p k) * f (step k true)) h = expectation p step (n + 1) f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]

variable (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1)

include hp in
/-- Probabilistic branching preserves pointwise order. -/
theorem expectation_mono (n : ℕ) {f g : H → ℝ} (hfg : ∀ h, f h ≤ g h)
    (h : H) : expectation p step n f h ≤ expectation p step n g h := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (hp h).1)
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (hp h).2))

include hp in
/-- Nonnegative rewards have nonnegative expected values. -/
theorem expectation_nonneg (n : ℕ) {f : H → ℝ} (hf : ∀ h, 0 ≤ f h) (h : H) :
    0 ≤ expectation p step n f h := by
  simpa only [expectation_const] using expectation_mono p step hp n hf h

/-- Expected utility before a finite horizon. -/
noncomputable def truncation (δ : ℝ) (r : H → ℝ) (N : ℕ) (h : H) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * expectation p step n r h

include hp in
/-- A one-step Bellman bound survives taking preceding expectations. -/
theorem expected_bellman_bound (δ : ℝ) (r V : H → ℝ)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (n : ℕ) (h : H) :
    expectation p step n r h + δ * expectation p step (n + 1) V h ≤
      expectation p step n V h := by
  have he := expectation_mono p step hp n hb h
  rw [expectation_add, expectation_mul, expectation_succ_end] at he
  exact he

include hp in
/-- Telescoping the Bellman inequality bounds every finite policy payoff. -/
theorem truncation_bound {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (N : ℕ) (h : H) :
    truncation p step δ r N h + δ ^ N * expectation p step N V h ≤ V h := by
  induction N with
  | zero => simp [truncation, expectation]
  | succ N ih =>
      have he := mul_le_mul_of_nonneg_left
        (expected_bellman_bound p step hp δ r V hb N h) (pow_nonneg hδ N)
      simp only [truncation, Finset.sum_range_succ, pow_succ] at *
      nlinarith

include hp in
/-- A nonnegative candidate bounds the truncated payoff itself. -/
theorem truncation_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (N : ℕ) (h : H) :
    truncation p step δ r N h ≤ V h := by
  have ht := truncation_bound p step hp hδ r V hb N h
  have hn := mul_nonneg (pow_nonneg hδ N) (expectation_nonneg p step hp N hV h)
  linarith

include hp in
/-- Nonnegative rewards satisfying the Bellman bound have a summable expectation series. -/
theorem rewards_summable {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (h : H) :
    Summable (fun n => δ ^ n * expectation p step n r h) :=
  summable_of_sum_range_le
    (fun n => mul_nonneg (pow_nonneg hδ n) (expectation_nonneg p step hp n hr h))
    (fun N => truncation_le p step hp hδ r V hV hb N h)

include hp in
/-- The full infinite expected payoff of an arbitrary history policy obeys the Bellman bound. -/
theorem total_le {δ : ℝ} (hδ : 0 ≤ δ) (r V : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) ≤ V h) (h : H) :
    (∑' n, δ ^ n * expectation p step n r h) ≤ V h :=
  (rewards_summable p step hp hδ r V hr hV hb h).tsum_le_of_sum_range_le
    (fun N => truncation_le p step hp hδ r V hV hb N h)

/-- Bellman equality telescopes exactly, without requiring stationarity of the policy. -/
theorem truncation_eq (δ : ℝ) (r V : H → ℝ)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) = V h) (N : ℕ) (h : H) :
    truncation p step δ r N h + δ ^ N * expectation p step N V h = V h := by
  induction N with
  | zero => simp [truncation, expectation]
  | succ N ih =>
      have he := congrArg (fun f => expectation p step N f h) (funext hb)
      rw [expectation_add, expectation_mul, expectation_succ_end] at he
      have hem := congrArg (fun x => δ ^ N * x) he
      simp only [truncation, Finset.sum_range_succ, pow_succ] at *
      nlinarith

include hp in
/-- A bounded nonnegative Bellman solution is attained by its equality policy. -/
theorem total_eq {δ M : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (r V : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (hV : ∀ h, 0 ≤ V h) (hM : ∀ h, V h ≤ M)
    (hb : ∀ h, r h + δ * (p h * V (step h false) +
      (1 - p h) * V (step h true)) = V h) (h : H) :
    (∑' n, δ ^ n * expectation p step n r h) = V h := by
  have hs := rewards_summable p step hp hδ r V hr hV (fun k => (hb k).le) h
  have ht : Tendsto (fun n => δ ^ n * expectation p step n V h) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => mul_nonneg (pow_nonneg hδ n) (expectation_nonneg p step hp n hV h))
      (fun n => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ n))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const M)
    simpa only [expectation_const] using expectation_mono p step hp n hM h
  have he := hs.hasSum.tendsto_sum_nat.add ht
  simp only [add_zero] at he
  have hf : (fun N => (∑ n ∈ Finset.range N, δ ^ n * expectation p step n r h) +
      δ ^ N * expectation p step N V h) = fun _ => V h :=
    funext (fun N => truncation_eq p step δ r V hb N h)
  rw [hf] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

/-- The fair-return expectation used for the earlier savings example is an exact special case. -/
theorem fair_expectation (n : ℕ) (f : List Bool → ℝ) (h : List Bool) :
    expectation (fun _ => 1 / 2) (fun k b => b :: k) n f h = binaryExpectation n f h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [expectation, binaryExpectation, ih]; ring

end Kreps.DynamicChoice.BinaryControl
