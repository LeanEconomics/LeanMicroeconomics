/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.MonetaryCost
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Repeated effort with constant absolute risk aversion (Section 9.6.2)

Laffont and Martimort, pp. 350-353. The agent chooses an effort in each of `T` periods and is paid
once, at the end, as a function of the whole history of outputs. The model below has any finite
number of outcomes and any set of efforts, as announced on p. 352; `RepeatedLinearity` specialises
it.

* `StaticEffort`: the one-period model with `u(x) = -exp(-r x)`.
* `StaticEffort.value`: the agent's expected utility from a strategy, which may depend on the
  history; `equation_9_54` and `equation_9_55` relate the recursion to the expectation over
  histories, and `expect_eq_sum` writes this expectation as a sum over all histories.
* `StaticEffort.Feasible`: contracts for which the desired effort in every period is best among all
  strategies, and which the agent accepts.
* `StaticEffort.node`: at every node the certainty equivalents form a static feasible contract.
* `StaticEffort.repeated_optimal`: the only optimal contract pays the sum of static optimal
  transfers.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazardConstraints

/-- **The one-period model**: finitely many outcomes `Ω`, efforts `A` with the monetary cost `ψ`,
the probabilities `p a ω`, constant absolute risk aversion `r > 0`, and the effort `star` that the
principal wants to induce, under which every outcome has positive probability. -/
structure StaticEffort (Ω A : Type*) [Fintype Ω] where
  /-- The coefficient of absolute risk aversion. -/
  r : ℝ
  /-- The probabilities of the outcomes. -/
  p : A → Ω → ℝ
  /-- The cost of effort. -/
  ψ : A → ℝ
  /-- The effort to be induced. -/
  star : A
  r_pos : 0 < r
  p_nonneg : ∀ a ω, 0 ≤ p a ω
  p_sum : ∀ a, ∑ ω, p a ω = 1
  star_pos : ∀ ω, 0 < p star ω

namespace StaticEffort

variable {Ω A : Type*} [Fintype Ω] (M : StaticEffort Ω A)

/-- The agent's expected utility in the one-period model. -/
noncomputable def utility (t : Ω → ℝ) (a : A) : ℝ :=
  ∑ ω, M.p a ω * caraU M.r (t ω - M.ψ a)

/-- Static incentive feasibility with an outside option of certainty equivalent `w`. -/
def StaticFeasible (w : ℝ) (t : Ω → ℝ) : Prop :=
  (∀ a, M.utility t a ≤ M.utility t M.star) ∧ caraU M.r w ≤ M.utility t M.star

/-- The expected transfer of a static contract. -/
def mean (t : Ω → ℝ) : ℝ := ∑ ω, M.p M.star ω * t ω

/-- The expectation of `F` over the histories of length `n` when the strategy `σ` (an effort after
each history) is followed. -/
def expect : ℕ → (List Ω → ℝ) → (List Ω → A) → ℝ
  | 0, F, _ => F []
  | n + 1, F, σ => ∑ ω, M.p (σ []) ω * expect n (fun h => F (ω :: h)) fun h => σ (ω :: h)

/-- The total cost of effort along a history. -/
def pathCost : (List Ω → A) → List Ω → ℝ
  | _, [] => 0
  | σ, ω :: h => M.ψ (σ []) + pathCost (fun h => σ (ω :: h)) h

/-- The probability of a history. -/
def pathProb : (List Ω → A) → List Ω → ℝ
  | _, [] => 1
  | σ, ω :: h => M.p (σ []) ω * pathProb (fun h => σ (ω :: h)) h

/-- The agent's value of the strategy `σ` over `n` periods, defined period by period. -/
noncomputable def value : ℕ → (List Ω → ℝ) → (List Ω → A) → ℝ
  | 0, t, _ => caraU M.r (t [])
  | n + 1, t, σ => Real.exp (M.r * M.ψ (σ [])) *
      ∑ ω, M.p (σ []) ω * value n (fun h => t (ω :: h)) fun h => σ (ω :: h)

/-- The strategy that exerts the desired effort after every history. -/
def always : List Ω → A := fun _ => M.star

/-- **Feasible contracts of the repeated model** (Laffont-Martimort, pp. 351-352): the desired
effort in every period is best among all strategies, which may condition the effort on past outputs,
and the agent gets at least the utility of the certain wealth `w`. -/
def Feasible (n : ℕ) (w : ℝ) (t : List Ω → ℝ) : Prop :=
  (∀ σ, M.value n t σ ≤ M.value n t M.always) ∧ caraU M.r w ≤ M.value n t M.always

/-- The principal's expected payoff over `n` periods, when the outcome `ω` is worth `R ω`. -/
def payoff (R : Ω → ℝ) (n : ℕ) (t : List Ω → ℝ) : ℝ :=
  M.expect n (fun h => (h.map R).sum - t h) M.always

/-- The contract that pays `w` plus the sum of the static transfers `s`. -/
def sumContract (w : ℝ) (s : Ω → ℝ) (h : List Ω) : ℝ := w + (h.map s).sum

theorem caraU_add (r x y : ℝ) : caraU r (x - y) = Real.exp (r * y) * caraU r x := by
  unfold caraU
  rw [mul_neg, ← Real.exp_add]
  congr 2
  ring

theorem utility_eq (t : Ω → ℝ) (a : A) :
    M.utility t a = Real.exp (M.r * M.ψ a) * ∑ ω, M.p a ω * caraU M.r (t ω) := by
  unfold utility
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [caraU_add]; ring

/-- **The histories as a finite sum**: `expect` is the sum of `F(h)` over all histories `h` of
length `n`, weighted by their probabilities. -/
theorem expect_eq_sum (n : ℕ) (F : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n F σ = ∑ h : Fin n → Ω, M.pathProb σ (List.ofFn h) * F (List.ofFn h) := by
  induction n generalizing F σ with
  | zero => simp [expect, pathProb]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e : List.ofFn ((Fin.consEquiv fun _ => Ω) (ω, h)) = ω :: List.ofFn h := by
      rw [List.ofFn_succ]; rfl
    rw [e, pathProb]
    ring

theorem expect_congr (n : ℕ) {F G : List Ω → ℝ} (σ : List Ω → A)
    (h : ∀ x : List Ω, x.length = n → F x = G x) : M.expect n F σ = M.expect n G σ := by
  induction n generalizing F G σ with
  | zero => exact h [] rfl
  | succ n ih =>
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih _ fun x hx => h (ω :: x) (by simp [hx])]

theorem expect_const_mul (n : ℕ) (k : ℝ) (F : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n (fun h => k * F h) σ = k * M.expect n F σ := by
  induction n generalizing F σ with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring

theorem expect_sub (n : ℕ) (F G : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n (fun h => F h - G h) σ = M.expect n F σ - M.expect n G σ := by
  induction n generalizing F G σ with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_add (n : ℕ) (k : ℝ) (F : List Ω → ℝ) (σ : List Ω → A) :
    M.expect n (fun h => k + F h) σ = k + M.expect n F σ := by
  induction n generalizing F σ with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.p_sum, one_mul]

/-- **(9.54) and the law of iterated expectations** (Laffont-Martimort, p. 351): the value of a
strategy is the expected utility of the final transfer minus all effort costs along the history. -/
theorem equation_9_54 (n : ℕ) (t : List Ω → ℝ) (σ : List Ω → A) :
    M.value n t σ = M.expect n (fun h => caraU M.r (t h - M.pathCost σ h)) σ := by
  induction n generalizing t σ with
  | zero => simp [value, expect, pathCost]
  | succ n ih =>
    simp only [value, expect, pathCost]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← expect_const_mul]
    congr 2
    funext h
    rw [← caraU_add]
    congr 1
    ring

/-- **(9.55), corrected** (Laffont-Martimort, p. 351): `U₁ = exp(r ψ) E(U₂(q₁))`. The draft prints
`exp(-r ψ)`. -/
theorem equation_9_55 (n : ℕ) (t : List Ω → ℝ) :
    M.value (n + 1) t M.always = Real.exp (M.r * M.ψ M.star) *
      ∑ ω, M.p M.star ω * M.value n (fun h => t (ω :: h)) M.always := rfl

theorem value_neg (n : ℕ) (t : List Ω → ℝ) : M.value n t M.always < 0 := by
  induction n generalizing t with
  | zero => exact neg_neg_of_pos (Real.exp_pos _)
  | succ n ih =>
    rw [equation_9_55]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    have hne : (Finset.univ : Finset Ω).Nonempty := by
      by_contra h
      have := M.p_sum M.star
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact Finset.sum_neg (fun ω _ => mul_neg_of_pos_of_neg (M.star_pos ω) (ih _)) hne

/-- **(9.55) as printed is false** (Laffont-Martimort, p. 351) whenever effort is costly: the value
function is not `exp(-r ψ) E(U₂)`, for any contract. -/
theorem equation_9_55_printed_false (hψ : 0 < M.ψ M.star) (n : ℕ) (t : List Ω → ℝ) :
    M.value (n + 1) t M.always ≠ Real.exp (-(M.r * M.ψ M.star)) *
      ∑ ω, M.p M.star ω * M.value n (fun h => t (ω :: h)) M.always := by
  have h1 := M.value_neg (n + 1) t
  rw [equation_9_55] at h1 ⊢
  have h2 := (pos_iff_neg_of_mul_neg h1).1 (Real.exp_pos _)
  intro h3
  have h4 := mul_right_cancel₀ h2.ne h3
  have h5 := Real.exp_injective h4
  linarith [mul_pos M.r_pos hψ]

/-- The certainty equivalent of a negative utility level. -/
noncomputable def certain (v : ℝ) : ℝ := -(1 / M.r * Real.log (-v))

theorem caraU_certain {v : ℝ} (hv : v < 0) : caraU M.r (M.certain v) = v := by
  have hr := M.r_pos.ne'
  have e : -(M.r * M.certain v) = Real.log (-v) := by unfold certain; field_simp
  rw [caraU, e, Real.exp_log (by linarith), neg_neg]

/-- **Every node is a static problem** (Laffont-Martimort, pp. 351-352). Let `t` be feasible over `n
+ 1` periods with the outside option `w`, and let `w₂(ω)` be the certainty equivalent of the
continuation after the first outcome `ω`. Then the pair of these numbers is a feasible static
contract with the outside option `w`, (9.56) and (9.57), and after each `ω` the continuation
contract is feasible over `n` periods with the outside option `w₂(ω)`, (9.58). -/
theorem node {n : ℕ} {w : ℝ} {t : List Ω → ℝ} (h : M.Feasible (n + 1) w t) :
    let w2 : Ω → ℝ := fun ω => M.certain (M.value n (fun h => t (ω :: h)) M.always)
    M.StaticFeasible w w2 ∧ ∀ ω, M.Feasible n (w2 ω) fun h => t (ω :: h) := by
  classical
  intro w2
  have hw2 : ∀ ω, caraU M.r (w2 ω) = M.value n (fun h => t (ω :: h)) M.always := fun ω =>
    M.caraU_certain (M.value_neg n _)
  have hU : ∀ a, M.utility w2 a = Real.exp (M.r * M.ψ a) *
      ∑ ω, M.p a ω * M.value n (fun h => t (ω :: h)) M.always := by
    intro a
    rw [utility_eq]
    simp only [hw2]
  have hstar : M.utility w2 M.star = M.value (n + 1) t M.always := by
    rw [hU, equation_9_55]
  refine ⟨⟨fun a => ?_, by rw [hstar]; exact h.2⟩, fun ω => ⟨fun σ => ?_, (hw2 ω).le⟩⟩
  · -- deviate in the first period only
    have h1 := h.1 fun x => if x = [] then a else M.star
    rw [hstar, hU]
    exact h1
  · -- deviate after the first outcome `ω` only
    have h1 := h.1 fun x => match x with
      | [] => M.star
      | ω' :: y => if ω' = ω then σ y else M.star
    rw [equation_9_55] at h1
    simp only [value] at h1
    have h2 := le_of_mul_le_mul_left h1 (Real.exp_pos _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω),
      ← Finset.add_sum_erase (Finset.univ) (fun ω => M.p M.star ω *
        M.value n (fun h => t (ω :: h)) M.always) (Finset.mem_univ ω)] at h2
    have h3 : ∀ ω' ∈ Finset.univ.erase ω, M.p M.star ω' * M.value n (fun h => t (ω' :: h))
        (fun y => if ω' = ω then σ y else M.star) =
          M.p M.star ω' * M.value n (fun h => t (ω' :: h)) M.always := by
      intro ω' hω'
      simp only [Finset.ne_of_mem_erase hω', ↓reduceIte]
      rfl
    rw [Finset.sum_congr rfl h3] at h2
    simp only [↓reduceIte] at h2
    exact le_of_mul_le_mul_left (by linarith) (M.star_pos ω)

/-- **Remark 2 of Section 5.4.2 at each node** (Laffont-Martimort, p. 352): the static feasible set
for the outside option `w` is the one for `0`, translated by `w`. -/
theorem static_translation (w : ℝ) (t : Ω → ℝ) :
    M.StaticFeasible w t ↔ M.StaticFeasible 0 fun ω => t ω - w := by
  have e : ∀ a, M.utility (fun ω => t ω - w) a = Real.exp (M.r * w) * M.utility t a := by
    intro a
    unfold utility
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [show t ω - w - M.ψ a = (t ω - M.ψ a) - w by ring, caraU_add]
    ring
  have h0 : caraU M.r 0 = Real.exp (M.r * w) * caraU M.r w := by
    rw [← caraU_add, sub_self]
  unfold StaticFeasible
  simp only [e]
  rw [h0]
  simp only [mul_le_mul_iff_of_pos_left (Real.exp_pos (M.r * w))]

theorem mean_sub (w : ℝ) (t : Ω → ℝ) : M.mean (fun ω => t ω - w) = M.mean t - w := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.p_sum, one_mul]

/-- The sum of static feasible transfers is feasible in the repeated model. -/
theorem sumContract_feasible {s : Ω → ℝ} (hs : M.StaticFeasible 0 s) (n : ℕ) (w : ℝ) :
    M.Feasible n w (sumContract w s) := by
  set K := -M.utility s M.star with hK
  have hK1 : K ≤ 1 := by
    have h := hs.2
    simp only [caraU, mul_zero, neg_zero, Real.exp_zero] at h
    linarith
  have key : ∀ (n : ℕ) (w : ℝ), 0 ≤ K ^ n ∧ (∀ σ, M.value n (sumContract w s) σ ≤
      K ^ n * caraU M.r w) ∧ M.value n (sumContract w s) M.always = K ^ n * caraU M.r w := by
    have hK0 : 0 ≤ K := by
      rw [hK, neg_nonneg]
      refine Finset.sum_nonpos fun ω _ => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (M.p_nonneg _ _)
        (neg_nonpos.2 (Real.exp_pos _).le)
    intro n
    induction n with
    | zero =>
      intro w
      refine ⟨by simp, fun σ => ?_, ?_⟩ <;> simp [value, sumContract]
    | succ n ih =>
      intro w
      have e : ∀ ω, (fun h => sumContract w s (ω :: h)) = sumContract (w + s ω) s := by
        intro ω
        funext h
        simp only [sumContract, List.map_cons, List.sum_cons]
        ring
      have e2 : ∀ a, Real.exp (M.r * M.ψ a) * ∑ ω, M.p a ω * (K ^ n * caraU M.r (w + s ω)) =
          K ^ n * Real.exp (-(M.r * w)) * M.utility s a := by
        intro a
        rw [utility_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have : caraU M.r (w + s ω) = Real.exp (-(M.r * w)) * caraU M.r (s ω) := by
          rw [show w + s ω = s ω - -w by ring, caraU_add]
          congr 2
          ring
        rw [this]
        ring
      have e3 : K ^ n * Real.exp (-(M.r * w)) * M.utility s M.star =
          K ^ (n + 1) * caraU M.r w := by
        have : M.utility s M.star = -K := by rw [hK, neg_neg]
        rw [this, caraU, pow_succ]
        ring
      refine ⟨pow_nonneg hK0 _, fun σ => ?_, ?_⟩
      · rw [← e3, value]
        have h1 : ∑ ω, M.p (σ []) ω * M.value n (fun h => sumContract w s (ω :: h))
            (fun h => σ (ω :: h)) ≤ ∑ ω, M.p (σ []) ω * (K ^ n * caraU M.r (w + s ω)) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (M.p_nonneg _ _)
          rw [e]
          exact (ih _).2.1 _
        refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
        rw [e2]
        exact mul_le_mul_of_nonneg_left (hs.1 _) (mul_nonneg (ih 0).1 (Real.exp_pos _).le)
      · rw [← e3, ← e2, equation_9_55]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [e, (ih _).2.2]
  obtain ⟨h0, h1, h2⟩ := key n w
  refine ⟨fun σ => by rw [h2]; exact h1 σ, ?_⟩
  rw [h2]
  have h3 : K ^ n ≤ 1 := pow_le_one₀ (by
    have := (key 1 0).1
    rwa [pow_one] at this) hK1
  have h4 : caraU M.r w < 0 := neg_neg_of_pos (Real.exp_pos _)
  nlinarith

/-- **The least expected transfer over `n` periods.** Let `s` be the only cheapest static contract.
Every feasible contract of the repeated model costs at least `w` plus `n` times the static cost, and
one that costs no more pays `w` plus the sum of the static transfers after every history. -/
theorem repeated_cost {s : Ω → ℝ} (hmin : ∀ t, M.StaticFeasible 0 t →
      M.mean s ≤ M.mean t ∧ (M.mean t ≤ M.mean s → t = s)) (n : ℕ) :
    ∀ (w : ℝ) (t : List Ω → ℝ), M.Feasible n w t →
      w + n * M.mean s ≤ M.expect n t M.always ∧
        (M.expect n t M.always ≤ w + n * M.mean s →
          ∀ h : List Ω, h.length = n → t h = sumContract w s h) := by
  induction n with
  | zero =>
    intro w t h
    have h1 : caraU M.r w ≤ caraU M.r (t []) := h.2
    have h2 := (caraU_strictMono M.r_pos).le_iff_le.1 h1
    refine ⟨by simpa [expect] using h2, fun h3 x hx => ?_⟩
    rw [List.length_eq_zero_iff.1 hx]
    have h4 : t [] ≤ w := by simpa [expect] using h3
    simp only [sumContract, List.map_nil, List.sum_nil, add_zero]
    exact le_antisymm h4 h2
  | succ n ih =>
    intro w t h
    obtain ⟨hs, hc⟩ := M.node h
    set w2 : Ω → ℝ := fun ω => M.certain (M.value n (fun h => t (ω :: h)) M.always) with hw2
    obtain ⟨h1, h2⟩ := hmin _ ((M.static_translation w w2).1 hs)
    rw [mean_sub] at h1 h2
    have h3 : ∀ ω, w2 ω + n * M.mean s ≤ M.expect n (fun h => t (ω :: h)) M.always := fun ω =>
      (ih _ _ (hc ω)).1
    have e1 : M.expect (n + 1) t M.always =
        ∑ ω, M.p M.star ω * M.expect n (fun h => t (ω :: h)) M.always := rfl
    have e2 : ∑ ω, M.p M.star ω * (w2 ω + n * M.mean s) = M.mean w2 + n * M.mean s := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.p_sum, one_mul, mean]
    have h4 : M.mean w2 + n * M.mean s ≤ M.expect (n + 1) t M.always := by
      rw [e1, ← e2]
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (M.p_nonneg _ _)
    push_cast
    refine ⟨by linarith, fun h5 x hx => ?_⟩
    have h6 := h2 (by linarith)
    cases x with
    | nil => simp at hx
    | cons ω y =>
      have h7 : M.expect n (fun h => t (ω :: h)) M.always ≤ w2 ω + n * M.mean s := by
        by_contra hcon
        push Not at hcon
        have : ∑ ω, M.p M.star ω * (w2 ω + n * M.mean s) < M.expect (n + 1) t M.always := by
          rw [e1]
          exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (M.p_nonneg _ _))
            ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left hcon (M.star_pos ω)⟩
        linarith
      have h8 := (ih _ _ (hc ω)).2 h7 y (by simpa using hx)
      have h9 : w2 ω - w = s ω := congrFun h6 ω
      rw [h8]
      simp only [sumContract, List.map_cons, List.sum_cons]
      linarith

theorem expect_sum (R : Ω → ℝ) (n : ℕ) :
    M.expect n (fun h => (h.map R).sum) M.always = n * M.mean R := by
  induction n with
  | zero => simp [expect]
  | succ n ih =>
    have e : M.expect (n + 1) (fun h => (h.map R).sum) M.always =
        ∑ ω, M.p M.star ω * M.expect n (fun h => R ω + (h.map R).sum) M.always := by
      simp only [expect, List.map_cons, List.sum_cons]
      rfl
    rw [e]
    simp only [expect_const_add, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.p_sum,
      one_mul, mean]
    push_cast
    ring

/-- **The optimal contract of the repeated model** (Laffont-Martimort, pp. 352-353), for any number
of periods and any finite number of outcomes. If `s` is feasible and the only cheapest contract of
the static model, a contract is optimal among all feasible contracts of the repeated model, with the
outside option `w`, iff after every history it pays `w` plus the sum of the static transfers. -/
theorem repeated_optimal {s : Ω → ℝ} (hs : M.StaticFeasible 0 s)
    (hmin : ∀ t, M.StaticFeasible 0 t →
      M.mean s ≤ M.mean t ∧ (M.mean t ≤ M.mean s → t = s)) (R : Ω → ℝ) (n : ℕ) (w : ℝ)
    (t : List Ω → ℝ) : IsBest (M.Feasible n w) (M.payoff R n) t ↔
      ∀ h : List Ω, h.length = n → t h = w + (h.map s).sum := by
  have hpay : ∀ t, M.payoff R n t = n * M.mean R - M.expect n t M.always := by
    intro t
    rw [payoff, expect_sub, expect_sum]
  have hsum : M.expect n (sumContract w s) M.always = w + n * M.mean s := by
    have : M.expect n (sumContract w s) M.always =
        M.expect n (fun h => w + (h.map s).sum) M.always := rfl
    rw [this, expect_const_add, expect_sum]
  have hfs := M.sumContract_feasible hs n w
  constructor
  · intro h
    refine (M.repeated_cost hmin n w t h.1).2 ?_
    have := h.2 _ hfs
    rw [hpay, hpay, hsum] at this
    linarith
  · intro h
    have hv : ∀ σ, M.value n t σ = M.value n (sumContract w s) σ := by
      intro σ
      rw [equation_9_54, equation_9_54]
      exact M.expect_congr n σ fun x hx => by rw [h x hx]; rfl
    have he : M.expect n t M.always = w + n * M.mean s := by
      rw [← hsum]
      exact M.expect_congr n _ h
    refine ⟨⟨fun σ => by rw [hv, hv]; exact hfs.1 σ, by rw [hv]; exact hfs.2⟩, fun t' ht' => ?_⟩
    rw [hpay, hpay, he]
    linarith [(M.repeated_cost hmin n w t' ht').1]

end StaticEffort

end Incentives.LimitsExtensions
