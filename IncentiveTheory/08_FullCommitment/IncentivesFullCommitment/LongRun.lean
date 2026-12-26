/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.Histories
import IncentivesMoralHazardConstraints.PromisedUtility

/-!
# The infinitely repeated relationship: the sequence problem

Laffont and Martimort, Section 8.4.6 (pp. 313-314). A long-term contract gives utility levels after
every finite history of outputs; the agent chooses effort after every history.

* `LongRun`: the technology, the discount factor and the cost `h` of utility on a convex set of
  levels. `ofUtility` is the model of a utility function of Chapter 4.
* `Contract`, `Effort`, `value`, `Implements`, `Feasible`, `IsOptimal`: the principal's problem,
  against **all** effort strategies of the agent and all contracts.
* `equation_8_57`, `equation_8_58`: the one-period constraints with the promised continuation
  utilities, derived from the sequence problem.
* `implements_of_oneShot`: the one-shot deviation principle.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- An infinitely repeated moral hazard relationship: the technology, the common discount factor and
the cost `h` of giving the agent a utility level, convex on the convex set of available levels. -/
structure LongRun where
  /-- The technology and the disutility of effort. -/
  B : Binary
  /-- The discount factor. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  /-- The transfer needed for a utility level. -/
  h : ℝ → ℝ
  /-- The available utility levels. -/
  levels : Set ℝ
  h_convex : ConvexOn ℝ levels h

/-- The infinitely repeated relationship with an agent of Chapter 4: `h` is his inverse utility. -/
def LongRun.ofUtility (B : Binary) (U : Utility) (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) : LongRun :=
  ⟨B, δ, h0, h1, U.h, U.levels, U.h_convex⟩

/-- A long-term contract in utility levels: after each history, the levels for the two outputs. -/
abbrev Contract := List Bool → Pair

/-- An effort strategy: an effort after each history. -/
abbrev Effort := List Bool → Bool

/-- High effort after every history. -/
def always : Effort := fun _ => true

namespace LongRun

variable (M : LongRun)

/-- The probability of a high output after each history under the strategy `e`. -/
def pr (e : Effort) : List Bool → ℝ := fun k => M.B.prob (e k)

/-- The agent's expected utility of the period after each history. -/
def flow (v : Contract) (e : Effort) : List Bool → ℝ :=
  fun k => (v k).mean (M.B.prob (e k)) - M.B.disutility (e k)

/-- The principal's expected payment of the period after each history. -/
def pay (v : Contract) (e : Effort) : List Bool → ℝ :=
  fun k => ((v k).map M.h).mean (M.B.prob (e k))

/-- The agent's intertemporal utility `E ∑ δⁿ (uₙ - ψ(eₙ))`. -/
noncomputable def value (v : Contract) (e : Effort) : ℝ := disc M.δ (M.pr e) (M.flow v e)

/-- The expected discounted payments. -/
noncomputable def cost (v : Contract) (e : Effort) : ℝ := disc M.δ (M.pr e) (M.pay v e)

/-- The principal's expected discounted profit from the returns `S`. -/
noncomputable def profit (S : Pair) (v : Contract) (e : Effort) : ℝ :=
  disc M.δ (M.pr e) fun k => S.mean (M.B.prob (e k)) - M.pay v e k

/-- The strategy `e` is a best reply to the contract `v` among **all** effort strategies with a
well-defined intertemporal utility. -/
def Implements (v : Contract) (e : Effort) : Prop :=
  Abs M.δ (M.pr e) (M.flow v e) ∧
    ∀ e', Abs M.δ (M.pr e') (M.flow v e') → M.value v e' ≤ M.value v e

/-- The contract `v` uses available levels, implements `e`, has a well-defined cost and promises the
agent at least `U`. -/
def Feasible (U : ℝ) (v : Contract) (e : Effort) : Prop :=
  (∀ k, (v k).InSet M.levels) ∧ M.Implements v e ∧ Abs M.δ (M.pr e) (M.pay v e) ∧ U ≤ M.value v e

/-- **The principal's problem** (Laffont-Martimort, pp. 313-314) as a sequence problem: `v` gives
the largest profit among **all** long-term contracts that induce high effort after every history and
promise the agent at least `U`. -/
def IsOptimal (S : Pair) (U : ℝ) (v : Contract) : Prop :=
  M.Feasible U v always ∧
    ∀ w, M.Feasible U w always → M.profit S w always ≤ M.profit S v always

/-- The utility that the contract promises after the history `k`: the state variable `U`. -/
noncomputable def promised (v : Contract) (k : List Bool) : ℝ := M.value (from' k v) always

variable {M} {v w : Contract} {e : Effort} {U : ℝ} {S : Pair}

theorem pr_isProb (e : Effort) : IsProb (M.pr e) := fun k =>
  ⟨(M.B.prob_mem (e k)).1, (M.B.prob_mem (e k)).2.le⟩

theorem pr_always : M.pr always = fun _ => M.B.p1 := by
  funext k; simp [pr, always, Binary.prob]

theorem pr_always_mem (k : List Bool) : 0 < M.pr always k ∧ M.pr always k < 1 := by
  rw [pr_always]; exact ⟨M.B.p1_pos, M.B.p1_lt_one⟩

theorem flow_always (v : Contract) (k : List Bool) :
    M.flow v always k = (v k).mean M.B.p1 - M.B.psi := by
  simp [flow, always, Binary.prob, Binary.disutility]

theorem pay_always (v : Contract) (k : List Bool) :
    M.pay v always k = ((v k).map M.h).mean M.B.p1 := by
  simp [pay, always, Binary.prob]

theorem one_sub_pos : 0 < 1 - M.δ := sub_pos.2 M.δ_lt_one

theorem profit_always (h : Abs M.δ (M.pr always) (M.pay v always)) :
    M.profit S v always = S.mean M.B.p1 / (1 - M.δ) - M.cost v always := by
  have e : (fun k => S.mean (M.B.prob (always k)) - M.pay v always k) =
      fun k => S.mean M.B.p1 - M.pay v always k := by
    funext k; simp [always, Binary.prob]
  unfold profit
  rw [e, disc_sub M.δ_pos.le (pr_isProb _) (abs_const M.δ_pos.le M.δ_lt_one _ _) h,
    disc_const M.δ_pos.le M.δ_lt_one]
  rfl

/-- With high effort after every history the returns are fixed, so that the optimal contract has
least cost. -/
theorem isOptimal_iff_cost : M.IsOptimal S U v ↔
    M.Feasible U v always ∧ ∀ w, M.Feasible U w always → M.cost v always ≤ M.cost w always := by
  refine and_congr_right fun hv => forall₂_congr fun w hw => ?_
  rw [profit_always hw.2.2.1, profit_always hv.2.2.1]
  constructor <;> intro h <;> linarith

/-- The agent's utility separated into the first period and the continuation. -/
theorem value_succ (h : Abs M.δ (M.pr e) (M.flow v e)) : M.value v e =
    M.flow v e [] + M.δ * (M.pr e [] * M.value (after true v) (after true e) +
      (1 - M.pr e []) * M.value (after false v) (after false e)) :=
  disc_succ M.δ_pos (pr_isProb e) h

theorem cost_succ (h : Abs M.δ (M.pr e) (M.pay v e)) : M.cost v e =
    M.pay v e [] + M.δ * (M.pr e [] * M.cost (after true v) (after true e) +
      (1 - M.pr e []) * M.cost (after false v) (after false e)) :=
  disc_succ M.δ_pos (pr_isProb e) h

theorem after_always (b : Bool) : after b always = always := rfl

theorem from'_always (k : List Bool) : from' k always = always := rfl

/-- The value of a strategy given by a first effort and a strategy for each first output. -/
theorem value_glue {b : Bool} {e1 e2 : Effort} (h1 : Abs M.δ (M.pr e1) (M.flow (after true v) e1))
    (h2 : Abs M.δ (M.pr e2) (M.flow (after false v) e2)) :
    Abs M.δ (M.pr (glue b e1 e2)) (M.flow v (glue b e1 e2)) ∧
      M.value v (glue b e1 e2) = (v []).mean (M.B.prob b) - M.B.disutility b +
        M.δ * (M.B.prob b * M.value (after true v) e1 +
          (1 - M.B.prob b) * M.value (after false v) e2) := by
  have hA : Abs M.δ (M.pr (glue b e1 e2)) (M.flow v (glue b e1 e2)) :=
    Abs.of_after (p := M.pr (glue b e1 e2)) (f := M.flow v (glue b e1 e2)) h1 h2
  exact ⟨hA, value_succ hA⟩

/-- The value of high effort separated into the first period and the continuation. -/
theorem value_always (h : Abs M.δ (M.pr always) (M.flow v always)) :
    Abs M.δ (M.pr always) (M.flow (after true v) always) ∧
      Abs M.δ (M.pr always) (M.flow (after false v) always) ∧
      M.value v always = (v []).mean M.B.p1 - M.B.psi +
        M.δ * (M.B.p1 * M.value (after true v) always +
          (1 - M.B.p1) * M.value (after false v) always) := by
  have h1 : Abs M.δ (after true (M.pr always)) (after true (M.flow v always)) :=
    h.after_true M.δ_pos (pr_isProb _) (pr_always_mem []).1
  have h2 : Abs M.δ (after false (M.pr always)) (after false (M.flow v always)) :=
    h.after_false M.δ_pos (pr_isProb _) (pr_always_mem []).2
  refine ⟨h1, h2, ?_⟩
  rw [value_succ h, flow_always, pr_always]
  rfl

/-- The cost under high effort separated into the first period and the continuation. -/
theorem cost_always (h : Abs M.δ (M.pr always) (M.pay v always)) :
    Abs M.δ (M.pr always) (M.pay (after true v) always) ∧
      Abs M.δ (M.pr always) (M.pay (after false v) always) ∧
      M.cost v always = ((v []).map M.h).mean M.B.p1 +
        M.δ * (M.B.p1 * M.cost (after true v) always +
          (1 - M.B.p1) * M.cost (after false v) always) := by
  have h1 : Abs M.δ (after true (M.pr always)) (after true (M.pay v always)) :=
    h.after_true M.δ_pos (pr_isProb _) (pr_always_mem []).1
  have h2 : Abs M.δ (after false (M.pr always)) (after false (M.pay v always)) :=
    h.after_false M.δ_pos (pr_isProb _) (pr_always_mem []).2
  refine ⟨h1, h2, ?_⟩
  rw [cost_succ h, pay_always, pr_always]
  rfl

/-- The continuation of a contract that implements high effort implements high effort. -/
theorem Implements.next (h : M.Implements v always) (b : Bool) :
    M.Implements (after b v) always := by
  have hp := M.B.p1_pos
  have hq := sub_pos.2 M.B.p1_lt_one
  have hδ := M.δ_pos
  obtain ⟨a1, a2, hv⟩ := value_always h.1
  cases b
  · refine ⟨a2, fun e' he' => ?_⟩
    obtain ⟨hA, g⟩ := value_glue (b := true) a1 he'
    have h3 := h.2 _ hA
    rw [g, hv] at h3
    simp only [Binary.prob, Binary.disutility, ↓reduceIte] at h3
    refine le_of_mul_le_mul_left ?_ (mul_pos hδ hq)
    linarith
  · refine ⟨a1, fun e' he' => ?_⟩
    obtain ⟨hA, g⟩ := value_glue (b := true) he' a2
    have h3 := h.2 _ hA
    rw [g, hv] at h3
    simp only [Binary.prob, Binary.disutility, ↓reduceIte] at h3
    refine le_of_mul_le_mul_left ?_ (mul_pos hδ hp)
    linarith

theorem Implements.later (h : M.Implements v always) (k : List Bool) :
    M.Implements (from' k v) always := by
  induction k generalizing v with
  | nil => exact h
  | cons b k ih =>
    have e : from' (b :: k) v = from' k (after b v) := rfl
    rw [e]
    exact ih (h.next b)

/-- Promises and the current levels: `U = π₁(ū + δŪ) + (1 - π₁)(u̲ + δU̲) - ψ`, the definition of
the state variable in (8.58). -/
theorem promised_eq (h : Abs M.δ (M.pr always) (M.flow v always)) (k : List Bool) :
    M.promised v k = M.B.p1 * ((v k).hi + M.δ * M.promised v (k ++ [true])) +
      (1 - M.B.p1) * ((v k).lo + M.δ * M.promised v (k ++ [false])) - M.B.psi := by
  have h1 : M.promised v k = M.flow v always k + M.δ * (M.pr always k * M.promised v (k ++ [true]) +
      (1 - M.pr always k) * M.promised v (k ++ [false])) :=
    disc_from' M.δ_pos pr_always_mem h k
  rw [h1, flow_always, pr_always, Pair.mean]; ring

/-- **(8.57)** (Laffont-Martimort, p. 314), derived: if high effort after every history is a best
strategy, then after every history the reward for success, continuation utilities included, is at
least `ψ / Δπ`. -/
theorem equation_8_57 (h : M.Implements v always) (k : List Bool) : M.B.psi / M.B.dp ≤
    ((v k).hi + M.δ * M.promised v (k ++ [true])) -
      ((v k).lo + M.δ * M.promised v (k ++ [false])) := by
  have hd := M.B.dp_pos
  have hdp : M.B.dp = M.B.p1 - M.B.p0 := rfl
  -- it is enough to deviate in one period
  have key : ∀ v : Contract, M.Implements v always → M.B.psi / M.B.dp ≤
      ((v []).hi + M.δ * M.value (after true v) always) -
        ((v []).lo + M.δ * M.value (after false v) always) := by
    intro v h
    obtain ⟨a1, a2, hv⟩ := value_always h.1
    obtain ⟨hA, g⟩ := value_glue (b := false) a1 a2
    have h4 := h.2 _ hA
    rw [g, hv] at h4
    simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte] at h4
    rw [div_le_iff₀ hd, hdp]
    simp only [Pair.mean] at h4
    linarith
  have h1 := key _ (h.later k)
  have e : ∀ b, after b (from' k v) =
      from' (k ++ [b]) v := fun b => by
    funext j; simp [after, from']
  have e2 : from' k v [] = v k := by
    simp [from']
  rw [e, e, e2] at h1
  exact h1

/-- **The one-shot deviation principle.** Let `W` be a system of promises consistent with the levels
`v`, whose discounted expected value vanishes under every strategy, and let the one-period
constraint (8.57) hold after every history. Then high effort after every history is a best strategy
among all strategies, and the contract is worth `W []`. -/
theorem implements_of_oneShot {W : List Bool → ℝ}
    (hA : Abs M.δ (M.pr always) (M.flow v always))
    (hW : ∀ k, W k = M.B.p1 * ((v k).hi + M.δ * W (k ++ [true])) +
      (1 - M.B.p1) * ((v k).lo + M.δ * W (k ++ [false])) - M.B.psi)
    (hIC : ∀ k, M.B.psi / M.B.dp ≤
      ((v k).hi + M.δ * W (k ++ [true])) - ((v k).lo + M.δ * W (k ++ [false])))
    (hlim : ∀ e, Filter.Tendsto (fun N => M.δ ^ N * expect N (M.pr e) W) Filter.atTop (nhds 0)) :
    M.Implements v always ∧ M.value v always = W [] := by
  have hd := M.B.dp_pos
  have hdp : M.B.dp = M.B.p1 - M.B.p0 := rfl
  have hval : M.value v always = W [] := by
    refine disc_eq_of_bellman M.δ_pos.le (pr_isProb _) hA (fun k => ?_) (hlim always)
    rw [flow_always, pr_always, hW k, Pair.mean]; ring
  refine ⟨⟨hA, fun e he => ?_⟩, hval⟩
  rw [hval]
  refine disc_le_of_bellman M.δ_pos.le (pr_isProb _) he (fun k => ?_) (hlim e)
  have h1 := hIC k
  rw [div_le_iff₀ hd, hdp] at h1
  rw [hW k]
  unfold flow pr
  cases e k <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte,
    Pair.mean]
  · linarith
  · exact le_of_eq (by ring)

/-- Promises that grow at most linearly vanish in discounted expected value. -/
theorem tendsto_of_linear {W : List Bool → ℝ} {a b : ℝ} (h : ∀ k, |W k| ≤ a + b * k.length)
    (e : Effort) :
    Filter.Tendsto (fun N => M.δ ^ N * expect N (M.pr e) W) Filter.atTop (nhds 0) :=
  (abs_of_linear M.δ_pos.le M.δ_lt_one (pr_isProb e) h).tendsto_zero M.δ_pos.le (pr_isProb e)

/-- **(8.58)** (Laffont-Martimort, p. 314): a feasible contract meets the participation constraint
of the recursive program with the promise `U`. -/
theorem equation_8_58 (h : M.Feasible U v always) :
    U ≤ M.B.p1 * ((v []).hi + M.δ * M.promised v [true]) +
      (1 - M.B.p1) * ((v []).lo + M.δ * M.promised v [false]) - M.B.psi := by
  have := promised_eq h.2.1.1 []
  simp only [List.nil_append] at this
  rw [← this]; exact h.2.2.2

/-- The continuation of a feasible contract is feasible for the utility it promises. -/
theorem Feasible.later (h : M.Feasible U v always) (k : List Bool) :
    M.Feasible (M.promised v k) (from' k v) always :=
  ⟨fun j => h.1 (k ++ j), h.2.1.later k,
    Abs.from' (p := M.pr always) M.δ_pos pr_always_mem h.2.2.1 k, le_rfl⟩

end LongRun

end Incentives.FullCommitment
