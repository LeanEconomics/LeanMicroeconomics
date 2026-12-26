/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Satisficing behaviour (Section 9.8.2)

Laffont and Martimort, p. 361. The agent looks only at the contracts next to his current one, and
moves if one of them is better. The section has three types; the results below hold for any finite
number.

* `OrderedMenu`: a menu ordered by output, incentive compatible for all types, (9.86)-(9.91), with
  the Spence-Mirrlees property.
* `OrderedMenu.claim_9_single_peaked`: payoffs increase towards the agent's own contract.
* `OrderedMenu.claim_9_satisficing`: from any starting point the agent reaches the best payoff in
  the menu.
* `claim_9_tatonnement_linear`: the computation of the text for linear costs and three types.
* `claim_9_satisficing_stuck`: without the Spence-Mirrlees property the agent can get stuck.
-/

namespace Incentives.LimitsExtensions

/-- **An ordered menu**, (9.86)-(9.91) (Laffont-Martimort, p. 361): the contracts `(t k, q k)` and
the types `k` with the cost functions `C k`, for `k = 0, …, N`; larger `k` means less efficient and
a lower output. `spence_mirrlees` says that less efficient types have larger marginal costs. -/
structure OrderedMenu where
  /-- The index of the last type. -/
  N : ℕ
  /-- The transfers. -/
  t : ℕ → ℝ
  /-- The outputs. -/
  q : ℕ → ℝ
  /-- The cost functions. -/
  C : ℕ → ℝ → ℝ
  q_nonneg : ∀ k, k ≤ N → 0 ≤ q k
  ordered : ∀ i j, i < j → j ≤ N → q j < q i
  incentive : ∀ i k, i ≤ N → k ≤ N → t i - C i (q i) ≥ t k - C i (q k)
  spence_mirrlees : ∀ i j, i < j → j ≤ N → ∀ x y, 0 ≤ x → x < y → C i y - C i x < C j y - C j x

/-- One step of the search with the payoffs `U` over the contracts `0, …, N`: from `x` the agent
moves to a contract `y` next to it if it is strictly better. -/
def LocalMove (N : ℕ) (U : ℕ → ℝ) (x y : ℕ) : Prop :=
  (y = x + 1 ∨ x = y + 1) ∧ y ≤ N ∧ U x < U y

/-- A path of the search: at every date the agent moves to a better contract next to the current
one, or stays if there is none. The menu does not change during the search (footnote 26). -/
def SearchPath (N : ℕ) (U : ℕ → ℝ) (x : ℕ → ℕ) : Prop :=
  x 0 ≤ N ∧ ∀ n, LocalMove N U (x n) (x (n + 1)) ∨
    (x (n + 1) = x n ∧ ∀ y, ¬LocalMove N U (x n) y)

namespace OrderedMenu

variable (M : OrderedMenu)

/-- The payoff of the type `j` from the contract `k`. -/
def payoff (j k : ℕ) : ℝ := M.t k - M.C j (M.q k)

/-- **Payoffs increase towards the own contract** (Laffont-Martimort, p. 361): "he will move in the
right direction". The payoff of the type `j` increases strictly with each step towards `j`, except
possibly for the last one, where it does not decrease. -/
theorem claim_9_single_peaked {j k : ℕ} (hj : j ≤ M.N) :
    (k + 1 < j → M.payoff j k < M.payoff j (k + 1)) ∧
      (k + 1 = j → M.payoff j k ≤ M.payoff j (k + 1)) ∧
      (j < k → k + 1 ≤ M.N → M.payoff j (k + 1) < M.payoff j k) ∧
      (j = k → k + 1 ≤ M.N → M.payoff j (k + 1) ≤ M.payoff j k) := by
  unfold payoff
  refine ⟨fun h => ?_, fun h => ?_, fun h hN => ?_, fun h hN => ?_⟩
  · have h1 := M.incentive (k + 1) k (by omega) (by omega)
    have h2 := M.spence_mirrlees (k + 1) j h hj _ _ (M.q_nonneg (k + 1) (by omega))
      (M.ordered k (k + 1) (by omega) (by omega))
    linarith
  · subst h
    exact M.incentive (k + 1) k hj (by omega)
  · have h1 := M.incentive k (k + 1) (by omega) hN
    have h2 := M.spence_mirrlees j k h (by omega) _ _ (M.q_nonneg (k + 1) hN)
      (M.ordered k (k + 1) (by omega) hN)
    linarith
  · subst h
    exact M.incentive j (j + 1) hj hN

/-- **Satisficing agents reach the optimum** (Laffont-Martimort, p. 361). Whatever the initial
contract, after at most `N` steps the agent of type `j` has the best payoff in the menu, that of his
own contract. -/
theorem claim_9_satisficing {j : ℕ} (hj : j ≤ M.N) {x : ℕ → ℕ}
    (hx : SearchPath M.N (M.payoff j) x) {n : ℕ} (hn : M.N ≤ n) :
    M.payoff j (x n) = M.payoff j j ∧ ∀ k, k ≤ M.N → M.payoff j k ≤ M.payoff j (x n) := by
  have hbest : ∀ k, k ≤ M.N → M.payoff j k ≤ M.payoff j j := fun k hk => M.incentive j k hj hk
  have key : ∀ n, x n ≤ M.N ∧ (M.payoff j (x n) = M.payoff j j ∨
      ((x n ≤ j ∧ j - x n + n ≤ M.N) ∨ (j ≤ x n ∧ x n - j + n ≤ M.N))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx.1, Or.inr ?_⟩
      have := hx.1
      omega
    | succ n ih =>
      obtain ⟨hN, ih⟩ := ih
      have hN' : x (n + 1) ≤ M.N := by
        rcases hx.2 n with h | h
        · exact h.2.1
        · rw [h.1]; exact hN
      refine ⟨hN', ?_⟩
      by_cases hmax : M.payoff j (x n) = M.payoff j j
      · left
        rcases hx.2 n with h | h
        · have := hbest _ hN'
          have := h.2.2
          linarith
        · rw [h.1]; exact hmax
      · have ih := ih.resolve_left hmax
        have hne : x n ≠ j := fun h => hmax (by rw [h])
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hs := M.claim_9_single_peaked (k := x n) hj
          rcases hx.2 n with h | h
          · rcases h.1 with h1 | h1
            · right; omega
            · have h2 := (M.claim_9_single_peaked (k := x (n + 1)) hj).1 (by omega)
              rw [← h1] at h2
              exact absurd h.2.2 h2.not_gt
          · left
            have h1 : ¬M.payoff j (x n) < M.payoff j (x n + 1) := fun h2 =>
              h.2 (x n + 1) ⟨Or.inl rfl, by omega, h2⟩
            have h3 : x n + 1 = j := by
              by_contra h4
              exact h1 (hs.1 (by omega))
            rw [h3] at h1
            rw [h.1]
            exact le_antisymm (hbest _ hN) (not_lt.1 h1)
        · obtain ⟨m, hm⟩ : ∃ m, x n = m + 1 := ⟨x n - 1, by omega⟩
          have hs := M.claim_9_single_peaked (k := m) hj
          rcases hx.2 n with h | h
          · rcases h.1 with h1 | h1
            · have h2 := (M.claim_9_single_peaked (k := x n) hj).2.2.1 hgt (by omega)
              rw [← h1] at h2
              exact absurd h.2.2 h2.not_gt
            · right; omega
          · left
            have h1 : ¬M.payoff j (x n) < M.payoff j m := fun h2 =>
              h.2 m ⟨Or.inr hm, by omega, h2⟩
            have h3 : m = j := by
              by_contra h4
              refine h1 ?_
              rw [hm]
              exact hs.2.2.1 (by omega) (by omega)
            rw [h3] at h1
            rw [h.1]
            exact le_antisymm (hbest _ hN) (not_lt.1 h1)
  have h := key n
  have h1 : M.payoff j (x n) = M.payoff j j := by
    rcases h.2 with h2 | h2
    · exact h2
    · have : x n = j := by omega
      rw [this]
  exact ⟨h1, fun k hk => by rw [h1]; exact hbest k hk⟩

/-- An instance: three types with the costs `(k + 1) q`, the outputs `3 - k` and transfers for which
every less efficient neighbour's contract leaves the more efficient type indifferent. -/
noncomputable def satisficingMenu : OrderedMenu where
  N := 2
  t := fun k => if k = 0 then 6 else if k = 1 then 5 else 3
  q := fun k => 3 - k
  C := fun k x => (k + 1) * x
  q_nonneg := fun k hk => by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  ordered := fun i j h _ => by
    have : (i : ℝ) < j := by exact_mod_cast h
    linarith
  incentive := fun i k hi hk => by interval_cases i <;> interval_cases k <;> norm_num
  spence_mirrlees := fun i j h _ x y _ hxy => by
    have : (i : ℝ) < j := by exact_mod_cast h
    nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 hxy)]

end OrderedMenu

/-- **The computation for linear costs** (Laffont-Martimort, p. 361), with the types `θ₁, θ₂ < θ₃`,
where `Δθ = θ₃ - θ₂`. The type `θ₃` weakly prefers the middle contract to the first one iff
`t₂ - θ₂ q₂ ≥ t₁ - θ₂ q₁ + Δθ (q₂ - q₁)`; this follows from `q₂ ≤ q₁` and the incentive
constraint of the type `θ₂`; and he prefers his own contract to the middle one by his own
constraint. -/
theorem claim_9_tatonnement_linear {θ2 θ3 t1 t2 t3 q1 q2 q3 : ℝ} (hθ : θ2 < θ3) (hq : q2 ≤ q1)
    (h2 : t2 - θ2 * q2 ≥ t1 - θ2 * q1) (h3 : t3 - θ3 * q3 ≥ t2 - θ3 * q2) :
    (t2 - θ3 * q2 ≥ t1 - θ3 * q1 ↔ t2 - θ2 * q2 ≥ t1 - θ2 * q1 + (θ3 - θ2) * (q2 - q1)) ∧
      t3 - θ3 * q3 ≥ t2 - θ3 * q2 ∧ t2 - θ3 * q2 ≥ t1 - θ3 * q1 := by
  have h := mul_nonneg (sub_pos.2 hθ).le (sub_nonneg.2 hq)
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, h3, by linarith⟩

/-- **Without the Spence-Mirrlees property the agent may get stuck** (Laffont-Martimort, p. 361).
The outputs are `2, 1, 0`, the transfers `5, 1, 0`, and the costs `q`, `max (q/2) (9q/2 - 4)` and `3
q`. All incentive constraints hold; but the least efficient type, starting from the first contract,
finds the middle contract worse and never reaches his own contract, which is the best one for him.
-/
theorem claim_9_satisficing_stuck :
    let t : ℕ → ℝ := fun k => if k = 0 then 5 else if k = 1 then 1 else 0
    let q : ℕ → ℝ := fun k => if k = 0 then 2 else if k = 1 then 1 else 0
    let C : ℕ → ℝ → ℝ := fun k x =>
      if k = 0 then x else if k = 1 then max (x / 2) (9 * x / 2 - 4) else 3 * x
    (∀ i k, i ≤ 2 → k ≤ 2 → t i - C i (q i) ≥ t k - C i (q k)) ∧
      SearchPath 2 (fun k => t k - C 2 (q k)) (fun _ => 0) ∧
      t 0 - C 2 (q 0) < t 2 - C 2 (q 2) := by
  intro t q C
  refine ⟨fun i k hi hk => ?_, ⟨by norm_num, fun n => Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
  · interval_cases i <;> interval_cases k <;> norm_num [t, q, C]
  · rintro y ⟨h1, h2, h3⟩
    have h1 : y = 0 + 1 ∨ 0 = y + 1 := h1
    have hy : y = 1 := by omega
    subst hy
    norm_num [t, q, C] at h3
  · norm_num [t, q, C]

end Incentives.LimitsExtensions
