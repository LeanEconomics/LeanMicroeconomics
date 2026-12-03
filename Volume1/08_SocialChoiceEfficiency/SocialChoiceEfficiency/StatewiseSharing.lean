/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.Syndicates

/-!
# Solving the syndicate problem state by state

Kreps I, Proposition 8.12, p. 190. The proof first treats any finite sum of
state-separable objectives on a product of feasible sets, then specializes to
expected utility and the two resource-constraint formulations in the text.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S V : Type*} [Fintype H] [Fintype S]

omit [Fintype H] in
/-- Replacing one coordinate changes the sum by precisely that coordinate's difference. -/
theorem state_sum_update [DecidableEq S] (f : S → V → ℝ) (x : S → V) (s : S) (v : V) :
    (∑ t, f t (Function.update x s v t)) = (∑ t, f t (x t)) - f s (x s) + f s v := by
  have h1 := Finset.sum_erase_add (Finset.univ) (fun t => f t (x t)) (Finset.mem_univ s)
  have h2 := Finset.sum_erase_add (Finset.univ)
    (fun t => f t (Function.update x s v t)) (Finset.mem_univ s)
  have he : (∑ t ∈ Finset.univ.erase s, f t (Function.update x s v t)) =
      ∑ t ∈ Finset.univ.erase s, f t (x t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [he, Function.update_self] at h2
  linarith

omit [Fintype H] in
/-- A separable finite-sum objective is maximal exactly when each coordinate is maximal. -/
theorem separable_maximum_iff (C : S → Set V) (f : S → V → ℝ) {x : S → V}
    (hx : ∀ s, x s ∈ C s) :
    (∀ y : S → V, (∀ s, y s ∈ C s) → (∑ s, f s (y s)) ≤ ∑ s, f s (x s)) ↔
      ∀ s v, v ∈ C s → f s v ≤ f s (x s) := by
  classical
  constructor
  · intro hm s v hv
    have hf : ∀ t, Function.update x s v t ∈ C t := by
      intro t
      by_cases he : t = s
      · subst he
        simpa using hv
      · simpa [Function.update_of_ne he] using hx t
    have h := hm (Function.update x s v) hf
    rw [state_sum_update] at h
    linarith
  · intro hm y hy
    exact Finset.sum_le_sum fun s _ => hm s (y s) (hy s)

/-- Contribution of one state's consumption to social welfare. -/
def StateWelfare (U : H → ℝ → ℝ) (π : H → S → ℝ) (a : H → ℝ)
    (s : S) (v : H → ℝ) : ℝ := ∑ h, a h * π h s * U h (v h)

/-- Changing the order of summation yields the statewise welfare decomposition. -/
theorem syndicateWelfare_sum_states (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (a : H → ℝ) (x : SyndicateAllocation H S) :
    SyndicateWelfare U π a x = ∑ s, StateWelfare U π a s (x s) := by
  simp only [SyndicateWelfare, SyndicateUtility, StateWelfare, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

omit [Fintype S] in
/-- The two statewise constraint sets considered in the text. -/
def StateFeasible (w : ℝ) (nonnegativeNet : Prop) : Set (H → ℝ) :=
  {v | (∑ h, v h) ≤ w ∧ (nonnegativeNet → ∀ h, 0 ≤ v h)}

/-- **Proposition 8.12**, the global sharing problem is equivalent to all statewise problems. -/
theorem proposition_8_12 (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (a : H → ℝ) (nonnegativeNet : Prop) {x : SyndicateAllocation H S}
    (hx : ∀ s, x s ∈ StateFeasible (w s) nonnegativeNet) :
    (∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) nonnegativeNet) →
      SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) ↔
      ∀ s v, v ∈ StateFeasible (w s) nonnegativeNet →
        StateWelfare U π a s v ≤ StateWelfare U π a s (x s) := by
  simp_rw [syndicateWelfare_sum_states]
  exact separable_maximum_iff (fun s => StateFeasible (w s) nonnegativeNet)
    (StateWelfare U π a) hx

omit [Fintype S] in
/-- A common probability assessment multiplies each state objective by a positive constant. -/
theorem stateWelfare_common_probability (U : H → ℝ → ℝ) (π : S → ℝ)
    (a : H → ℝ) (s : S) (v : H → ℝ) :
    StateWelfare U (fun _ => π) a s v = π s * ∑ h, a h * U h (v h) := by
  simp only [StateWelfare, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- **Problem 8.10**, fixed-weight optimal allocations are invariant to common positive beliefs. -/
theorem common_beliefs_optimum_iff (w : S → ℝ) (U : H → ℝ → ℝ) (a : H → ℝ)
    (π ρ : S → ℝ) (hπ : ∀ s, 0 < π s) (hρ : ∀ s, 0 < ρ s)
    (nonnegativeNet : Prop) {x : SyndicateAllocation H S}
    (hx : ∀ s, x s ∈ StateFeasible (w s) nonnegativeNet) :
    (∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) nonnegativeNet) →
      SyndicateWelfare U (fun _ => π) a y ≤ SyndicateWelfare U (fun _ => π) a x) ↔
    (∀ y : SyndicateAllocation H S, (∀ s, y s ∈ StateFeasible (w s) nonnegativeNet) →
      SyndicateWelfare U (fun _ => ρ) a y ≤ SyndicateWelfare U (fun _ => ρ) a x) := by
  rw [proposition_8_12 w U (fun _ => π) a nonnegativeNet hx,
    proposition_8_12 w U (fun _ => ρ) a nonnegativeNet hx]
  simp_rw [stateWelfare_common_probability, mul_le_mul_iff_right₀ (hπ _),
    mul_le_mul_iff_right₀ (hρ _)]

end Kreps.SocialChoiceEfficiency
