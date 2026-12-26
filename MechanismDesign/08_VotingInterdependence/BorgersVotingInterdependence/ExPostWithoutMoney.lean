/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ex post incentive compatibility without money

Problem 9.6(c) of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 163). There are
two alternatives `a` and `b` and two agents. Agent `i` observes `θᵢ = (θᵢ_a, θᵢ_b)` in `[0, 1]²`;
his utility from `a` is `θ₁_a + θ₂_a` and his utility from `b` is `θᵢ_b`. There are no transfers.

`problem_9_c`: truth-telling is an ex post equilibrium of a deterministic direct mechanism if and
only if the mechanism is constant. The result holds for all types of the closed square, without
exceptions on its boundary.
-/

namespace Borgers.VotingInterdependence

/-- The type space `[0, 1]²` of Problem 9.6(c): the first component is the signal about the
alternative `a`, the second one the signal about `b`. -/
abbrev ExPostSquare := {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1}

/-- The utility in Problem 9.6(c) of an agent with own type `x` if the type of the other agent is
`y`; the outcome `true` is the alternative `a` and `false` is `b`. -/
def expostSquareUtility (o : Bool) (x y : ExPostSquare) : ℝ :=
  if o then x.1.1 + y.1.1 else x.1.2

/-- Truth-telling is an ex post equilibrium of the deterministic direct mechanism `f`: whatever the
type of the other agent, no agent gains by a false report if the other agent is truthful. -/
def IsExPostWithoutMoney (f : ExPostSquare → ExPostSquare → Bool) : Prop :=
  (∀ x x' y, expostSquareUtility (f x' y) x y ≤ expostSquareUtility (f x y) x y) ∧
    ∀ x y y', expostSquareUtility (f x y') y x ≤ expostSquareUtility (f x y) y x

/-- The step for one agent: if the choice reacts to the reports of either agent only in the
direction of his ex post preferences, then it does not react to the reports of the first agent. -/
theorem expost_square_step {f : ExPostSquare → ExPostSquare → Bool}
    (h1 : ∀ x x' y, f x y = true → f x' y = false →
      x.1.2 ≤ x.1.1 + y.1.1 ∧ x'.1.1 + y.1.1 ≤ x'.1.2)
    (h2 : ∀ x y y', f x y = true → f x y' = false →
      y.1.2 ≤ x.1.1 + y.1.1 ∧ x.1.1 + y'.1.1 ≤ y'.1.2)
    (x x' y : ExPostSquare) (hx : f x y = true) (hx' : f x' y = false) : False := by
  let p₁ : ExPostSquare := ⟨(1, 0), by norm_num, by norm_num⟩
  let p₀ : ExPostSquare := ⟨(0, 1), by norm_num, by norm_num⟩
  let z : ExPostSquare := ⟨(3 / 4, 1), by norm_num, by norm_num⟩
  let y₀ : ExPostSquare := ⟨(0, 1 / 2), by norm_num, by norm_num⟩
  let y₁ : ExPostSquare := ⟨(1 / 2, 3 / 4), by norm_num, by norm_num⟩
  have e1 : f p₁ y = true := by
    by_contra h
    have h3 := (h1 _ _ _ hx (Bool.eq_false_iff.2 h)).2
    simp only [p₁] at h3
    linarith [y.2.1.1]
  have e0 : f p₀ y = false := by
    rcases y.2.1.2.lt_or_eq with hy | hy
    · by_contra h
      have h3 := (h1 _ _ _ (Bool.eq_true_of_not_eq_false h) hx').1
      simp only [p₀] at h3
      linarith
    · have h3 := (h1 _ _ _ hx hx').2
      have e : x' = p₀ := by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · change x'.1.1 = 0
          linarith [x'.2.1.1, x'.2.2.2]
        · change x'.1.2 = 1
          linarith [x'.2.1.1, x'.2.2.2]
      rwa [← e]
  have g1 : ∀ w : ExPostSquare, w.1.1 < w.1.2 → 0 < w.1.1 ∨ w.1.2 < 1 → f p₁ w = true := by
    intro w _ hw
    by_contra h
    have h3 := (h2 _ _ _ e1 (Bool.eq_false_iff.2 h)).2
    simp only [p₁] at h3
    rcases hw with hw | hw
    · linarith [w.2.2.2]
    · linarith [w.2.1.1]
  have g0 : ∀ w : ExPostSquare, w.1.1 < w.1.2 → f p₀ w = false := by
    intro w hw
    by_contra h
    have h3 := (h2 _ _ _ (Bool.eq_true_of_not_eq_false h) e0).1
    simp only [p₀] at h3
    linarith
  have hy₀ : y₀.1.1 < y₀.1.2 := by norm_num [y₀]
  have hy₁ : y₁.1.1 < y₁.1.2 := by norm_num [y₁]
  have k0 : f z y₀ = false := by
    by_contra h
    have h3 := (h1 _ _ _ (Bool.eq_true_of_not_eq_false h) (g0 y₀ hy₀)).1
    norm_num [z, y₀] at h3
  have k1 : f z y₁ = true := by
    by_contra h
    have h3 := (h1 _ _ _ (g1 y₁ hy₁ (Or.inl (by norm_num [y₁]))) (Bool.eq_false_iff.2 h)).2
    norm_num [z, y₁] at h3
  have h3 := (h2 _ _ _ k1 k0).2
  norm_num [z, y₀] at h3

/-- **Problem 9.6(c)** (Börgers, p. 163): truth-telling is an ex post equilibrium of a deterministic
direct mechanism without transfers if and only if the mechanism chooses the same alternative for
all types. -/
theorem problem_9_c (f : ExPostSquare → ExPostSquare → Bool) :
    IsExPostWithoutMoney f ↔ ∃ o, ∀ x y, f x y = o := by
  constructor
  · rintro ⟨h1, h2⟩
    have k1 : ∀ x x' y, f x y = true → f x' y = false →
        x.1.2 ≤ x.1.1 + y.1.1 ∧ x'.1.1 + y.1.1 ≤ x'.1.2 := by
      intro x x' y hx hx'
      have e1 := h1 x x' y
      have e2 := h1 x' x y
      rw [hx, hx'] at e1 e2
      simpa [expostSquareUtility] using And.intro e1 e2
    have k2 : ∀ x y y', f x y = true → f x y' = false →
        y.1.2 ≤ x.1.1 + y.1.1 ∧ x.1.1 + y'.1.1 ≤ y'.1.2 := by
      intro x y y' hx hx'
      have e1 := h2 x y y'
      have e2 := h2 x y' y
      rw [hx, hx'] at e1 e2
      simp only [expostSquareUtility, Bool.false_eq_true, ↓reduceIte] at e1 e2
      exact ⟨by linarith, by linarith⟩
    have s1 : ∀ x x' y, f x y = f x' y := by
      intro x x' y
      by_contra h
      rcases Bool.eq_false_or_eq_true (f x y) with hx | hx <;>
        rcases Bool.eq_false_or_eq_true (f x' y) with hx' | hx'
      · exact h (hx.trans hx'.symm)
      · exact expost_square_step k1 k2 x x' y hx hx'
      · exact expost_square_step k1 k2 x' x y hx' hx
      · exact h (hx.trans hx'.symm)
    have s2 : ∀ x y y', f x y = f x y' := by
      have k1' : ∀ x x' y, f y x = true → f y x' = false →
          x.1.2 ≤ x.1.1 + y.1.1 ∧ x'.1.1 + y.1.1 ≤ x'.1.2 := by
        intro x x' y hx hx'
        have := k2 y x x' hx hx'
        exact ⟨by linarith, by linarith⟩
      have k2' : ∀ x y y', f y x = true → f y' x = false →
          y.1.2 ≤ x.1.1 + y.1.1 ∧ x.1.1 + y'.1.1 ≤ y'.1.2 := by
        intro x y y' hx hx'
        have := k1 y y' x hx hx'
        exact ⟨by linarith, by linarith⟩
      intro x y y'
      by_contra h
      rcases Bool.eq_false_or_eq_true (f x y) with hx | hx <;>
        rcases Bool.eq_false_or_eq_true (f x y') with hx' | hx'
      · exact h (hx.trans hx'.symm)
      · exact expost_square_step (f := fun y x => f x y) k1' k2' y y' x hx hx'
      · exact expost_square_step (f := fun y x => f x y) k1' k2' y' y x hx' hx
      · exact h (hx.trans hx'.symm)
    let o : ExPostSquare := ⟨(0, 0), by norm_num, by norm_num⟩
    exact ⟨f o o, fun x y => (s1 x o y).trans (s2 o y o)⟩
  · rintro ⟨o, ho⟩
    exact ⟨fun x x' y => by rw [ho, ho], fun x y y' => by rw [ho, ho]⟩

end Borgers.VotingInterdependence
