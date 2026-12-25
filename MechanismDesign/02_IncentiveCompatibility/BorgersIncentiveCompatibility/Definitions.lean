/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Direct mechanisms for one agent

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 5.2-5.4 (pp. 95-99): the
setup with an arbitrary set `A` of alternatives, an arbitrary set `Θ` of types and the utility
`u a θ - t`; incentive compatibility, implementable decision rules, weak and cyclical monotonicity.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- **Definition 5.2** (Börgers, p. 96). The direct mechanism `(q, t)` is incentive-compatible:
no type gains by reporting another type. -/
def IsIncentiveCompatible (u : A → Θ → ℝ) (q : Θ → A) (t : Θ → ℝ) : Prop :=
  ∀ θ θ', u (q θ') θ - t θ' ≤ u (q θ) θ - t θ

/-- **Definition 5.3** (Börgers, p. 96). The decision rule `q` is implementable. -/
def Implementable (u : A → Θ → ℝ) (q : Θ → A) : Prop :=
  ∃ t : Θ → ℝ, IsIncentiveCompatible u q t

/-- **Definition 5.4** (Börgers, p. 97). The decision rule `q` is weakly monotone. -/
def WeaklyMonotone (u : A → Θ → ℝ) (q : Θ → A) : Prop :=
  ∀ θ₁ θ₂, u (q θ₁) θ₂ - u (q θ₂) θ₂ ≤ u (q θ₁) θ₁ - u (q θ₂) θ₁

/-- **Definition 5.5** (Börgers, p. 99). The decision rule `q` is cyclically monotone. The sequence
`θ 0, …, θ k` with `θ k = θ 0` is the book's sequence of length `k + 1`. -/
def CyclicallyMonotone (u : A → Θ → ℝ) (q : Θ → A) : Prop :=
  ∀ (k : ℕ) (θ : ℕ → Θ), θ k = θ 0 →
    ∑ i ∈ Finset.range k, (u (q (θ i)) (θ (i + 1)) - u (q (θ i)) (θ i)) ≤ 0

/-- Weak monotonicity in the form (5.7) of p. 99. -/
theorem weaklyMonotone_iff_sum {u : A → Θ → ℝ} {q : Θ → A} :
    WeaklyMonotone u q ↔ ∀ θ₁ θ₂,
      (u (q θ₁) θ₂ - u (q θ₁) θ₁) + (u (q θ₂) θ₁ - u (q θ₂) θ₂) ≤ 0 :=
  forall₂_congr fun _ _ => ⟨fun h => by linarith, fun h => by linarith⟩

end Borgers.IncentiveCompatibility
