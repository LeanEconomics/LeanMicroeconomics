/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Basic

/-!
# Welfare and coalition blocking in the exchange exercises

Kreps I, Problem 14.1, p. 355. These native definitions specialize the coalition
and welfare notions used in Chapter 15 to economies without firms. Their logical
clauses agree with `ParetoEfficient` and `definition_15_7` there; no later chapter
is imported. Blocking permits weak gains for all members and a strict gain for one.
-/

namespace Kreps.GeneralEquilibrium

variable {H : Type*} [Fintype H] {k : ℕ}

/-- Pareto efficiency among all socially feasible allocations, including disposal. -/
def ExchangeEfficient (E : Economy H Empty k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ y, SociallyFeasible E y →
    (∀ h, E.utility h (x h) ≤ E.utility h (y h)) →
      ∀ h, E.utility h (y h) ≤ E.utility h (x h)

/-- A pure-exchange coalition can redistribute its own aggregate endowment. -/
def ExchangeCoalitionFeasible (E : Economy H Empty k) (S : Finset H)
    (y : H → Fin k → ℝ) : Prop :=
  (∀ h ∈ S, y h ∈ E.consumption h) ∧
    ∀ i, (∑ h ∈ S, y h i) ≤ ∑ h ∈ S, E.endowment h i

/-- The exchange core excludes every weakly improving coalition with a strict gainer. -/
def ExchangeCore (E : Economy H Empty k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ S : Finset H, S.Nonempty → ∀ y,
    ExchangeCoalitionFeasible E S y → (∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h)) →
      ∀ h ∈ S, E.utility h (y h) ≤ E.utility h (x h)

/-- The grand coalition makes every core allocation Pareto efficient. -/
theorem exchangeCore_efficient {E : Economy H Empty k} {x} (hx : ExchangeCore E x) :
    ExchangeEfficient E x := by
  refine ⟨hx.1, fun y hy hw h => ?_⟩
  obtain ⟨hy, z, hz, hc⟩ := hy
  exact hx.2 Finset.univ ⟨h, Finset.mem_univ _⟩ y
    ⟨fun j _ => hy j, by simpa using hc⟩ (fun j _ => hw j) h (Finset.mem_univ _)

end Kreps.GeneralEquilibrium
