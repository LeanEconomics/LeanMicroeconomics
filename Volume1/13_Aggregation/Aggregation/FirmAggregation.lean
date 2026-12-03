/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.Production.Aggregation

/-!
# Aggregation of firms

Kreps, Chapter 13, Proposition 13.1, pp. 308–309. The local MWG production foundation
proves the unrestricted finite aggregation identity, including infinite supremal profits.
-/

namespace Kreps.Aggregation

open Production

/-- **Proposition 13.1(a)** (Kreps, pp. 308–309). Supremal profits add, with `+∞` allowed.
Nonempty production sets exclude undefined combinations of infinite profits. -/
theorem proposition_13_1_a {L J : ℕ} {Y : Fin J → Set (Fin L → ℝ)}
    (hne : ∀ j, (Y j).Nonempty) (p : Fin L → ℝ) :
    profitFn (aggSet Y) p = ∑ j, profitFn (Y j) p :=
  proposition_5_E_1_i hne p

/-- **Proposition 13.1(b)** (Kreps, pp. 308–309). Aggregate maximizers are precisely
sums of individual maximizers. Neither convexity nor attainment is assumed. -/
theorem proposition_13_1_b {L J : ℕ} (Y : Fin J → Set (Fin L → ℝ)) (p : Fin L → ℝ) :
    supply (aggSet Y) p = aggSupply Y p :=
  proposition_5_E_1_ii Y p

/-- The attainment assertion in **Proposition 13.1** (Kreps, p. 309): aggregate profit
is attained if and only if every individual firm's profit is attained. -/
theorem proposition_13_1_attainment {L J : ℕ} (Y : Fin J → Set (Fin L → ℝ))
    (p : Fin L → ℝ) :
    (supply (aggSet Y) p).Nonempty ↔ ∀ j, (supply (Y j) p).Nonempty := by
  rw [proposition_13_1_b]
  constructor
  · rintro ⟨_, ys, hys, _⟩ j
    exact ⟨ys j, hys j⟩
  · intro h
    classical
    exact ⟨∑ j, (h j).some, fun j => (h j).some, fun j => (h j).some_mem, rfl⟩

end Kreps.Aggregation
