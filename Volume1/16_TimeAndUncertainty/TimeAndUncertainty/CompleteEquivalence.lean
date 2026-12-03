/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ReverseEquilibrium

/-!
# The complete-markets equilibrium equivalence

Kreps I, Proposition 16.12, pp. 412–413. Security prices are constructed from strictly
positive state prices by Lemma 16.11, and market-clearing portfolios are constructed
from Walrasian allocations. Completeness is required at every viable price system,
exactly as in the book.
-/

namespace Kreps.TimeAndUncertainty

open Module

variable {N S : Type*}

/-- Change security prices while holding dividends, trading opportunities and the tree fixed. -/
def reprice (A : Securities N S) (q : N → S → ℝ) : Securities N S := {A with price := q}

variable [Fintype N] [Fintype S]

omit [Fintype S] in
/-- Changing quoted prices leaves the present value of the specified dividends unchanged. -/
theorem futureDividendValue_reprice (T : EventTree N) (A : Securities N S)
    (q : N → S → ℝ) (π : N → ℝ) (n : N) (s : S) :
    futureDividendValue T (reprice A q) π n s = futureDividendValue T A π n s := rfl

/-- The present-value construction supplies viable prices for every financial security structure. -/
theorem presentValue_market (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    Viable (reprice A (presentValuePrice T A π)) ∧
      π ∈ PricingVectors (transferSpace (reprice A (presentValuePrice T A π))) := by
  apply lemma_16_11b T (reprice A (presentValuePrice T A π)) ht hπ
  intro n s _
  rfl

/-- The hypothesis of Proposition 16.12: the security structure is complete at every
viable price system, not just at a presupposed equilibrium. -/
def UniversallyComplete (A : Securities N S) : Prop :=
  ∀ q : N → S → ℝ, Viable (reprice A q) →
    finrank ℝ (transferSpace (reprice A q)) = Fintype.card N - 1

variable {K H : Type*} [Fintype K] [Fintype H] [Nonempty H]

/-- **Proposition 16.12:** the sets of EPPPE consumption allocations and Walrasian
consumption allocations coincide when every viable price system gives complete markets. -/
theorem proposition_16_12 (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hcomplete : UniversallyComplete A)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ}
    (hu : RegularConsumers u) :
    (∃ (q : N → S → ℝ) (r : N → K → ℝ) (y : H → N → S → ℝ),
      EPPPE (reprice A q) u e r x y) ↔
    ∃ p : N → K → ℝ, WalrasianExchange u e p x := by
  let : Nonempty N := ⟨T.root⟩
  constructor
  · rintro ⟨q, r, y, he⟩
    have hv := (proposition_16_8b (reprice A q)).1.mpr (epppe_noArbitrage he hu.2)
    obtain ⟨π, _, hp⟩ := proposition_16_9b he hu.2 (hcomplete q hv)
    exact ⟨fun n k => π n * r n k, hp⟩
  · rintro ⟨p, hp⟩
    let π : N → ℝ := fun _ => 1
    let q := presentValuePrice T A π
    have hπ : ∀ n, 0 < π n := fun _ => zero_lt_one
    obtain ⟨hv, hprices⟩ := presentValue_market T A ht hπ
    have hwal : WalrasianExchange u e (fun n k => π n * p n k) x := by
      simpa only [π, one_mul] using hp
    obtain ⟨y, hy⟩ := walrasian_to_epppe hprices (hcomplete q hv)
      hp.price_nonnegative hwal (fun h => (hu.1 h).2.2)
    exact ⟨q, p, y, hy⟩

end Kreps.TimeAndUncertainty
