/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.CompleteEquivalence
import TimeAndUncertainty.FuturesEquilibria

/-!
# Securities paying wheat and normalized complete-market equilibria

Kreps I, §16.5, pp. 418–420. Real dividends are valued at the current wheat price.
Normalizing that price to one recovers the financial budget exactly. The reverse
equilibrium construction uses the contingent wheat prices as state prices, as required
on p. 419; it does not retain the financial proof's arbitrary unit state prices.
-/

namespace Kreps.TimeAndUncertainty

variable {N S K H : Type*}

/-- Cash value of wheat dividends at the spot prices, keeping all other security data. -/
def realDividendMarket (A : Securities N S) (r : N → K → ℝ) (w : K) : Securities N S :=
  { A with dividend := fun n s => r n w * A.dividend n s }

/-- At unit wheat prices the real-dividend budget is exactly the financial budget. -/
theorem realDividendMarket_normalized (A : Securities N S) {r : N → K → ℝ} {w : K}
    (hr : ∀ n, r n w = 1) : realDividendMarket A r w = A := by
  cases A
  simp only [realDividendMarket, hr, one_mul]

variable [Fintype S] [Fintype K] [Fintype H]

/-- Section 16.5's EPPPE: wheat dividends valued in spot markets, with wheat as numeraire. -/
def RealEPPPE (A : Securities N S) (w : K) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ) (x : H → N → K → ℝ)
    (y : H → N → S → ℝ) : Prop :=
  (∀ n, r n w = 1) ∧ EPPPE (realDividendMarket A r w) u e r x y

/-- Normalization preserves every feasibility, optimality and clearing clause. -/
theorem realEPPPE_iff (A : Securities N S) (w : K) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ) (x : H → N → K → ℝ)
    (y : H → N → S → ℝ) :
    RealEPPPE A w u e r x y ↔ (∀ n, r n w = 1) ∧ EPPPE A u e r x y := by
  constructor
  · rintro ⟨hr, he⟩
    exact ⟨hr, (realDividendMarket_normalized A hr) ▸ he⟩
  · rintro ⟨hr, he⟩
    exact ⟨hr, (realDividendMarket_normalized A hr).symm ▸ he⟩

variable [Fintype N]

omit [Fintype K] [Fintype N] in
/-- Under normalized spot prices the all-at-once wheat price equals its state price. -/
theorem real_contingent_wheat_price (π : N → ℝ) {r : N → K → ℝ} {w : K}
    (hr : ∀ n, r n w = 1) (n : N) : π n * r n w = π n := by
  rw [hr n, mul_one]

/-- The specific repair of Proposition 16.12 on p. 419: state prices are contingent
wheat prices, spot prices are their ratios, and security prices are present values. -/
theorem walrasian_to_realEPPPE [Nonempty H] (T : EventTree (Option N))
    (A : Securities (Option N) S) (ht : A.predecessor = T.predecessor)
    (hc : UniversallyComplete A) {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (hu : WheatRegularConsumers w u) (he : WalrasianExchange u e p x) :
    ∃ y, RealEPPPE (reprice A (presentValuePrice T A (fun n => p n w))) w u e
      (fun n k => p n k / p n w) x y := by
  have hw : ∀ n, 0 < p n w := walrasian_wheat_positive he hu.2
  obtain ⟨hv, hπ⟩ := presentValue_market T A ht hw
  have hp : (fun n k => p n w * (p n k / p n w)) = p := by
    funext n k
    field_simp [(hw n).ne']
  have hwal : WalrasianExchange u e (fun n k => p n w * (p n k / p n w)) x := by
    rw [hp]
    exact he
  obtain ⟨y, hy⟩ := walrasian_to_epppe hπ (hc _ hv)
    (fun n k => div_nonneg (he.price_nonnegative n k) (hw n).le)
    hwal (fun h => (hu.1 h).2.2)
  refine ⟨y, (realEPPPE_iff _ _ _ _ _ _ _).mpr ⟨?_, hy⟩⟩
  intro n
  exact div_self (hw n).ne'

/-- Proposition 16.12 remains valid for real dividends under Assumption 16.1,
including the required unit-wheat normalization of every contingency spot market. -/
theorem real_complete_equivalence [Nonempty H] (T : EventTree (Option N))
    (A : Securities (Option N) S) (ht : A.predecessor = T.predecessor)
    (hc : UniversallyComplete A) {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} (hu : WheatRegularConsumers w u) :
    (∃ (q : Option N → S → ℝ) (r : Option N → K → ℝ) (y : H → Option N → S → ℝ),
      RealEPPPE (reprice A q) w u e r x y) ↔
      ∃ p : Option N → K → ℝ, WalrasianExchange u e p x := by
  constructor
  · rintro ⟨q, r, y, he⟩
    exact (proposition_16_12 T A ht hc (wheatRegularConsumers_regular hu)).mp
      ⟨q, r, y, ((realEPPPE_iff _ _ _ _ _ _ _).mp he).2⟩
  · rintro ⟨p, hp⟩
    obtain ⟨y, hy⟩ := walrasian_to_realEPPPE T A ht hc hu hp
    exact ⟨_, _, y, hy⟩

end Kreps.TimeAndUncertainty
