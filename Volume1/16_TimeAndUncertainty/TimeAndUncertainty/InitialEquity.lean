/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ReverseEquilibrium

/-!
# Initial ownership, actual equity trades and redundant securities

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436. Equity differs from
zero-supply securities: initial shares are inherited at the root and actual
holdings sum to one. Subtracting the initial ownership baseline converts actual
legitimate equity trades into the existing transfer model. Actual cash receipts
split into baseline dividends and zero-value trading transfers. The full value
of legitimate equity receipts is therefore the value of initial ownership.

A separate construction adjoins fairly priced securities to an exogenous
complete market and proves exact equality of transfer spaces. No completeness
assumption about the enlarged market is introduced. These identities support,
but do not by themselves complete, the general dynamic firms theorem.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype H]

/-- Combine the exogenous market and an additional security family on the same predecessor
structure. -/
def adjoinSecurities (A : Securities N S) (B : Securities N F) : Securities N (S ⊕ F) where
  predecessor := A.predecessor
  trades n := Sum.elim (A.trades n) (B.trades n)
  price n := Sum.elim (A.price n) (B.price n)
  dividend n := Sum.elim (A.dividend n) (B.dividend n)

omit [Fintype N] [Fintype S] [Fintype F] in
/-- A joint portfolio is legitimate exactly when both component portfolios are legitimate. -/
theorem adjoinSecurities_legitimate (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) (y : N → S ⊕ F → ℝ) :
    Legitimate (adjoinSecurities A B) y ↔
      Legitimate A (fun n s => y n (.inl s)) ∧ Legitimate B (fun n f => y n (.inr f)) := by
  simp only [Legitimate, adjoinSecurities, inherited, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    forall_and, ht]

omit [Fintype N] in
/-- Actual cash transfers split additively across the two security families. -/
theorem adjoinSecurities_transfer (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) (y : N → S ⊕ F → ℝ) :
    transfer (adjoinSecurities A B) y =
      transfer A (fun n s => y n (.inl s)) + transfer B (fun n f => y n (.inr f)) := by
  funext n
  simp [transfer, adjoinSecurities, inherited, ht, Fintype.sum_sum_type]

/-- One state-price vector pricing both families prices every legitimate combined portfolio. -/
theorem adjoinSecurities_pricing (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B)) :
    π ∈ PricingVectors (transferSpace (adjoinSecurities A B)) := by
  refine ⟨hA.1, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ _).mp hz
  have hleg := (adjoinSecurities_legitimate A B ht y).mp hy
  rw [adjoinSecurities_transfer A B ht, dotProduct_add]
  rw [hA.2 _ ((mem_transferSpace _ _).mpr ⟨_, hleg.1, rfl⟩),
    hB.2 _ ((mem_transferSpace _ _).mpr ⟨_, hleg.2, rfl⟩), add_zero]

/-- Adding fairly priced securities to an already complete exogenous market preserves its
transfer space exactly. -/
theorem adjoinSecurities_complete [Nonempty N] (A : Securities N S) (B : Securities N F)
    (ht : B.predecessor = A.predecessor) {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) :
    transferSpace (adjoinSecurities A B) = transferSpace A := by
  apply le_antisymm
  · intro z hz
    exact (complete_mem_iff hA hd z).mpr ((adjoinSecurities_pricing A B ht hA hB).2 z hz)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ _).mp hz
    let v : N → S ⊕ F → ℝ := fun n => Sum.elim (y n) 0
    refine (mem_transferSpace _ _).mpr ⟨v, ?_, ?_⟩
    · apply (adjoinSecurities_legitimate A B ht v).mpr
      exact ⟨hy, legitimate_zero B⟩
    · rw [adjoinSecurities_transfer A B ht]
      change transfer A y + transfer B 0 = transfer A y
      have hz : transfer B 0 = 0 := (transferLinear B).map_zero
      rw [hz, add_zero]

/-- Shares held at the start of a contingency, using initial ownership when there is no
predecessor. -/
def initialEquityInherited (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) (n : N) (f : F) : ℝ :=
  (B.predecessor n).elim (initial f) (fun m => y m f)

/-- Actual equity holdings can change only when the firm's shares trade, with initial ownership
included. -/
def LegitimateEquity (B : Securities N F) (initial : F → ℝ) (y : N → F → ℝ) : Prop :=
  ∀ n f, ¬ B.trades n f → y n f = initialEquityInherited B initial y n f

/-- Actual equity cash receipts: inherited shares collect dividends and liquidation proceeds,
and final holdings are purchased at the current quote. -/
noncomputable def initialEquityCash (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) (n : N) : ℝ :=
  ∑ f, (initialEquityInherited B initial y n f * (B.price n f + B.dividend n f) -
    y n f * B.price n f)

omit [Fintype N] [Fintype F] in
/-- Subtracting the initial ownership baseline gives exactly the existing zero-endowment
legitimate-portfolio condition. -/
theorem legitimateEquity_iff (B : Securities N F) (initial : F → ℝ) (y : N → F → ℝ) :
    LegitimateEquity B initial y ↔ Legitimate B (fun n f => y n f - initial f) := by
  constructor
  · intro h n f hn
    have he := h n f hn
    dsimp [initialEquityInherited] at he
    dsimp [inherited]
    cases hp : B.predecessor n <;> simp only [hp, Option.elim_none, Option.elim_some] at he ⊢ <;>
      linarith
  · intro h n f hn
    have he := h n f hn
    dsimp [inherited] at he
    dsimp [initialEquityInherited]
    cases hp : B.predecessor n <;> simp only [hp, Option.elim_none, Option.elim_some] at he ⊢ <;>
      linarith

omit [Fintype N] in
/-- Equity cash receipts equal baseline initial-share dividends plus the cash transfer from
deviations in holdings. -/
theorem initialEquityCash_decomposition (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) (n : N) :
    initialEquityCash B initial y n = (∑ f, initial f * B.dividend n f) +
      transfer B (fun m f => y m f - initial f) n := by
  simp only [initialEquityCash, transfer, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  dsimp [initialEquityInherited, inherited]
  cases B.predecessor n <;> simp only [Option.elim_none, Option.elim_some] <;> ring

/-- At fair prices, the present value of any legitimate equity trading plan equals the dividend
value of initial ownership. -/
theorem initialEquityCash_value (B : Securities N F) (initial : F → ℝ)
    (y : N → F → ℝ) {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace B))
    (hy : LegitimateEquity B initial y) :
    π ⬝ᵥ initialEquityCash B initial y = ∑ f, initial f * (π ⬝ᵥ (fun n => B.dividend n f)) := by
  have htrans := hπ.2 _ ((mem_transferSpace B _).mpr
    ⟨_, (legitimateEquity_iff B initial y).mp hy, rfl⟩)
  have he : initialEquityCash B initial y = (fun n => ∑ f, initial f * B.dividend n f) +
      transfer B (fun m f => y m f - initial f) :=
    funext (initialEquityCash_decomposition B initial y)
  rw [he, dotProduct_add, htrans, add_zero]
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro n _
  ring

omit [Fintype N] [Fintype F] in
/-- When initial owners hold the entire firm, actual equity supply one is equivalent to zero-sum
deviations from their initial positions. -/
theorem equity_supply_one_iff (initial : H → F → ℝ) (hinit : ∀ f, ∑ h, initial h f = 1)
    (y : H → N → F → ℝ) :
    (∀ n f, ∑ h, y h n f = 1) ↔ ∀ n f, ∑ h, (y h n f - initial h f) = 0 := by
  simp only [Finset.sum_sub_distrib, hinit, sub_eq_zero]

omit [Fintype N] [Fintype F] in
/-- Keeping the initial ownership shares at all contingencies is a legitimate equity strategy. -/
theorem initialEquity_constant_legitimate (B : Securities N F) (initial : F → ℝ) :
    LegitimateEquity B initial (fun _ => initial) := by
  apply (legitimateEquity_iff B initial _).mpr
  simp only [sub_self]
  change Legitimate B 0
  exact legitimate_zero B

end Kreps.TimeAndUncertainty
