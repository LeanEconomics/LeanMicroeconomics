/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.StateClaims

/-!
# Terminal replication implies dynamic completeness

Kreps I, Problem 16.10, p. 435. Portfolios replicating terminal unit claims
are priced at the corresponding state-price ratios at every strict ancestor.
The existing state-based-claim theorem then implies proportional pricing vectors
and transfer-space dimension N−1. This uses actual securities, legitimate
trading and the original viability definition on the whole event tree.
-/

namespace Kreps.TimeAndUncertainty

open Classical in
/-- A portfolio paying one at one terminal node has the corresponding state-price-ratio quote at
every strict ancestor. -/
theorem replicated_terminal_price {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ n, ¬ Terminal T n → ∀ s, A.trades n s)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (s : TerminalState T) (a : S → ℝ)
    (ha : ∀ m, (∑ i, a i * A.dividend m i) = if m = s.val then 1 else 0)
    {n : N} (hn : StrictDescendant T n s.val) :
    (∑ i, a i * A.price n i) = π s.val / π n := by
  classical
  have hnt : ¬ Terminal T n := fun h => h s.val hn
  have he : ∀ i, A.price n i * π n = futureDividendValue T A π n i := by
    intro i
    exact (eq_div_iff (hπ.1 n).ne').mp
      (lemma_16_11a_formula T A ht hπ (htrade n hnt i))
  apply (eq_div_iff (hπ.1 n).ne').mpr
  calc
    (∑ i, a i * A.price n i) * π n = ∑ i, a i * futureDividendValue T A π n i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, he]
    _ = ∑ m, if StrictDescendant T n m then π m * (∑ i, a i * A.dividend m i) else 0 := by
      simp only [futureDividendValue, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with hm
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · simp
    _ = π s.val := by
      simp only [ha]
      rw [Finset.sum_eq_single s.val]
      · simp [hn]
      · intro m _ hm
        simp [hm]
      · simp

open Classical in
/-- Terminal replication and trading at all nonterminal nodes force all positive pricing vectors
to be proportional, using the existing state-claim theorem. -/
theorem terminal_spanning_pricing_proportional {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ n, ¬ Terminal T n → ∀ s, A.trades n s)
    (hspan : ∀ s : TerminalState T, ∃ a : S → ℝ,
      ∀ m, (∑ i, a i * A.dividend m i) = if m = s.val then 1 else 0)
    {π σ : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hσ : σ ∈ PricingVectors (transferSpace A)) :
    σ = (σ T.root / π T.root) • π := by
  classical
  choose a ha using hspan
  let q : N → TerminalState T → ℝ := fun n s => ∑ i, a s i * A.price n i
  have hp : ∀ ρ ∈ PricingVectors (transferSpace A),
      ρ ∈ PricingVectors (transferSpace (stateClaims T q)) := by
    intro ρ hρ
    apply presentValue_pricing T (stateClaims T q) rfl hρ.1
    intro n s hn
    change q n s = presentValuePrice T (stateClaims T q) ρ n s
    change StrictDescendant T n s.val at hn
    rw [presentValuePrice, stateClaims_future_value, ite_eq_left hn]
    exact replicated_terminal_price T A ht htrade hρ s (a s) (ha s) hn
  exact stateClaims_pricing_proportional T q (hp π hπ) (hp σ hσ)

open Classical in
/-- A viable market with full terminal replication and trading at every nonterminal node has
transfer dimension equal to the number of nodes minus one. -/
theorem terminal_spanning_complete {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (htrade : ∀ n, ¬ Terminal T n → ∀ s, A.trades n s)
    (hspan : ∀ s : TerminalState T, ∃ a : S → ℝ,
      ∀ m, (∑ i, a i * A.dividend m i) = if m = s.val then 1 else 0)
    (hv : Viable A) : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  apply lemma_16_10_sufficient hπ T.root
  intro n _
  apply (proposition_16_8c_membership ⟨π, hπ⟩ _).mpr
  intro σ hσ
  rw [terminal_spanning_pricing_proportional T A ht htrade hspan hπ hσ]
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hπ.1 T.root).ne']
  ring

end Kreps.TimeAndUncertainty
