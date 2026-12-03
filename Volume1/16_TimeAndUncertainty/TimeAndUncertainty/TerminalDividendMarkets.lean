/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.MartingalePricing
import TimeAndUncertainty.SecuritiesAssumptions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local rank and dynamic completeness for terminal dividends

Kreps I, Problem 16.8, p. 434. Securities trade at every nonterminal node and
pay only at maturity. Unweighted subtree sums give viable quotes at unit state
prices. Nonsingular selected successor matrices force equal pricing weights
between every parent and child. Tree induction and the existing annihilator
criterion prove full dynamic completeness, even with fewer securities than
terminal states. The security restrictions and the necessary count bound from
Proposition 16.13 are checked against the existing definitions.
-/

namespace Kreps.TimeAndUncertainty

open Matrix

open Classical in
/-- All securities trade before maturity, pay the given terminal dividends, and have quotes
equal to unweighted sums of descendant terminal dividends. -/
noncomputable def terminalDividendMarket {N S : Type*} [Fintype N]
    (T : EventTree N) (d : S × TerminalState T → ℝ) : Securities N S where
  predecessor := T.predecessor
  trades n _ := ¬ Terminal T n
  dividend n s := if h : Terminal T n then d (s, ⟨n, h⟩) else 0
  price n s := if Terminal T n then 0 else terminalSum T (fun t => d (s, t)) n

/-- The all-ones vector prices every legitimate transfer of the constructed market. -/
theorem terminalDividendMarket_pricing {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (d : S × TerminalState T → ℝ) :
    (fun _ => (1 : ℝ)) ∈ PricingVectors (transferSpace (terminalDividendMarket T d)) := by
  classical
  apply presentValue_pricing T _ rfl (fun _ => zero_lt_one)
  intro n s hn
  change ¬ Terminal T n at hn
  rw [presentValuePrice, futureDividendValue_terminal T _
    (fun m hm s => by simp [terminalDividendMarket, hm]) _ hn s]
  simp only [terminalDividendMarket, ite_eq_right hn, one_mul, div_one]
  congr 1
  funext t
  simp [t.property]

/-- Every pricing vector equates each quoted subtree value to its state-price-weighted terminal
dividends. -/
theorem terminalDividendMarket_weighted_value {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (d : S × TerminalState T → ℝ) {σ : N → ℝ}
    (hσ : σ ∈ PricingVectors (transferSpace (terminalDividendMarket T d))) (n : N) (s : S) :
    σ n * terminalSum T (fun t => d (s, t)) n =
      terminalSum T (fun t => σ t.val * d (s, t)) n := by
  classical
  by_cases hn : Terminal T n
  · rw [terminalSum_at_terminal T _ ⟨n, hn⟩, terminalSum_at_terminal T _ ⟨n, hn⟩]
  · have he := lemma_16_11a_formula T (terminalDividendMarket T d) rfl hσ
      (s := s) hn
    rw [presentValuePrice, futureDividendValue_terminal T _
      (fun m hm s => by simp [terminalDividendMarket, hm]) _ hn s] at he
    have he' := (eq_div_iff (hσ.1 n).ne').mp he
    have hd (t : TerminalState T) : (terminalDividendMarket T d).dividend t.val s =
        d (s, t) := by simp [terminalDividendMarket, t.property]
    simp only [hd] at he'
    simpa only [terminalDividendMarket, ite_eq_right hn, mul_comm] using he'

open Classical in
/-- Nonsingular selected successor-payoff matrices force all pricing vectors to be proportional
and therefore give full transfer-space completeness. -/
theorem terminalDividendMarket_complete {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (d : S × TerminalState T → ℝ)
    (hrank : ∀ n, ¬ Terminal T n → ∃ r : ImmediateSuccessor T n ↪ S,
      Matrix.det (fun i j => terminalSum T (fun t => d (r i, t)) j.val) ≠ 0) :
    Module.finrank ℝ (transferSpace (terminalDividendMarket T d)) = Fintype.card N - 1 := by
  classical
  apply complete_of_pricing_proportional (terminalDividendMarket_pricing T d) T.root
  intro σ hσ
  have hstep {n : N} (hn : ¬ Terminal T n) (j : ImmediateSuccessor T n) : σ j.val = σ n := by
    obtain ⟨r, hr⟩ := hrank n hn
    let M : Matrix (ImmediateSuccessor T n) (ImmediateSuccessor T n) ℝ :=
      fun i j => terminalSum T (fun t => d (r i, t)) j.val
    have hz : M *ᵥ (fun j => σ j.val - σ n) = 0 := by
      funext i
      have he := terminalSum_successors T (fun t => σ t.val * d (r i, t)) hn
      simp_rw [← terminalDividendMarket_weighted_value T d hσ] at he
      rw [← terminalSum_successors T (fun t => d (r i, t)) hn, Finset.mul_sum] at he
      change (∑ j, M i j * (σ j.val - σ n)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib]
      have he' : (∑ j, M i j * σ j.val) = ∑ j, M i j * σ n := by
        simpa [M, mul_comm] using he
      exact sub_eq_zero.mpr he'
    have hinj := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (isUnit_iff_ne_zero.mpr hr))
    have hv : (fun j : ImmediateSuccessor T n => σ j.val - σ n) = 0 :=
      hinj (hz.trans (Matrix.mulVec_zero M).symm)
    exact sub_eq_zero.mp (congrFun hv j)
  have he (n : N) : σ n = σ T.root := by
    induction n using (measure T.date).wf.induction with
    | h n ih =>
      cases hp : T.predecessor n with
      | none => rw [T.root_unique n hp]
      | some p =>
        have hnt : ¬ Terminal T p := fun h => h n
          ((strictDescendant_step T hp p).mpr (self_mem_ancestry T p))
        exact (hstep hnt ⟨n, hp⟩).trans (ih p (T.earlier n p hp))
  funext n
  simpa using he n

/-- Nonnegative terminal dividends satisfy Assumption 16.5 on a nontrivial horizon, with earlier
trading before each nonzero payout. -/
theorem terminalDividendMarket_bookSecurities {N S : Type*} [Fintype N]
    (T : EventTree N) (d : S × TerminalState T → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hr : ¬ Terminal T T.root) :
    BookSecurities T (terminalDividendMarket T d) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    by_cases hn : Terminal T n <;> simp [terminalDividendMarket, hn, hd]
  · intro n s hn
    change ¬ Terminal T n at hn
    simpa only [Terminal, not_forall, Classical.not_not] using hn
  · intro n s hn
    have ht : Terminal T n := by
      by_contra ht
      simp [terminalDividendMarket, ht] at hn
    exact ⟨T.root, ⟨root_mem_ancestry T n, fun he => hr (he.symm ▸ ht)⟩, hr⟩

open Classical in
/-- The source security-count condition at preterminal contingencies extends automatically to
terminal nodes, whose successor type is empty. -/
theorem successor_count_bound_of_nonterminal {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N)
    (h : ∀ n, ¬ Terminal T n → Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S) :
    ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S := by
  intro n
  by_cases hn : Terminal T n
  · have : IsEmpty (ImmediateSuccessor T n) := ⟨fun j => hn j.val
      ((strictDescendant_step T j.property n).mpr (self_mem_ancestry T n))⟩
    simp
  · exact h n hn

open Classical in
/-- Proposition 16.13 implies the necessary total-security bound, showing that the bound in
Problem 16.8 is sharp for generic sufficiency. -/
theorem complete_market_security_count {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (A : Securities N S) (ht : A.predecessor = T.predecessor)
    (hv : Viable A) (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S := by
  exact (nondefunct_security_bound T A ht hv hd n).trans
    (Fintype.card_le_of_injective _ Subtype.val_injective)

end Kreps.TimeAndUncertainty
