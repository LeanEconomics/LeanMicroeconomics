/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.GenericMatrixRank
import TimeAndUncertainty.TerminalDividendMarkets
import TimeAndUncertainty.ReverseEquilibrium
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Generic financial-market implementation of Walrasian allocations

Kreps I, Problem 16.8, pp. 433–434. Terminal states are partitioned by immediate
successor subtrees, with an explicit outside block. All selected successor
matrices have full rank simultaneously almost surely when the number of securities
meets the source bound. Completeness and unit state prices feed directly into
the existing Walrasian-to-EPPPE theorem, proving global optimality and clearing.

Product measures express independence. General laws need not be identical or
absolutely continuous; the literal i.i.d. absolutely continuous nonnegative law
and uniform-[0,1] wrappers are supplied. Strictly positive dividends are derived
almost surely, including exclusion of the uniform law's zero endpoint.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

open Classical in
/-- Assign a terminal state to its unique immediate-successor subtree, or to the outside block
when it is not below the node. -/
noncomputable def terminalBranch {N : Type*} (T : EventTree N) (n : N)
    (t : TerminalState T) : Option (ImmediateSuccessor T n) :=
  if h : StrictDescendant T n t.val then
    some ⟨(first_successor_unique T h).choose, (first_successor_unique T h).choose_spec.1.1⟩
  else none

/-- A terminal state is in a successor block exactly when that successor is its ancestor. -/
theorem terminalBranch_eq_some {N : Type*} (T : EventTree N) (n : N)
    (t : TerminalState T) (j : ImmediateSuccessor T n) :
    terminalBranch T n t = some j ↔ j.val ∈ ancestry T t.val := by
  classical
  by_cases hn : StrictDescendant T n t.val
  · have hq := (first_successor_unique T hn).choose_spec
    simp only [terminalBranch, dite_eq_left hn, Option.some.injEq, Subtype.ext_iff]
    constructor
    · intro he
      simpa only [← he] using hq.1.2
    · intro hj
      exact (hq.2 j.val ⟨j.property, hj⟩).symm
  · simp only [terminalBranch, dite_eq_right hn, reduceCtorEq, false_iff]
    intro hj
    apply hn
    refine ⟨ancestry_trans T
      ((strictDescendant_step T j.property n).mpr (self_mem_ancestry T n)).1 hj, ?_⟩
    intro he
    rw [← he] at hj
    exact not_mem_predecessor_ancestry T j.property hj

/-- Every immediate-successor block contains at least one terminal state. -/
theorem terminalBranch_nonempty {N : Type*} [Finite N] (T : EventTree N) (n : N)
    (j : ImmediateSuccessor T n) : ∃ t, terminalBranch T n t = some j := by
  let := Fintype.ofFinite N
  obtain ⟨t, ht⟩ := terminal_descendant T j.val
  exact ⟨t, (terminalBranch_eq_some T n t j).mpr ht⟩

open Classical in
/-- Independent random terminal dividends give nonsingular selected successor matrices at every
node simultaneously almost surely. -/
theorem terminalDividendMarket_ae_rank {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S) :
    ∀ᵐ d ∂Measure.pi μ, ∀ n, ∃ r : ImmediateSuccessor T n ↪ S,
      Matrix.det (fun i j => terminalSum T (fun t => d (r i, t)) j.val) ≠ 0 := by
  classical
  apply ae_all_iff.mpr
  intro n
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (hc n)
  have h := block_minor_ae_nonsingular μ (terminalBranch T n) r r.injective
    (fun j => some j) (Option.some_injective _) (terminalBranch_nonempty T n)
  filter_upwards [h] with d hd
  refine ⟨r, ?_⟩
  simpa only [terminalSum, terminalBranch_eq_some] using hd

open Classical in
/-- The source count bound implies actual dynamic transfer-space completeness almost surely;
full terminal spanning is not assumed. -/
theorem terminalDividendMarket_ae_complete {N S : Type*} [Fintype N] [Fintype S]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S) :
    ∀ᵐ d ∂Measure.pi μ,
      Module.finrank ℝ (transferSpace (terminalDividendMarket T d)) = Fintype.card N - 1 := by
  filter_upwards [terminalDividendMarket_ae_rank T μ hc] with d hd
  exact terminalDividendMarket_complete T d (fun n _ => hd n)

open Classical in
/-- Problem 16.8, p. 434: construct a financial EPPPE implementing the specified Walrasian
allocation almost surely, using the existing global-optimality and clearing theorem. -/
theorem problem_16_8_financial {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    ∀ᵐ d ∂Measure.pi μ, ∃ y, EPPPE (terminalDividendMarket T d) u e p x y := by
  let : Nonempty N := ⟨T.root⟩
  filter_upwards [terminalDividendMarket_ae_complete T μ hc] with d hd
  apply walrasian_to_epppe (terminalDividendMarket_pricing T d) hd he.price_nonnegative
    (by simpa only [one_mul] using he) hl

/-- Independent nonnegative draws with null singletons are simultaneously strictly positive
almost surely. -/
theorem independent_draws_ae_positive {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x) : ∀ᵐ d ∂Measure.pi μ, ∀ i, 0 < d i := by
  apply ae_all_iff.mpr
  intro i
  apply tendsto_eval_ae_ae.eventually
  filter_upwards [hμ i, (μ i).ae_ne 0] with x hx hne
  exact lt_of_le_of_ne hx (Ne.symm hne)

open Classical in
/-- Problem 16.8 with the literal i.i.d. absolutely continuous law on nonnegative dividends:
positivity, Assumption 16.5 and full equilibrium implementation all hold almost surely. -/
theorem problem_16_8_iid {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hac : ν ≪ volume) (hν : ∀ᵐ z ∂ν, 0 ≤ z) (ht : ¬ Terminal T T.root)
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    ∀ᵐ d ∂Measure.pi (fun _ : S × TerminalState T => ν),
      (∀ i, 0 < d i) ∧ BookSecurities T (terminalDividendMarket T d) ∧
      ∃ y, EPPPE (terminalDividendMarket T d) u e p x y := by
  have : NullSingletonClass ν := ⟨fun z => hac (measure_singleton z)⟩
  filter_upwards [independent_draws_ae_positive (fun _ : S × TerminalState T => ν)
    (fun _ => hν), problem_16_8_financial T (fun _ => ν) hc he hl] with d hd hE
  exact ⟨hd, terminalDividendMarket_bookSecurities T d (fun i => (hd i).le) ht, hE⟩

open Classical in
/-- The literal independent uniform-[0,1] specialization, with total probability one and the
zero endpoint handled explicitly. -/
theorem problem_16_8_uniform {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (ht : ¬ Terminal T T.root)
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    ∀ᵐ d ∂Measure.pi (fun _ : S × TerminalState T =>
      volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ i, 0 < d i) ∧ BookSecurities T (terminalDividendMarket T d) ∧
      ∃ y, EPPPE (terminalDividendMarket T d) u e p x y := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact problem_16_8_iid T _ (Measure.restrict_le_self.absolutelyContinuous)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hz => hz.1) ht hc he hl

end Kreps.TimeAndUncertainty
