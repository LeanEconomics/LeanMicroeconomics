/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.StateClaims
import TimeAndUncertainty.SuccessorRank

/-!
# Conditional sums on a finite event tree

Kreps I, Problem 16.11, pp. 435–436. Successor subtrees partition terminal
states. Backward induction proves that one-step conditional means equal terminal
conditional values. Positivity comes from full support, not an assumed positive
mass for each information cell. These are finite conditional-expectation formulas.
-/

namespace Kreps.TimeAndUncertainty

/-- Each strict descendant lies below exactly one immediate successor of its ancestor. -/
theorem first_successor_unique {N : Type*} (T : EventTree N) {n m : N}
    (hn : StrictDescendant T n m) :
    ∃! q : N, T.predecessor q = some n ∧ q ∈ ancestry T m := by
  induction m using (measure T.date).wf.induction with
  | h m ih =>
    cases hp : T.predecessor m with
    | none =>
      have hm := T.root_unique m hp
      subst m
      exact (not_strictDescendant_root T n hn).elim
    | some p =>
      have hnp := (strictDescendant_step T hp n).mp hn
      by_cases he : n = p
      · subst p
        refine ⟨m, ⟨hp, self_mem_ancestry T m⟩, ?_⟩
        intro q hq
        rw [ancestry_step T hp, List.mem_cons] at hq
        rcases hq.2 with he | hmem
        · exact he
        · exact (not_mem_predecessor_ancestry T hq.1 hmem).elim
      · obtain ⟨q, hq, hu⟩ := ih p (T.earlier m p hp) ⟨hnp, he⟩
        refine ⟨q, ⟨hq.1, ?_⟩, ?_⟩
        · rw [ancestry_step T hp]
          exact List.mem_cons_of_mem _ hq.2
        · intro r hr
          rw [ancestry_step T hp, List.mem_cons] at hr
          rcases hr.2 with heq | hmem
          · subst r
            have heq := Option.some.inj (hr.1.symm.trans hp)
            exact (he heq).elim
          · exact hu r ⟨hr.1, hmem⟩

/-- Sum terminal-state weights over the subtree rooted at a node. -/
noncomputable def terminalSum {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (n : N) : ℝ := by
  classical
  exact ∑ s : TerminalState T, if n ∈ ancestry T s.val then f s else 0

/-- A terminal subtree contains exactly its own terminal state. -/
theorem terminalSum_at_terminal {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (s : TerminalState T) : terminalSum T f s.val = f s := by
  classical
  unfold terminalSum
  rw [Finset.sum_eq_single s]
  · simp [self_mem_ancestry]
  · intro t _ hts
    have hn : s.val ∉ ancestry T t.val := by
      intro ha
      exact s.property t.val ⟨ha, fun he => hts (Subtype.ext he.symm)⟩
    simp [hn]
  · simp

open Classical in
/-- The initial subtree contains every terminal state. -/
theorem terminalSum_at_root {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) : terminalSum T f T.root = ∑ s, f s := by
  classical
  simp [terminalSum, root_mem_ancestry]

/-- Full support gives every contingency strictly positive mass. -/
theorem terminalSum_positive {N : Type*} [Fintype N] (T : EventTree N)
    {f : TerminalState T → ℝ} (hf : ∀ s, 0 < f s) (n : N) : 0 < terminalSum T f n := by
  classical
  obtain ⟨s, hs⟩ := terminal_descendant T n
  apply Finset.sum_pos' (fun t _ => ite_nonneg (hf t).le le_rfl)
  exact ⟨s, Finset.mem_univ _, by simpa [hs] using hf s⟩

open Classical in
/-- Successor subtrees partition the terminal states below a nonterminal node. -/
theorem terminalSum_successors {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) {n : N} (hn : ¬ Terminal T n) :
    (∑ q : ImmediateSuccessor T n, terminalSum T f q.val) = terminalSum T f n := by
  classical
  unfold terminalSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases ha : n ∈ ancestry T s.val
  · have hne : n ≠ s.val := fun he => hn (he.symm ▸ s.property)
    obtain ⟨q, hq, hu⟩ := first_successor_unique T ⟨ha, hne⟩
    let c : ImmediateSuccessor T n := ⟨q, hq.1⟩
    rw [Finset.sum_eq_single c]
    · simp [c, hq.2, ha]
    · intro t _ htc
      have ht : t.val ∉ ancestry T s.val := by
        intro hm
        exact htc (Subtype.ext (hu t.val ⟨t.property, hm⟩))
      simp [ht]
    · simp
  · have hnq : ∀ q : ImmediateSuccessor T n, q.val ∉ ancestry T s.val := by
      intro q hq
      exact ha (ancestry_trans T
        ((strictDescendant_step T q.property n).mpr (self_mem_ancestry T n)).1 hq)
    simp [ha, hnq]

open Classical in
/-- Terminal values and the one-step additive recursion uniquely determine subtree totals. -/
theorem terminalSum_unique {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (F : N → ℝ)
    (hterminal : ∀ s : TerminalState T, F s.val = f s)
    (hstep : ∀ m, ¬ Terminal T m → F m = ∑ q : ImmediateSuccessor T m, F q.val) :
    ∀ m, F m = terminalSum T f m := by
  classical
  let B := Finset.univ.sup T.date
  have hB (m : N) : T.date m ≤ B := Finset.le_sup (Finset.mem_univ m)
  intro m
  induction m using (measure fun m => B - T.date m).wf.induction with
  | h m ih =>
    by_cases hm : Terminal T m
    · exact (hterminal ⟨m, hm⟩).trans (terminalSum_at_terminal T f ⟨m, hm⟩).symm
    · rw [hstep m hm, ← terminalSum_successors T f hm]
      apply Finset.sum_congr rfl
      intro q _
      apply ih q.val
      have hlt := T.earlier q.val m q.property
      have hb := hB q.val
      change B - T.date q.val < B - T.date m
      omega

/-- Subtree summation commutes with real scaling. -/
theorem terminalSum_smul {N : Type*} [Fintype N] (T : EventTree N)
    (f : TerminalState T → ℝ) (a : ℝ) (n : N) :
    terminalSum T (fun s => a * f s) n = a * terminalSum T f n := by
  classical
  simp [terminalSum, Finset.mul_sum, mul_ite]

/-- When dividends occur only at terminal nodes, future value is the terminal subtree sum. -/
theorem futureDividendValue_terminal {N S : Type*} [Fintype N] (T : EventTree N)
    (A : Securities N S) (hoff : ∀ m, ¬ Terminal T m → ∀ s, A.dividend m s = 0)
    (π : N → ℝ) {n : N} (hn : ¬ Terminal T n) (s : S) :
    futureDividendValue T A π n s = terminalSum T (fun t => π t.val * A.dividend t.val s) n := by
  classical
  unfold terminalSum
  dsimp only
  rw [← Finset.sum_subtype (Finset.univ.filter (Terminal T)) (by simp)
    (fun m => if n ∈ ancestry T m then π m * A.dividend m s else 0)]
  rw [Finset.sum_filter]
  unfold futureDividendValue
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Terminal T m
  · have hne : n ≠ m := fun he => hn (he.symm ▸ hm)
    simp [hm, StrictDescendant, hne]
  · simp [hm, hoff m hm s]

open Classical in
/-- With full support, one-step conditional means are equivalent to terminal conditional values. -/
theorem harmonic_iff_terminal_conditional {N : Type*} [Fintype N] (T : EventTree N)
    {μ : TerminalState T → ℝ} (hμ : ∀ s, 0 < μ s) (X : N → ℝ) :
    (∀ n, ¬ Terminal T n → X n =
      (∑ q : ImmediateSuccessor T n, terminalSum T μ q.val * X q.val) / terminalSum T μ n) ↔
    (∀ n, X n = terminalSum T (fun s => μ s * X s.val) n / terminalSum T μ n) := by
  constructor
  · intro hm
    have he := terminalSum_unique T (fun s => μ s * X s.val)
      (fun n => terminalSum T μ n * X n) ?_ ?_
    · intro n
      apply (eq_div_iff (terminalSum_positive T hμ n).ne').mpr
      simpa only [mul_comm] using he n
    · intro s
      rw [terminalSum_at_terminal]
    · intro n hn
      have h := (eq_div_iff (terminalSum_positive T hμ n).ne').mp (hm n hn)
      simpa only [mul_comm] using h
  · intro hm n hn
    have he : ∀ m, terminalSum T μ m * X m =
        terminalSum T (fun s => μ s * X s.val) m := by
      intro m
      have h := (eq_div_iff (terminalSum_positive T hμ m).ne').mp (hm m)
      simpa only [mul_comm] using h
    apply (eq_div_iff (terminalSum_positive T hμ n).ne').mpr
    rw [mul_comm, he, ← terminalSum_successors T _ hn]
    exact Finset.sum_congr rfl (fun q _ => (he q.val).symm)

/-- Subtree summation commutes with division by a constant. -/
theorem terminalSum_div {X : Type*} [Fintype X] (T : EventTree X)
    (f : TerminalState T → ℝ) (a : ℝ) (n : X) :
    terminalSum T (fun s => f s / a) n = terminalSum T f n / a := by
  simpa only [div_eq_mul_inv, mul_comm] using terminalSum_smul T f a⁻¹ n

end Kreps.TimeAndUncertainty
