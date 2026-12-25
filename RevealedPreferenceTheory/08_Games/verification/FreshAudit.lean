import CEFoundations.OrderPairs
import Mathlib.Data.Nat.ModEq
import CEAbstractChoice.WeakAxiomTheorems
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import CEFoundations.Relations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import CEFoundations.UtilityRepresentation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Fin
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cycles in a grid of line preferences

Tool for Theorems 10.4 and 10.6 of Chambers and Echenique, *Revealed Preference Theory*
(pp. 146-147), whose proofs the book omits.

A grid `α × β` carries a preference `L r` on every row and a preference `K c` on every column; here
`L r c c'` reads "`(r, c')` is at least as high as `(r, c)`". Suppose that no `2 × 2` square has two
rows that disagree strictly and two columns that disagree strictly, and that a weak cycle around a
`2 × 2` square is flat. Then the comparisons along lines are contained in one preference relation on
the whole grid (`grid_exists_preference`): a shortest strict cycle through `m ≥ 3` rows and columns
would make every other cell of these rows and columns either higher than all four cells of the
cycle in its row and column, or lower than all four, and these labels are contradictory.
-/

namespace CE.Games

open CE.Foundations Relation

variable {α β : Type*}

/-- A weak step up: along the row of `x`, then along the column of `y`. -/
def GridStep (L : α → β → β → Prop) (K : β → α → α → Prop) (x y : α × β) : Prop :=
  L x.1 x.2 y.2 ∧ K y.2 x.1 y.1

/-- Both parts of the step from `x` to `y` are indifferences (given `GridStep`). -/
def GridFlat (L : α → β → β → Prop) (K : β → α → α → Prop) (x y : α × β) : Prop :=
  L x.1 y.2 x.2 ∧ K y.2 y.1 x.1

/-- Preferences on the rows and columns of a grid, with the two conditions on `2 × 2` squares. -/
structure GridOrders (L : α → β → β → Prop) (K : β → α → α → Prop) : Prop where
  row : ∀ r, IsPreference (L r)
  col : ∀ c, IsPreference (K c)
  crossing : ∀ r r' c c', ¬ L r c' c → ¬ L r' c c' → ¬ K c r' r → ¬ K c' r r' → False
  square : ∀ r r' c c', L r c c' → K c' r r' → L r' c' c → K c r' r → L r c' c ∧ K c' r' r

/-- A closed chain of `m` steps, not all of them flat. -/
def StrictLoop (L : α → β → β → Prop) (K : β → α → α → Prop) (m : ℕ) : Prop :=
  ∃ q : ℕ → α × β, q m = q 0 ∧ (∀ t, t < m → GridStep L K (q t) (q (t + 1))) ∧
    ∃ t, t < m ∧ ¬ GridFlat L K (q t) (q (t + 1))

variable {L : α → β → β → Prop} {K : β → α → α → Prop}

/-- A chain that can be closed by one step gives a shorter loop, which must be flat. -/
theorem grid_close_one {m d a : ℕ} {p : ℕ → α × β} (hmin : ∀ k, k < m → ¬ StrictLoop L K k)
    (hp : ∀ n, GridStep L K (p n) (p (n + 1))) (hd : d + 1 < m)
    (hx : GridStep L K (p (a + d)) (p a)) :
    GridFlat L K (p (a + d)) (p a) ∧
      ∀ t, t < d → GridFlat L K (p (a + t)) (p (a + t + 1)) := by
  by_contra hcon
  refine hmin _ hd ⟨fun t => if t ≤ d then p (a + t) else p a, by simp, fun t ht => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h, add_assoc] using hp (a + t)
    · simpa using hx
  · by_contra hall
    push Not at hall
    refine hcon ⟨by simpa using hall d (by lia), fun t ht => ?_⟩
    simpa [ht.le, Nat.succ_le_of_lt ht, add_assoc] using hall t (by lia)

/-- The same with a chain that is closed by two steps through a new cell `x`. -/
theorem grid_close_two {m d a : ℕ} {p : ℕ → α × β} {x : α × β}
    (hmin : ∀ k, k < m → ¬ StrictLoop L K k)
    (hp : ∀ n, GridStep L K (p n) (p (n + 1))) (hd : d + 2 < m)
    (hx : GridStep L K (p (a + d)) x) (hx' : GridStep L K x (p a)) :
    GridFlat L K (p (a + d)) x ∧ GridFlat L K x (p a) ∧
      ∀ t, t < d → GridFlat L K (p (a + t)) (p (a + t + 1)) := by
  by_contra hcon
  refine hmin _ hd ⟨fun t => if t ≤ d then p (a + t) else if t = d + 1 then x else p a, by simp,
    fun t ht => ?_, ?_⟩
  · obtain h | rfl | rfl : t < d ∨ t = d ∨ t = d + 1 := by lia
    · simpa [h.le, Nat.succ_le_of_lt h, add_assoc] using hp (a + t)
    · simpa using hx
    · simpa using hx'
  · by_contra hall
    push Not at hall
    refine hcon ⟨by simpa using hall d (by lia), by simpa using hall (d + 1) (by lia),
      fun t ht => ?_⟩
    simpa [ht.le, Nat.succ_le_of_lt ht, add_assoc] using hall t (by lia)

/-- The cell in row `i` and column `l + 1` of a chain is strictly higher than the four cells of the
chain in its row and column. -/
def GridHigh (L : α → β → β → Prop) (K : β → α → α → Prop) (p : ℕ → α × β) (i l : ℕ) : Prop :=
  (¬ L (p i).1 (p (l + 1)).2 (p i).2 ∧ ¬ L (p i).1 (p (l + 1)).2 (p (i + 1)).2) ∧
    ¬ K (p (l + 1)).2 (p i).1 (p l).1 ∧ ¬ K (p (l + 1)).2 (p i).1 (p (l + 1)).1

/-- The cell in row `i` and column `l + 1` of a chain is strictly lower than the four cells of the
chain in its row and column. -/
def GridLow (L : α → β → β → Prop) (K : β → α → α → Prop) (p : ℕ → α × β) (i l : ℕ) : Prop :=
  (¬ L (p i).1 (p i).2 (p (l + 1)).2 ∧ ¬ L (p i).1 (p (i + 1)).2 (p (l + 1)).2) ∧
    ¬ K (p (l + 1)).2 (p l).1 (p i).1 ∧ ¬ K (p (l + 1)).2 (p (l + 1)).1 (p i).1

/-- In a shortest strict loop every cell off the loop is high or low. -/
theorem grid_high_or_low (h : GridOrders L K) {m : ℕ} {p : ℕ → α × β}
    (hmin : ∀ k, k < m → ¬ StrictLoop L K k) (hp : ∀ n, GridStep L K (p n) (p (n + 1)))
    (hper : ∀ n, p (n + m) = p n)
    (hs : ∀ i, ∃ t, i ≤ t ∧ t < i + m ∧ ¬ GridFlat L K (p t) (p (t + 1)))
    {i l : ℕ} (hil : i < l) (hli : l + 2 ≤ i + m) : GridHigh L K p i l ∨ GridLow L K p i l := by
  have tL := fun r => (h.row r).trans
  have tK := fun c => (h.col c).trans
  have rowi := (hp i).1
  have coll := (hp l).2
  -- the two shortcuts exclude each other
  have key : ¬ (GridStep L K (p i) (p (l + 1)) ∧
      L (p i).1 (p (l + 1)).2 (p (i + 1)).2 ∧ K (p (l + 1)).2 (p l).1 (p i).1) := by
    rintro ⟨h1, h2, h3⟩
    obtain ⟨f1, F1⟩ := grid_close_one (a := l + 1) (d := i + m - (l + 1)) hmin hp (by lia)
      (by rw [show l + 1 + (i + m - (l + 1)) = i + m by lia, hper]; exact h1)
    rw [show l + 1 + (i + m - (l + 1)) = i + m by lia, hper] at f1
    obtain ⟨f2, f3, F2⟩ := grid_close_two (a := i + 1) (d := l - (i + 1))
      (x := ((p i).1, (p (l + 1)).2)) hmin hp (by lia)
      (by rw [show i + 1 + (l - (i + 1)) = l by lia]; exact ⟨(hp l).1, h3⟩) ⟨h2, (hp i).2⟩
    rw [show i + 1 + (l - (i + 1)) = l by lia] at f2
    obtain ⟨t, h1t, h2t, ht⟩ := hs i
    apply ht
    obtain rfl | hlt | rfl | hgt : t = i ∨ (i < t ∧ t < l) ∨ t = l ∨ l < t := by lia
    · exact ⟨tL _ _ _ _ f3.1 f1.1, f3.2⟩
    · have := F2 (t - (i + 1)) (by lia)
      rwa [show i + 1 + (t - (i + 1)) = t by lia] at this
    · exact ⟨f2.1, tK _ _ _ _ f1.2 f2.2⟩
    · have := F1 (t - (l + 1)) (by lia)
      rwa [show l + 1 + (t - (l + 1)) = t by lia] at this
  have n1 : ¬ (L (p i).1 (p i).2 (p (l + 1)).2 ∧ K (p (l + 1)).2 (p i).1 (p (l + 1)).1) := by
    intro h1
    obtain ⟨f1, -⟩ := grid_close_one (a := l + 1) (d := i + m - (l + 1)) hmin hp (by lia)
      (by rw [show l + 1 + (i + m - (l + 1)) = i + m by lia, hper]; exact h1)
    rw [show l + 1 + (i + m - (l + 1)) = i + m by lia, hper] at f1
    exact key ⟨h1, tL _ _ _ _ f1.1 rowi, tK _ _ _ _ coll f1.2⟩
  have n2 : ¬ (L (p i).1 (p (l + 1)).2 (p (i + 1)).2 ∧ K (p (l + 1)).2 (p l).1 (p i).1) := by
    rintro ⟨h2, h3⟩
    obtain ⟨f2, f3, -⟩ := grid_close_two (a := i + 1) (d := l - (i + 1))
      (x := ((p i).1, (p (l + 1)).2)) hmin hp (by lia)
      (by rw [show i + 1 + (l - (i + 1)) = l by lia]; exact ⟨(hp l).1, h3⟩) ⟨h2, (hp i).2⟩
    rw [show i + 1 + (l - (i + 1)) = l by lia] at f2
    exact key ⟨⟨tL _ _ _ _ rowi f3.1, tK _ _ _ _ f2.2 coll⟩, h2, h3⟩
  have cL := (h.row (p i).1).complete
  have cK := (h.col (p (l + 1)).2).complete
  by_cases h1 : L (p i).1 (p i).2 (p (l + 1)).2
  · have a1 : ¬ K (p (l + 1)).2 (p i).1 (p (l + 1)).1 := fun h' => n1 ⟨h1, h'⟩
    have a2 : ¬ K (p (l + 1)).2 (p i).1 (p l).1 := fun h' => a1 (tK _ _ _ _ h' coll)
    have a3 : ¬ L (p i).1 (p (l + 1)).2 (p (i + 1)).2 :=
      fun h' => n2 ⟨h', (cK _ _).resolve_right a2⟩
    exact Or.inl ⟨⟨fun h' => a3 (tL _ _ _ _ h' rowi), a3⟩, a2, a1⟩
  · have b1 : ¬ L (p i).1 (p (i + 1)).2 (p (l + 1)).2 := fun h' => h1 (tL _ _ _ _ rowi h')
    have b2 : ¬ K (p (l + 1)).2 (p l).1 (p i).1 := fun h' => n2 ⟨(cL _ _).resolve_right b1, h'⟩
    exact Or.inr ⟨⟨h1, b1⟩, b2, fun h' => b2 (tK _ _ _ _ coll h')⟩

/-- Two cells that complete two cells of the loop to a `2 × 2` square are not both high and not
both low. -/
theorem grid_exclusion (h : GridOrders L K) {m : ℕ} {p : ℕ → α × β}
    (hper : ∀ n, p (n + m) = p n) {i l j l' : ℕ} (hj : j = l ∨ j = l + 1) (hl : l' + 1 = i + m) :
    ¬ (GridHigh L K p i l ∧ GridHigh L K p j l') ∧
      ¬ (GridLow L K p i l ∧ GridLow L K p j l') := by
  have e : p (l' + 1) = p i := by rw [hl, hper]
  refine ⟨fun ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, b2⟩, b3, b4⟩ => ?_,
    fun ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, b2⟩, b3, b4⟩ => ?_⟩ <;> rw [e] at b1 b2 b3 b4 <;>
    rcases hj with rfl | rfl
  · exact h.crossing _ _ _ _ a1 b2 b4 a3
  · exact h.crossing _ _ _ _ a1 b1 b4 a4
  · exact h.crossing _ _ _ _ b2 a1 b4 a3
  · exact h.crossing _ _ _ _ b1 a1 b4 a4

/-- The labels around a loop through at least three rows and columns are contradictory. -/
theorem grid_labels_absurd {m : ℕ} (hm : 3 ≤ m) {H W : ℕ → ℕ → Prop}
    (hHW : ∀ i l, i < l → l + 2 ≤ i + m → H i l ∨ W i l)
    (hE : ∀ i l j l', (j = l ∨ j = l + 1) → l' + 1 = i + m →
      ¬ (H i l ∧ H j l') ∧ ¬ (W i l ∧ W j l'))
    (hp : H m (m + 1) ↔ H 0 1) (h0 : H 0 1) : False := by
  have h2 : W 2 m := (hHW 2 m (by lia) (by lia)).resolve_left fun h' =>
    (hE 2 m m (m + 1) (Or.inl rfl) (by lia)).1 ⟨h', hp.2 h0⟩
  have h12 : H 1 2 := (hHW 1 2 (by lia) (by lia)).resolve_right fun h' =>
    (hE 1 2 2 m (Or.inl rfl) (by lia)).2 ⟨h', h2⟩
  have hall : ∀ n, 2 + n + 1 ≤ m → H 1 (2 + n) := by
    intro n
    induction n with
    | zero => exact fun _ => h12
    | succ n ih =>
      intro hn
      have h3 : W (2 + n + 1) m := (hHW _ _ (by lia) (by lia)).resolve_left fun h' =>
        (hE 1 (2 + n) (2 + n + 1) m (Or.inr rfl) (by lia)).1 ⟨ih (by lia), h'⟩
      exact (hHW 1 (2 + (n + 1)) (by lia) (by lia)).resolve_right fun h' =>
        (hE 1 (2 + (n + 1)) (2 + n + 1) m (Or.inl rfl) (by lia)).2 ⟨h', h3⟩
  have hl := hall (m - 3) (by lia)
  exact (hE 0 1 1 (2 + (m - 3)) (Or.inl rfl) (by lia)).1 ⟨h0, hl⟩

/-- No strict loops of any length. -/
theorem grid_no_strictLoop (h : GridOrders L K) (m : ℕ) : ¬ StrictLoop L K m := by
  induction m using Nat.strong_induction_on with
  | _ m hmin =>
  rintro ⟨q, hq, hstep, t0, ht0, hs⟩
  obtain rfl | rfl | hm : m = 1 ∨ m = 2 ∨ 3 ≤ m := by lia
  · obtain rfl : t0 = 0 := by lia
    rw [zero_add, hq] at hs
    exact hs ⟨(h.row _).refl _, (h.col _).refl _⟩
  · have s0 := hstep 0 (by lia)
    have s1 := hstep 1 (by lia)
    norm_num at s0 s1
    rw [hq] at s1
    obtain rfl | rfl : t0 = 0 ∨ t0 = 1 := by lia
    · exact hs (h.square _ _ _ _ s0.1 s0.2 s1.1 s1.2)
    · norm_num at hs
      rw [hq] at hs
      exact hs (h.square _ _ _ _ s1.1 s1.2 s0.1 s0.2)
  · set p : ℕ → α × β := fun n => q (n % m) with hpdef
    have hper : ∀ n, p (n + m) = p n := fun n => by simp [hpdef]
    have hsucc : ∀ n, p (n + 1) = q (n % m + 1) := by
      intro n
      have hlt := Nat.mod_lt n (show 0 < m by lia)
      rcases Nat.lt_or_ge (n % m + 1) m with h1 | h1
      · have : (n + 1) % m = n % m + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by lia), Nat.mod_eq_of_lt h1]
        simp only [hpdef, this]
      · have e : n % m + 1 = m := by lia
        have : (n + 1) % m = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by lia), e, Nat.mod_self]
        simp only [hpdef, this, e, hq]
    have hp : ∀ n, GridStep L K (p n) (p (n + 1)) := fun n => by
      rw [hsucc]
      exact hstep _ (Nat.mod_lt n (by lia))
    have hs' : ∀ i, ∃ t, i ≤ t ∧ t < i + m ∧ ¬ GridFlat L K (p t) (p (t + 1)) := by
      intro i
      by_contra hcon
      push Not at hcon
      have hall : ∀ n, i ≤ n → GridFlat L K (p n) (p (n + 1)) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
        intro hn
        rcases Nat.lt_or_ge n (i + m) with h1 | h1
        · exact hcon n hn h1
        · have := ih (n - m) (by lia) (by lia)
          rwa [← hper, ← hper (n - m + 1), show n - m + m = n by lia,
            show n - m + 1 + m = n + 1 by lia] at this
      have hbig := hall (t0 + m * i) (by nlinarith)
      rw [hsucc] at hbig
      simp only [hpdef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht0] at hbig
      exact hs hbig
    have hHL := fun i l => grid_high_or_low (i := i) (l := l) h hmin hp hper hs'
    have hE := fun i l j l' => grid_exclusion (i := i) (l := l) (j := j) (l' := l') h hper
    have e0 : p m = p 0 := by simpa using hper 0
    have e1 : p (m + 1) = p 1 := by simpa [add_comm] using hper 1
    have e2 : p (m + 1 + 1) = p 2 := by rw [show m + 1 + 1 = 2 + m by lia, hper]
    rcases hHL 0 1 (by lia) (by lia) with h0 | h0
    · refine grid_labels_absurd hm hHL hE ?_ h0
      simp only [GridHigh, e0, e1, e2, zero_add, Nat.reduceAdd]
    · refine grid_labels_absurd hm (fun i l a b => (hHL i l a b).symm)
        (fun i l j l' a b => (hE i l j l' a b).symm) ?_ h0
      simp only [GridLow, e0, e1, e2, zero_add, Nat.reduceAdd]

/-- **Main tool for Theorems 10.4 and 10.6**: under the conditions on `2 × 2` squares, one
preference relation on the grid contains all comparisons along rows and columns, with the strict
ones strict. -/
theorem grid_exists_preference (h : GridOrders L K) :
    ∃ V : α × β → α × β → Prop, IsPreference V ∧ (∀ x y, GridStep L K x y → V y x) ∧
      ∀ x y, GridStep L K x y → ¬ GridFlat L K x y → StrictPart V y x := by
  have hac : AcyclicPair (GridStep L K) fun x y => GridStep L K x y ∧ ¬ GridFlat L K x y := by
    rw [claim_1_3_acyclic_iff_no_cycle]
    rintro ⟨m, x, hm, hR, hP, hF⟩
    refine grid_no_strictLoop h m ⟨fun t => if t < m then x t else x 0, by simp, fun t ht => ?_,
      m - 1, by lia, ?_⟩
    · rcases Nat.lt_or_ge (t + 1) m with h1 | h1
      · simpa [ht, h1] using hR t h1
      · obtain rfl : t = m - 1 := by lia
        simpa [ht, show ¬ m - 1 + 1 < m by lia] using hP
    · simpa [show m - 1 < m by lia, show ¬ m - 1 + 1 < m by lia] using hF
  obtain ⟨V, hV, h1, h2⟩ := (theorem_1_5 fun _ _ hx => hx.1).2 hac
  exact ⟨fun x y => V y x, ⟨fun x y => hV.complete y x, fun x y z hxy hyz =>
    hV.trans _ _ _ hyz hxy⟩, h1, fun x y hs hf => h2 x y ⟨hs, hf⟩⟩

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Game forms, joint choice functions and Nash rationalization

Chambers and Echenique, *Revealed Preference Theory*, §10.1 (pp. 143-145): definitions and the
claims of the text around them.

The players are the elements of a type `ι`, player `i` has the global strategy set `A i`, and a
strategy profile is an element of `∀ i, A i`. A game form is a product of nonempty sets. A joint
choice function is a choice function of Chapter 2 whose budgets are game forms; its values are
therefore nonempty. Preferences are complete and transitive relations over all strategy profiles.
A unilateral deviation `(s_i', s_-i)` from `s` inside `S` is a profile of `S` that agrees with `s`
except possibly for player `i`; `isNash_iff_update` gives the form of the book.

The set of game forms is not a lattice as printed on p. 144: two disjoint game forms have no lower
bound. Meets exist for intersecting forms, joins always.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

variable {ι : Type*} {A : ι → Type*}

/-- `B` is a **game form** (p. 143): a product of nonempty strategy sets. -/
def IsGameForm (B : Set (∀ i, A i)) : Prop :=
  ∃ S : ∀ i, Set (A i), (∀ i, (S i).Nonempty) ∧ B = Set.univ.pi S

/-- `t` is of the form `(t_i, s_-i)`: only player `i` may have changed strategy. -/
def Deviates (i : ι) (s t : ∀ i, A i) : Prop := ∀ j, j ≠ i → t j = s j

/-- `s` is a **Nash equilibrium** of the game with strategy profiles `B` and preferences `R`
(p. 143). -/
def IsNash (R : ι → (∀ i, A i) → (∀ i, A i) → Prop) (B : Set (∀ i, A i)) (s : ∀ i, A i) : Prop :=
  s ∈ B ∧ ∀ i, ∀ t ∈ B, Deviates i s t → R i s t

/-- The budgets of a **joint choice function** (p. 143) are game forms. -/
def IsJoint (c : ChoiceFunction (∀ i, A i)) : Prop := ∀ B ∈ c.budgets, IsGameForm B

/-- Choice is observed from all game forms (p. 144): `Σ = 𝒮`. -/
def ObservesAllForms (c : ChoiceFunction (∀ i, A i)) : Prop := ∀ B, B ∈ c.budgets ↔ IsGameForm B

/-- `R` **strongly Nash rationalizes** `c` (pp. 143-144). -/
def StronglyNash (R : ι → (∀ i, A i) → (∀ i, A i) → Prop)
    (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {s | IsNash R B s}

/-- `R` **weakly Nash rationalizes** `c` (p. 144). -/
def WeaklyNash (R : ι → (∀ i, A i) → (∀ i, A i) → Prop)
    (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, c.choice B ⊆ {s | IsNash R B s}

/-- `B` is a **line** (p. 144): at most one player has a real choice. -/
def IsLine (B : Set (∀ i, A i)) : Prop := ∃ i, ∀ s ∈ B, ∀ t ∈ B, Deviates i s t

/-- **Persistence under expansion** (p. 144). -/
def PersistentExpansion (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ S S' : ∀ i, Set (A i), (∀ i, (S i).Nonempty) → (∀ i, (S' i).Nonempty) →
    c.choice (Set.univ.pi S) ∩ c.choice (Set.univ.pi S') ⊆
      c.choice (Set.univ.pi fun i => S i ∪ S' i)

/-- The second property of persistence under contraction (p. 144); the larger form is a line. -/
def LineContraction (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ B' ∈ c.budgets, IsLine B' → B ⊆ B' → (c.choice B' ∩ B).Nonempty →
    c.choice B ⊆ c.choice B'

/-- **Persistence under contraction** (p. 144). The first property is condition alpha of
Chapter 2, as the book notes. -/
def PersistentContraction (c : ChoiceFunction (∀ i, A i)) : Prop :=
  c.ConditionAlpha ∧ LineContraction c

/-! ### Basic facts -/

variable {c : ChoiceFunction (∀ i, A i)} {R : ι → (∀ i, A i) → (∀ i, A i) → Prop}

theorem Deviates.refl (i : ι) (s : ∀ i, A i) : Deviates i s s := fun _ _ => rfl

theorem Deviates.symm {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) : Deviates i t s :=
  fun j hj => (h j hj).symm

theorem Deviates.trans {i : ι} {s t u : ∀ i, A i} (h : Deviates i s t) (h' : Deviates i t u) :
    Deviates i s u := fun j hj => (h' j hj).trans (h j hj)

/-- Two profiles that differ only for player `i`, and agree for `i`, are equal. -/
theorem Deviates.eq {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) (hi : t i = s i) : t = s := by
  funext j
  by_cases hj : j = i
  · subst hj
    exact hi
  · exact h j hj

/-- The definition of Nash equilibrium in the notation of the book:
`(s_i, s_-i) ≽_i (s_i', s_-i)` for all `s_i' ∈ S_i`. -/
theorem isNash_iff_update [DecidableEq ι] (S : ∀ i, Set (A i)) (s : ∀ i, A i) :
    IsNash R (Set.univ.pi S) s ↔ (∀ i, s i ∈ S i) ∧
      ∀ i, ∀ a ∈ S i, R i s (Function.update s i a) := by
  simp only [IsNash, Set.mem_univ_pi]
  refine and_congr_right fun hs => forall_congr' fun i => ⟨fun h a ha => ?_, fun h t ht hd => ?_⟩
  · refine h _ (fun j => ?_) fun j hj => Function.update_of_ne hj _ _
    by_cases hj : j = i
    · subst hj
      simpa using ha
    · simpa [Function.update_of_ne hj] using hs j
  · have : t = Function.update s i (t i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj, hd j hj]
    rw [this]
    exact h _ (ht i)

theorem IsGameForm.nonempty {B : Set (∀ i, A i)} (h : IsGameForm B) : B.Nonempty := by
  obtain ⟨S, hS, rfl⟩ := h
  exact Set.univ_pi_nonempty_iff.2 hS

/-- A product of nonempty strategy sets is a game form. -/
theorem isGameForm_pi {S : ∀ i, Set (A i)} (h : ∀ i, (S i).Nonempty) :
    IsGameForm (Set.univ.pi S) := ⟨S, h, rfl⟩

/-- A nonempty set of profiles that differ only for one player is a game form. -/
theorem isGameForm_of_deviates {B : Set (∀ i, A i)} (hB : B.Nonempty) {i : ι} {s : ∀ i, A i}
    (h : ∀ t ∈ B, Deviates i s t) : IsGameForm B := by
  refine ⟨fun j => {a | ∃ t ∈ B, t j = a}, fun j => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hB
    exact ⟨t j, t, ht, rfl⟩
  · ext u
    rw [Set.mem_univ_pi]
    refine ⟨fun hu j => ⟨u, hu, rfl⟩, fun hu => ?_⟩
    obtain ⟨t, ht, hti⟩ := hu i
    have hd : Deviates i t u := by
      intro j hj
      obtain ⟨t', ht', e⟩ := hu j
      rw [← e, h t' ht' j hj, h t ht j hj]
    rwa [hd.eq hti.symm]

/-- The two-element form `{s_i, s_i'} × ∏_{j ≠ i} {s_j}` is the pair of the two profiles. -/
theorem isGameForm_pair {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) :
    IsGameForm ({s, t} : Set (∀ i, A i)) := by
  refine isGameForm_of_deviates ⟨s, by simp⟩ (i := i) (s := s) ?_
  rintro u (rfl | rfl)
  exacts [Deviates.refl _ _, h]

/-- The same pair, written as the product of the book. -/
theorem pair_eq_pi [DecidableEq ι] {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) :
    ({s, t} : Set (∀ i, A i)) =
      Set.univ.pi (Function.update (fun j => ({s j} : Set (A j))) i {s i, t i}) := by
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ_pi]
  constructor
  · rintro (rfl | rfl) j <;> by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
    · subst hj
      simp
    · simp [Function.update_of_ne hj, h j hj]
  · intro hu
    have hd : Deviates i s u := fun j hj => by simpa [Function.update_of_ne hj] using hu j
    have hi := hu i
    simp only [Function.update_self, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    exact hi.imp hd.eq (h.symm.trans hd).eq

/-- The line `S_i × ∏_{j ≠ i} {s_j}` through a profile of `B`. -/
def lineThrough (i : ι) (s : ∀ i, A i) (B : Set (∀ i, A i)) : Set (∀ i, A i) :=
  {t | t ∈ B ∧ Deviates i s t}

/-- The line through `s`, written as the product of the book (p. 146). -/
theorem lineThrough_eq_pi [DecidableEq ι] {i : ι} {s : ∀ i, A i} {S : ∀ i, Set (A i)}
    (hs : ∀ i, s i ∈ S i) : lineThrough i s (Set.univ.pi S) =
      Set.univ.pi fun j => if j = i then S j else {s j} := by
  ext t
  simp only [lineThrough, Set.mem_ofPred_eq, Set.mem_univ_pi]
  constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · simpa [hj] using h1 j
    · simpa [hj] using h2 j hj
  · intro h
    have hd : Deviates i s t := fun j hj => by simpa [hj] using h j
    refine ⟨fun j => ?_, hd⟩
    by_cases hj : j = i
    · simpa [hj] using h j
    · rw [hd j hj]
      exact hs j

theorem isGameForm_lineThrough {i : ι} {s : ∀ i, A i} {B : Set (∀ i, A i)} (hs : s ∈ B) :
    IsGameForm (lineThrough i s B) :=
  isGameForm_of_deviates ⟨s, hs, Deviates.refl _ _⟩ fun _ ht => ht.2

theorem isLine_of_deviates {B : Set (∀ i, A i)} {i : ι} {s : ∀ i, A i}
    (h : ∀ t ∈ B, Deviates i s t) : IsLine B :=
  ⟨i, fun t ht u hu => (h t ht).symm.trans (h u hu)⟩

/-- A line in the words of the book (p. 144): for some `i`, every `S_j` with `j ≠ i` is a
singleton. (The book prints `S_i` for `S_j`.) -/
theorem claim_10_1_isLine_iff {S : ∀ i, Set (A i)} (h : ∀ i, (S i).Nonempty) :
    IsLine (Set.univ.pi S) ↔ ∃ i, ∀ j, j ≠ i → ∃ a, S j = {a} := by
  classical
  refine exists_congr fun i => ⟨fun hl j hj => ?_, fun hl s hs t ht j hj => ?_⟩
  · choose s hs using h
    refine ⟨s j, Set.eq_singleton_iff_unique_mem.2 ⟨hs j, fun a ha => ?_⟩⟩
    have := hl s (Set.mem_univ_pi.2 hs) (Function.update s j a) (Set.mem_univ_pi.2 fun k => by
      by_cases hk : k = j
      · subst hk
        simpa using ha
      · simpa [Function.update_of_ne hk] using hs k) j hj
    simpa using this
  · obtain ⟨a, ha⟩ := hl j hj
    have h1 := Set.mem_univ_pi.1 hs j
    have h2 := Set.mem_univ_pi.1 ht j
    rw [ha] at h1 h2
    exact h2.trans h1.symm

/-! ### Claims of the text -/

/-- Strong Nash rationalization implies weak Nash rationalization (p. 144). -/
theorem StronglyNash.weakly (h : StronglyNash R c) : WeaklyNash R c := fun B hB => (h B hB).subset

/-- "Weak Nash rationalizability by weak orders has no empirical content" (p. 144). -/
theorem claim_10_1_weak_no_content (c : ChoiceFunction (∀ i, A i)) :
    ∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ WeaklyNash R c :=
  ⟨fun _ _ _ => True, fun _ => isPreference_true _, fun B hB _ hs =>
    ⟨c.choice_subset B hB hs, fun _ _ _ _ => trivial⟩⟩

/-- With one player Nash rationalization is the strong rationalization of Chapter 2 (p. 144:
"a line can be understood as a single-agent decision problem"). -/
theorem claim_10_1_one_player [Unique ι] :
    StronglyNash R c ↔ c.StronglyRationalizes (R default) := by
  refine forall₂_congr fun B hB => ?_
  have : {s | IsNash R B s} = {s | s ∈ B ∧ ∀ t ∈ B, R default s t} := by
    ext s
    refine and_congr_right fun _ => ⟨fun h t ht => h default t ht fun j hj =>
      absurd (Subsingleton.elim _ _) hj, fun h i t ht _ => ?_⟩
    rw [Subsingleton.elim i default]
    exact h t ht
  rw [this]

/-- The join of two game forms (p. 144): `∏ (S_i ∪ S_i')` is the least game form that contains
both. -/
theorem claim_10_1_join {S S' : ∀ i, Set (A i)} (h : ∀ i, (S i).Nonempty)
    (h' : ∀ i, (S' i).Nonempty) :
    IsGameForm (Set.univ.pi fun i => S i ∪ S' i) ∧
      Set.univ.pi S ⊆ Set.univ.pi (fun i => S i ∪ S' i) ∧
      Set.univ.pi S' ⊆ Set.univ.pi (fun i => S i ∪ S' i) ∧
      ∀ B, IsGameForm B → Set.univ.pi S ⊆ B → Set.univ.pi S' ⊆ B →
        Set.univ.pi (fun i => S i ∪ S' i) ⊆ B := by
  refine ⟨isGameForm_pi fun i => (h i).inl, Set.pi_mono fun i _ => Set.subset_union_left,
    Set.pi_mono fun i _ => Set.subset_union_right, ?_⟩
  rintro _ ⟨T, -, rfl⟩ h1 h2
  have k1 := (Set.univ_pi_subset_univ_pi_iff.1 h1).resolve_right fun ⟨i, hi⟩ => (h i).ne_empty hi
  have k2 := (Set.univ_pi_subset_univ_pi_iff.1 h2).resolve_right fun ⟨i, hi⟩ => (h' i).ne_empty hi
  exact Set.pi_mono fun i _ => Set.union_subset (k1 i) (k2 i)

/-- The meet of two game forms that intersect (p. 144): their intersection is a game form, hence
the largest one contained in both. -/
theorem claim_10_1_meet {B B' : Set (∀ i, A i)} (hB : IsGameForm B) (hB' : IsGameForm B')
    (h : (B ∩ B').Nonempty) : IsGameForm (B ∩ B') := by
  obtain ⟨S, -, rfl⟩ := hB
  obtain ⟨S', -, rfl⟩ := hB'
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨fun i => S i ∩ S' i, fun i => ⟨s i, h1 i trivial, h2 i trivial⟩, ?_⟩
  ext t
  simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]

/-- **False as printed** (p. 144): under inclusion the game forms, which are nonempty, are not a
lattice. Two disjoint game forms have no common lower bound. -/
theorem claim_10_1_lattice_printed_false :
    ∃ B B' : Set (Fin 2 → Fin 2), IsGameForm B ∧ IsGameForm B' ∧
      ¬ ∃ D, IsGameForm D ∧ D ⊆ B ∧ D ⊆ B' := by
  have h : ∀ s : Fin 2 → Fin 2, IsGameForm {s} := fun s =>
    isGameForm_of_deviates (i := 0) (s := s) ⟨s, rfl⟩ fun t ht => by
      rw [Set.mem_singleton_iff.1 ht]
      exact Deviates.refl _ _
  refine ⟨{![0, 0]}, {![1, 1]}, h _, h _, ?_⟩
  rintro ⟨D, hD, h1, h2⟩
  obtain ⟨s, hs⟩ := hD.nonempty
  have := (Set.mem_singleton_iff.1 (h1 hs)).symm.trans (Set.mem_singleton_iff.1 (h2 hs))
  exact absurd (congrFun this 0) (by decide)

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash rationalizable joint choice functions

Chambers and Echenique, *Revealed Preference Theory*, §10.1.1-10.1.2 (pp. 144-147).

* Theorem 10.5 (Galambos): on a line-closed domain, strong Nash rationalizability by preferences is
  equivalent to N-congruence. The proof uses the strict revealed relation of lines only; with the
  relation printed on p. 146 the order pair need not be acyclic (see `NashExamples`).
* Theorem 10.1 (Sprumont): with choice from all game forms, it is equivalent to persistence under
  expansion and under contraction. It is derived here from Theorem 10.5. Only the number of players
  has to be finite.
* Theorem 10.2: weak Nash rationalizability by strict preferences.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice Relation

variable {ι : Type*} {A : ι → Type*}

/-- `s ≽ᶜ_i t` (p. 146): `s` and `t` differ only for player `i`, and `s` is chosen from some
observed game form that contains `t`. -/
def NashRevealed (c : ChoiceFunction (∀ i, A i)) (i : ι) (s t : ∀ i, A i) : Prop :=
  Deviates i s t ∧ c.Revealed s t

/-- `s ≻ᶜ_i t` as printed on p. 146: `s` and `t` differ only for player `i`, and `s` is chosen
and `t` rejected from some observed game form. -/
def NashStrictlyRevealed (c : ChoiceFunction (∀ i, A i)) (i : ι) (s t : ∀ i, A i) : Prop :=
  Deviates i s t ∧ c.StrictlyRevealed s t

/-- The strict revealed relation restricted to lines of player `i`: this is what the proof of
Theorem 10.5 needs. -/
def LineStrictlyRevealed (c : ChoiceFunction (∀ i, A i)) (i : ι) (s t : ∀ i, A i) : Prop :=
  ∃ B ∈ c.budgets, (∀ u ∈ B, Deviates i s u) ∧ s ∈ B ∧ t ∈ B ∧ s ∈ c.choice B ∧ t ∉ c.choice B

/-- The domain is **line-closed** (p. 146). -/
def LineClosed (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ s ∈ B, ∀ i, lineThrough i s B ∈ c.budgets

/-- **N-congruence** (p. 146). -/
def NCongruent (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ s ∈ B,
    (∀ i, ∀ t ∈ B, Deviates i s t → TransGen (NashRevealed c i) s t) → s ∈ c.choice B

variable {c : ChoiceFunction (∀ i, A i)} {R : ι → (∀ i, A i) → (∀ i, A i) → Prop}

/-- The set of all game forms is line-closed (p. 146). -/
theorem ObservesAllForms.lineClosed (h : ObservesAllForms c) : LineClosed c :=
  fun _ _ _ hs _ => (h _).2 (isGameForm_lineThrough hs)

/-- `(≽ᶜ_i)ᵀ ⊆ ≽_i` for every strongly Nash rationalizing family of preferences (p. 146). -/
theorem StronglyNash.of_transGen (h : StronglyNash R c) (hR : ∀ i, IsPreference (R i)) {i : ι}
    {s t : ∀ i, A i} (hst : TransGen (NashRevealed c i) s t) : R i s t := by
  refine claim_1_3_transGen_eq_inter.1 hst _ (hR i).trans ?_
  rintro a b ⟨hd, B, hB, -, hb, hc⟩
  rw [h B hB] at hc
  exact hc.2 i b hb hd

/-- Under N-congruence the revealed pair of lines is acyclic (the corrected step in the proof of
Theorem 10.5). -/
theorem nCongruent_acyclic (hN : NCongruent c) (i : ι) :
    AcyclicPair (NashRevealed c i) (LineStrictlyRevealed c i) := by
  have hop : IsOrderPair (NashRevealed c i) (LineStrictlyRevealed c i) :=
    fun s t ⟨B, hB, hl, hs, ht, hc, _⟩ => ⟨hl t ht, B, hB, hs, ht, hc⟩
  rw [claim_1_3_acyclic_iff_transGen hop]
  rintro ⟨t, s, hts, B, hB, hl, hs, ht, hc, hn⟩
  refine hn (hN B hB t ht fun j u hu hd => ?_)
  by_cases hj : j = i
  · subst hj
    exact hts.tail ⟨hl u hu, B, hB, hs, hu, hc⟩
  · have hut : u = t := by
      refine Deviates.eq (i := i) ((hl t ht).symm.trans (hl u hu)) (hd i fun h => hj h.symm)
    obtain ⟨b, ⟨-, D, hD, h1, -, h3⟩, -⟩ := TransGen.head'_iff.1 hts
    rw [hut]
    exact TransGen.single ⟨Deviates.refl _ _, D, hD, h1, h1, h3⟩

/-- **Theorem 10.5** (Galambos; Chambers-Echenique, p. 146): on a line-closed domain a joint choice
function is strongly Nash rationalizable by preference relations iff it satisfies N-congruence. No
finiteness is needed. -/
theorem theorem_10_5 (hl : LineClosed c) :
    (∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) ↔
      NCongruent c := by
  constructor
  · rintro ⟨R, hR, h⟩ B hB s hs hT
    rw [h B hB]
    exact ⟨hs, fun i t ht hd => h.of_transGen hR (hT i t ht hd)⟩
  · intro hN
    have hex : ∀ i, ∃ V, IsPreference V ∧ OrderPairExtends V (StrictPart V) (NashRevealed c i)
        (LineStrictlyRevealed c i) := fun i =>
      (theorem_1_5 fun s t ⟨B, hB, hl, hs, ht, hc, _⟩ => ⟨hl t ht, B, hB, hs, ht, hc⟩).2
        (nCongruent_acyclic hN i)
    choose R hR hE using hex
    refine ⟨R, hR, fun B hB => Set.Subset.antisymm (fun s hs => ?_) ?_⟩
    · exact ⟨c.choice_subset B hB hs, fun i t ht hd =>
        (hE i).1 _ _ ⟨hd, B, hB, c.choice_subset B hB hs, ht, hs⟩⟩
    · rintro s ⟨hs, hnash⟩
      refine hN B hB s hs fun i t ht hd => TransGen.single ⟨hd, lineThrough i s B, hl B hB s hs i,
        ⟨hs, Deviates.refl _ _⟩, ⟨ht, hd⟩, ?_⟩
      by_contra hn
      obtain ⟨u, hu⟩ := c.choice_nonempty _ (hl B hB s hs i)
      have hu' := c.choice_subset _ (hl B hB s hs i) hu
      exact ((hE i).2 u s ⟨_, hl B hB s hs i, fun v hv => hu'.2.symm.trans hv.2, hu',
        ⟨hs, Deviates.refl _ _⟩, hu, hn⟩).2 (hnash i u hu'.1 hu'.2)

/-! ### Theorem 10.1 -/

/-- Persistence under expansion is necessary (p. 144). -/
theorem claim_10_1_expansion_necessary (hc : ObservesAllForms c) (h : StronglyNash R c) :
    PersistentExpansion c := by
  rintro S S' hS hS' s ⟨h1, h2⟩
  rw [h _ ((hc _).2 (isGameForm_pi hS))] at h1
  rw [h _ ((hc _).2 (isGameForm_pi hS'))] at h2
  rw [h _ ((hc _).2 (isGameForm_pi fun i => (hS i).inl))]
  have m1 := Set.mem_univ_pi.1 h1.1
  have m2 := Set.mem_univ_pi.1 h2.1
  refine ⟨Set.mem_univ_pi.2 fun i => Or.inl (m1 i), fun i t ht hd => ?_⟩
  rcases Set.mem_univ_pi.1 ht i with hi | hi
  · refine h1.2 i t (Set.mem_univ_pi.2 fun j => ?_) hd
    by_cases hj : j = i
    · subst hj
      exact hi
    · rw [hd j hj]
      exact m1 j
  · refine h2.2 i t (Set.mem_univ_pi.2 fun j => ?_) hd
    by_cases hj : j = i
    · subst hj
      exact hi
    · rw [hd j hj]
      exact m2 j

/-- Persistence under contraction is necessary, on every domain. The first part needs no property
of the relations. -/
theorem claim_10_1_contraction_necessary (hR : ∀ i, IsPreference (R i)) (h : StronglyNash R c) :
    PersistentContraction c := by
  constructor
  · rintro B hB B' hB' hsub s ⟨hs, hsB⟩
    rw [h B' hB'] at hs
    rw [h B hB]
    exact ⟨hsB, fun i t ht hd => hs.2 i t (hsub ht) hd⟩
  · rintro B hB B' hB' ⟨i, hi⟩ hsub ⟨t, ht, htB⟩ s hs
    rw [h B' hB'] at ht ⊢
    rw [h B hB] at hs
    refine ⟨hsub hs.1, fun j u hu hd => ?_⟩
    by_cases hj : j = i
    · subst hj
      exact (hR j).trans _ _ _ (hs.2 j t htB (hi s (hsub hs.1) t ht.1))
        (ht.2 j u hu (hi t ht.1 u hu))
    · have : u = s := (hi s (hsub hs.1) u hu).eq (hd i fun h => hj h.symm)
      rw [this]
      exact (hR j).refl s

/-- A profile that is chosen against every unilateral deviation in pairs is chosen. This is the
inductive use of persistence under expansion on p. 145. -/
theorem mem_choice_of_pairs [Finite ι] (hc : ObservesAllForms c) (hE : PersistentExpansion c)
    (hC : PersistentContraction c) {B : Set (∀ i, A i)} (hB : IsGameForm B) {s : ∀ i, A i}
    (hs : s ∈ B) (h : ∀ i, ∀ t ∈ B, Deviates i s t → s ∈ c.choice {s, t}) : s ∈ c.choice B := by
  classical
  obtain ⟨S, hS, rfl⟩ := hB
  have hs' := Set.mem_univ_pi.1 hs
  have hline : ∀ i, s ∈ c.choice (lineThrough i s (Set.univ.pi S)) := by
    intro i
    have hL := (hc _).2 (isGameForm_lineThrough (i := i) hs)
    obtain ⟨t, ht⟩ := c.choice_nonempty _ hL
    have htL := c.choice_subset _ hL ht
    refine hC.2 {s, t} ((hc _).2 (isGameForm_pair htL.2)) _ hL
      (isLine_of_deviates fun _ hu => hu.2) ?_ ⟨t, ht, by simp⟩ (h i t htL.1 htL.2)
    rintro u (rfl | rfl)
    exacts [⟨hs, Deviates.refl _ _⟩, htL]
  have hne : ∀ (J : Finset ι) j, (if j ∈ J then S j else {s j} : Set (A j)).Nonempty := by
    intro J j
    split_ifs
    exacts [hS j, ⟨s j, rfl⟩]
  have hJ : ∀ J : Finset ι, s ∈ c.choice (Set.univ.pi fun j => if j ∈ J then S j else {s j}) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have hf := (hc _).2 (isGameForm_pi (hne ∅))
      obtain ⟨t, ht⟩ := c.choice_nonempty _ hf
      have : t = s := by
        funext j
        simpa using Set.mem_univ_pi.1 (c.choice_subset _ hf ht) j
      rwa [this] at ht
    | insert i J _ ih =>
      have hi := hline i
      rw [lineThrough_eq_pi hs'] at hi
      have hne' : ∀ j, (if j = i then S j else {s j} : Set (A j)).Nonempty := by
        intro j
        split_ifs
        exacts [hS j, ⟨s j, rfl⟩]
      have hset : (fun j => if j ∈ insert i J then S j else {s j}) = fun j =>
          (if j ∈ J then S j else {s j} : Set (A j)) ∪ if j = i then S j else {s j} := by
        funext j
        have gen : ∀ (p q : Prop) [Decidable p] [Decidable q],
            (if q ∨ p then S j else {s j} : Set (A j)) =
              (if p then S j else {s j}) ∪ if q then S j else {s j} := by
          intro p q _ _
          by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, hs' j]
        simpa only [Finset.mem_insert] using gen (j ∈ J) (j = i)
      rw [hset]
      exact hE _ _ (hne J) hne' ⟨ih, hi⟩
  cases nonempty_fintype ι
  simpa using hJ Finset.univ

/-- The revealed preference of p. 145, `s ∈ c({s_i, s_i'} × ∏ {s_j})`, is transitive. -/
theorem claim_10_1_pair_transitive (hc : ObservesAllForms c) (hC : PersistentContraction c) {i : ι}
    {s t u : ∀ i, A i} (hst : Deviates i s t) (h1 : s ∈ c.choice {s, t}) (htu : Deviates i t u)
    (h2 : t ∈ c.choice {t, u}) : s ∈ c.choice {s, u} := by
  have hd : ∀ v ∈ ({s, t, u} : Set (∀ i, A i)), Deviates i s v := by
    rintro v (rfl | rfl | rfl)
    exacts [Deviates.refl _ _, hst, hst.trans htu]
  have hT := (hc _).2 (isGameForm_of_deviates ⟨s, by simp⟩ hd)
  have hl := isLine_of_deviates hd
  have key : ∀ {a b}, Deviates i a b → a ∈ c.choice {a, b} →
      ({a, b} : Set (∀ i, A i)) ⊆ {s, t, u} → b ∈ c.choice {s, t, u} →
      a ∈ c.choice {s, t, u} := fun hab ha hsub hb =>
    hC.2 _ ((hc _).2 (isGameForm_pair hab)) _ hT hl hsub ⟨_, hb, by simp⟩ ha
  have hs : s ∈ c.choice {s, t, u} := by
    obtain ⟨v, hv⟩ := c.choice_nonempty _ hT
    rcases c.choice_subset _ hT hv with rfl | rfl | rfl
    · exact hv
    · exact key hst h1 (by grind) hv
    · exact key hst h1 (by grind) (key htu h2 (by grind) hv)
  exact hC.1 _ ((hc _).2 (isGameForm_pair (hst.trans htu))) _ hT (by grind) ⟨hs, by simp⟩

/-- With choice from all game forms, the two persistence axioms are together equivalent to
N-congruence. -/
theorem nCongruent_of_persistent [Finite ι] (hc : ObservesAllForms c) (hE : PersistentExpansion c)
    (hC : PersistentContraction c) : NCongruent c := by
  intro B hB s hs hT
  refine mem_choice_of_pairs hc hE hC ((hc B).1 hB) hs fun i t ht hd => ?_
  have : Deviates i s t ∧ s ∈ c.choice {s, t} := by
    refine claim_1_3_transGen_eq_inter.1 (hT i t ht hd)
      (fun s t => Deviates i s t ∧ s ∈ c.choice {s, t}) (fun x y z hxy hyz =>
        ⟨hxy.1.trans hyz.1, claim_10_1_pair_transitive hc hC hxy.1 hxy.2 hyz.1 hyz.2⟩) ?_
    rintro a b ⟨hab, D, hD, ha, hb, hca⟩
    exact ⟨hab, hC.1 _ ((hc _).2 (isGameForm_pair hab)) D hD (by
      rintro v (rfl | rfl)
      exacts [ha, hb]) ⟨hca, by simp⟩⟩
  exact this.2

/-- **Theorem 10.1** (Sprumont; Chambers-Echenique, p. 145): a joint choice function observed on
all game forms is strongly Nash rationalizable by preference relations iff it satisfies persistence
under expansion and persistence under contraction. -/
theorem theorem_10_1 [Finite ι] (hc : ObservesAllForms c) :
    (∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) ↔
      PersistentExpansion c ∧ PersistentContraction c :=
  ⟨fun ⟨_, hR, h⟩ => ⟨claim_10_1_expansion_necessary hc h, claim_10_1_contraction_necessary hR h⟩,
    fun h => (theorem_10_5 hc.lineClosed).2 (nCongruent_of_persistent hc h.1 h.2)⟩

/-! ### Theorem 10.2 -/

/-- **Theorem 10.2** (Chambers-Echenique, p. 145; the book omits the proof): a joint choice function
observed on all game forms is weakly Nash rationalizable by strict preference relations iff every
chosen profile is the only choice from each pair formed with a unilateral deviation. The pair is the
form `{s_i', s_i} × ∏_{j ≠ i} {s_j}` (`pair_eq_pi`). No finiteness is needed. -/
theorem theorem_10_2 (hc : ObservesAllForms c) :
    (∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop,
      (∀ i, IsStrictPreference (R i)) ∧ WeaklyNash R c) ↔
      ∀ B ∈ c.budgets, ∀ s ∈ c.choice B, ∀ i, ∀ t ∈ B, Deviates i s t → c.choice {t, s} = {s} := by
  constructor
  · rintro ⟨R, hR, h⟩ B hB s hs i t ht hd
    have hp := (hc _).2 (isGameForm_pair hd.symm)
    have hst := (h B hB hs).2 i t ht hd
    have hsub : c.choice {t, s} ⊆ {s} := by
      intro u hu
      rcases c.choice_subset _ hp hu with rfl | hus
      · by_contra hne
        exact (hR i).antisymm u s hne ((h _ hp hu).2 i s (by simp) hd.symm) hst
      · exact hus
    exact (Set.subset_singleton_iff_eq.1 hsub).resolve_left (c.choice_nonempty _ hp).ne_empty
  · intro h
    let P : ι → (∀ i, A i) → (∀ i, A i) → Prop := fun i s t =>
      Deviates i s t ∧ s ≠ t ∧ c.choice {t, s} = {s}
    have hac : ∀ i, AcyclicRel (P i) := by
      intro i
      unfold AcyclicRel
      rw [claim_1_3_acyclic_iff_transGen fun _ _ => id]
      rintro ⟨y, x, hyx, hxy⟩
      have hxx : TransGen (P i) x x := TransGen.head hxy hyx
      have hdev : ∀ {t}, TransGen (P i) x t → Deviates i x t := fun ht =>
        claim_1_3_transGen_eq_inter.1 ht _ (fun _ _ _ => Deviates.trans) fun _ _ hab => hab.1
      let Z : Set (∀ i, A i) := {t | TransGen (P i) x t ∧ TransGen (P i) t x}
      have hZ := (hc Z).2 (isGameForm_of_deviates ⟨x, hxx, hxx⟩ fun t ht => hdev ht.1)
      obtain ⟨k, hk⟩ := c.choice_nonempty _ hZ
      have hkZ := c.choice_subset _ hZ hk
      obtain ⟨z, hxz, hzk⟩ := TransGen.tail'_iff.1 hkZ.1
      have hzZ : z ∈ Z := by
        refine ⟨?_, TransGen.head hzk hkZ.2⟩
        rcases reflTransGen_iff_eq_or_transGen.1 hxz with rfl | h'
        exacts [hxx, h']
      have h1 := h Z hZ k hk i z hzZ hzk.1.symm
      have h2 := hzk.2.2
      rw [Set.pair_comm, h1] at h2
      exact hzk.2.1 (Set.singleton_eq_singleton_iff.1 h2).symm
    choose R hR hP using fun i => exists_strictPreference_of_acyclicRel (hac i)
    refine ⟨R, hR, fun B hB s hs => ⟨c.choice_subset B hB hs, fun i t ht hd => ?_⟩⟩
    by_cases hst : s = t
    · rw [hst]
      exact (hR i).isPreference.refl t
    · exact (hP i s t ⟨hd, hst, h B hB s hs i t ht hd⟩).1

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two players: squares of profiles and a common preference

Tool for Theorems 10.4 and 10.6 of Chambers and Echenique, *Revealed Preference Theory*
(pp. 146-147). With two players `i₀ ≠ i₁` the profiles form a grid. `twoPlayer_preference` restates
`grid_exists_preference` for profiles: comparisons `U₀` along deviations of `i₀` and `U₁` along
deviations of `i₁` are contained in one preference relation when they satisfy two conditions on
squares `a, b, d, e` of profiles.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

variable {ι : Type*} {A : ι → Type*} {i₀ i₁ : ι}

theorem exists_two_players (h : Nat.card ι = 2) :
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ ∀ i, i = i₀ ∨ i = i₁ := by
  obtain ⟨x, y, hne, hu⟩ := Nat.card_eq_two_iff.1 h
  exact ⟨x, y, hne, fun i => by simpa using hu.symm.subset (Set.mem_univ i)⟩

/-- A profile that arises from `s` by a deviation of `i` and also by one of `j ≠ i` is `s`. -/
theorem Deviates.eq_of_ne {i j : ι} (hij : i ≠ j) {s t : ∀ i, A i} (h : Deviates i s t)
    (h' : Deviates j s t) : t = s := h.eq (h' i hij)

/-- The four corners `a, b, d, e` of a square of profiles, in cyclic order. -/
structure IsSquare (i₀ i₁ : ι) (a b d e : ∀ i, A i) : Prop where
  ab : Deviates i₁ a b
  bd : Deviates i₀ b d
  de : Deviates i₁ d e
  ea : Deviates i₀ e a

/-- The set of corners. -/
def corners (a b d e : ∀ i, A i) : Set (∀ i, A i) := {a, b, d, e}

/-- The corners of a square form a game form. -/
theorem IsSquare.isGameForm (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {a b d e : ∀ i, A i} (h : IsSquare i₀ i₁ a b d e) : IsGameForm (corners a b d e) := by
  refine ⟨fun i => {a i, d i}, fun i => ⟨a i, by simp⟩, ?_⟩
  have ext' : ∀ {u v : ∀ i, A i}, u i₀ = v i₀ → u i₁ = v i₁ → u = v := fun h0 h1 => by
    funext i
    rcases hall i with rfl | rfl
    exacts [h0, h1]
  have b0 := h.ab i₀ hne
  have b1 := h.bd i₁ hne.symm
  have e0 := h.de i₀ hne
  have e1 := h.ea i₁ hne.symm
  ext u
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ_pi]
  constructor
  · rintro (rfl | rfl | rfl | rfl) i
    · exact Or.inl rfl
    · rcases hall i with rfl | rfl
      exacts [Or.inl b0, Or.inr b1.symm]
    · exact Or.inr rfl
    · rcases hall i with rfl | rfl
      exacts [Or.inr e0, Or.inl e1.symm]
  · intro hu
    rcases hu i₀ with h0 | h0 <;> rcases hu i₁ with h1 | h1
    · exact Or.inl (ext' h0 h1)
    · exact Or.inr (Or.inl (ext' (h0.trans b0.symm) (h1.trans b1)))
    · exact Or.inr (Or.inr (Or.inr (ext' (h0.trans e0.symm) (h1.trans e1))))
    · exact Or.inr (Or.inr (Or.inl (ext' h0 h1)))

/-- Nash equilibria among the corners of a square: only the two neighbours matter. -/
theorem IsSquare.isNash_iff (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {R : ι → (∀ i, A i) → (∀ i, A i) → Prop} (hR : ∀ i, IsPreference (R i))
    {a b d e : ∀ i, A i} (h : IsSquare i₀ i₁ a b d e) :
    (IsNash R (corners a b d e) a ↔ R i₁ a b ∧ R i₀ a e) ∧
      (IsNash R (corners a b d e) b ↔ R i₁ b a ∧ R i₀ b d) ∧
      (IsNash R (corners a b d e) d ↔ R i₁ d e ∧ R i₀ d b) ∧
      (IsNash R (corners a b d e) e ↔ R i₁ e d ∧ R i₀ e a) := by
  have gen : ∀ {x y z w : ∀ i, A i} {B : Set (∀ i, A i)}, Deviates i₁ x y → Deviates i₀ x z →
      Deviates i₀ y w → Deviates i₁ z w → x ∈ B → y ∈ B → z ∈ B →
      (∀ t ∈ B, t = x ∨ t = y ∨ t = z ∨ t = w) → (IsNash R B x ↔ R i₁ x y ∧ R i₀ x z) := by
    intro x y z w B hxy hxz hyw hzw hx hy hz hB
    refine ⟨fun hn => ⟨hn.2 _ _ hy hxy, hn.2 _ _ hz hxz⟩, fun ⟨h1, h0⟩ => ⟨hx, fun i t ht hd => ?_⟩⟩
    rcases hall i with rfl | rfl
    · rcases hB t ht with rfl | rfl | rfl | rfl
      · exact (hR _).refl _
      · rw [hxy.eq_of_ne hne.symm hd]
        exact (hR _).refl _
      · exact h0
      · rwa [hzw.eq_of_ne hne.symm (hxz.symm.trans hd)]
    · rcases hB t ht with rfl | rfl | rfl | rfl
      · exact (hR _).refl _
      · exact h1
      · rw [hxz.eq_of_ne hne hd]
        exact (hR _).refl _
      · rwa [hyw.eq_of_ne hne (hxy.symm.trans hd)]
  refine ⟨gen h.ab h.ea.symm h.bd h.de.symm ?_ ?_ ?_ ?_,
    gen h.ab.symm h.bd h.ea.symm h.de ?_ ?_ ?_ ?_, gen h.de h.bd.symm h.ea h.ab.symm ?_ ?_ ?_ ?_,
    gen h.de.symm h.ea h.bd.symm h.ab ?_ ?_ ?_ ?_⟩ <;>
    simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

/-- One preference relation contains the comparisons along the deviations of both players. -/
theorem twoPlayer_preference (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {U₀ U₁ : (∀ i, A i) → (∀ i, A i) → Prop} (h0 : IsPreference U₀) (h1 : IsPreference U₁)
    (hcross : ∀ a b d e, IsSquare i₀ i₁ a b d e → ¬ U₁ b a → ¬ U₁ e d → ¬ U₀ e a → ¬ U₀ b d →
      False)
    (hsq : ∀ a b d e, IsSquare i₀ i₁ a b d e → U₁ a b → U₀ b d → U₁ d e → U₀ e a →
      U₁ b a ∧ U₀ d b) :
    ∃ V : (∀ i, A i) → (∀ i, A i) → Prop, IsPreference V ∧
      (∀ s t, Deviates i₀ s t → U₀ s t → V t s ∧ (¬ U₀ t s → ¬ V s t)) ∧
      ∀ s t, Deviates i₁ s t → U₁ s t → V t s ∧ (¬ U₁ t s → ¬ V s t) := by
  classical
  rcases isEmpty_or_nonempty (∀ i, A i) with hE | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ _ => True, isPreference_true _, fun s => hE.elim s, fun s => hE.elim s⟩
  let mk : A i₀ → A i₁ → ∀ i, A i := fun x y =>
    Function.update (Function.update s₀ i₀ x) i₁ y
  have m0 : ∀ x y, mk x y i₀ = x := fun x y => by simp [mk, Function.update_of_ne hne]
  have m1 : ∀ x y, mk x y i₁ = y := fun x y => by simp [mk]
  have ext' : ∀ {u v : ∀ i, A i}, u i₀ = v i₀ → u i₁ = v i₁ → u = v := fun h0 h1 => by
    funext i
    rcases hall i with rfl | rfl
    exacts [h0, h1]
  have eta : ∀ s : ∀ i, A i, mk (s i₀) (s i₁) = s := fun s => ext' (m0 _ _) (m1 _ _)
  have d1 : ∀ x y y', Deviates i₁ (mk x y) (mk x y') := fun x y y' j hj => by
    obtain rfl := (hall j).resolve_right hj
    rw [m0, m0]
  have d0 : ∀ x x' y, Deviates i₀ (mk x y) (mk x' y) := fun x x' y j hj => by
    obtain rfl := (hall j).resolve_left hj
    rw [m1, m1]
  have hG : GridOrders (fun r c c' => U₁ (mk r c) (mk r c'))
      (fun c r r' => U₀ (mk r c) (mk r' c)) :=
    { row := fun r => ⟨fun _ _ => h1.complete _ _, fun _ _ _ => h1.trans _ _ _⟩
      col := fun c => ⟨fun _ _ => h0.complete _ _, fun _ _ _ => h0.trans _ _ _⟩
      crossing := fun r r' c c' => hcross (mk r c) (mk r c') (mk r' c') (mk r' c)
        ⟨d1 _ _ _, d0 _ _ _, d1 _ _ _, d0 _ _ _⟩
      square := fun r r' c c' => hsq (mk r c) (mk r c') (mk r' c') (mk r' c)
        ⟨d1 _ _ _, d0 _ _ _, d1 _ _ _, d0 _ _ _⟩ }
  obtain ⟨V, hV, w, st⟩ := grid_exists_preference hG
  refine ⟨fun s t => V (s i₀, s i₁) (t i₀, t i₁), ⟨fun _ _ => hV.complete _ _,
    fun _ _ _ => hV.trans _ _ _⟩, fun s t hd hs => ?_, fun s t hd hs => ?_⟩
  · have e : t i₁ = s i₁ := hd i₁ hne.symm
    have hg : GridStep (fun r c c' => U₁ (mk r c) (mk r c'))
        (fun c r r' => U₀ (mk r c) (mk r' c)) (s i₀, s i₁) (t i₀, t i₁) := by
      refine ⟨?_, ?_⟩
      · simp only [e]
        exact h1.refl _
      · change U₀ (mk (s i₀) (t i₁)) (mk (t i₀) (t i₁))
        rwa [eta, e, eta]
    refine ⟨w _ _ hg, fun hn => (st _ _ hg fun hf => hn ?_).2⟩
    have := hf.2
    change U₀ (mk (t i₀) (t i₁)) (mk (s i₀) (t i₁)) at this
    rwa [eta, e, eta] at this
  · have e : t i₀ = s i₀ := hd i₀ hne
    have hg : GridStep (fun r c c' => U₁ (mk r c) (mk r c'))
        (fun c r r' => U₀ (mk r c) (mk r' c)) (s i₀, s i₁) (t i₀, t i₁) := by
      refine ⟨?_, ?_⟩
      · change U₁ (mk (s i₀) (s i₁)) (mk (s i₀) (t i₁))
        rwa [eta, ← e, eta]
      · simp only [e]
        exact h0.refl _
    refine ⟨w _ _ hg, fun hn => (st _ _ hg fun hf => hn ?_).2⟩
    have := hf.1
    change U₁ (mk (s i₀) (t i₁)) (mk (s i₀) (s i₁)) at this
    rwa [eta, ← e, eta] at this

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Zero-sum rationalization

Chambers and Echenique, *Revealed Preference Theory*, §10.1.3 (p. 147). Two players, choice from all
game forms. Theorem 10.6 (SangMok Lee), whose proof the book omits: a choice function is strongly
Nash rationalizable by a zero-sum game iff it satisfies persistence under expansion, persistence
under contraction, and is interchangeable. The strategy sets may be infinite.

Proof of sufficiency: Theorem 10.1 gives a preference for each player. Order profiles that differ
in one coordinate by the preference of player 1, or by the reversed preference of player 2.
Existence of an equilibrium in every `2 × 2` form and interchangeability are exactly the
two conditions on squares of `twoPlayer_preference`, so one preference relation contains everything.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

variable {A : Fin 2 → Type*} {c : ChoiceFunction (∀ i, A i)}
  {V : (∀ i, A i) → (∀ i, A i) → Prop}

/-- The zero-sum game of `V` (p. 147): player 1 has the preference `V`, player 2 its dual. -/
def zeroSum (V : (∀ i, A i) → (∀ i, A i) → Prop) :
    Fin 2 → (∀ i, A i) → (∀ i, A i) → Prop := ![V, fun s t => V t s]

/-- `c` is **interchangeable** (p. 147): `{s} ∨ {s'} = ∏ {s_i, s_i'}` is contained in `c(S)` for all
`s, s' ∈ c(S)`. -/
def Interchangeable {ι : Type*} {A : ι → Type*} (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ s ∈ c.choice B, ∀ t ∈ c.choice B,
    Set.univ.pi (fun i => ({s i, t i} : Set (A i))) ⊆ c.choice B

theorem zeroSum_isPreference (hV : IsPreference V) (i : Fin 2) : IsPreference (zeroSum V i) := by
  fin_cases i
  · exact hV
  · exact ⟨fun s t => hV.complete t s, fun s t u h h' => hV.trans _ _ _ h' h⟩

/-- Equilibria of zero-sum games are interchangeable (pp. 147, 156). -/
theorem claim_10_1_zeroSum_interchangeable (hV : IsPreference V) {B : Set (∀ i, A i)}
    (hB : IsGameForm B) {s t : ∀ i, A i} (hs : IsNash (zeroSum V) B s)
    (ht : IsNash (zeroSum V) B t) {u : ∀ i, A i} (hu : ∀ i, u i = s i ∨ u i = t i) :
    IsNash (zeroSum V) B u := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ext' : ∀ {u v : ∀ i, A i}, u 0 = v 0 → u 1 = v 1 → u = v := fun h0 h1 => by
    funext i
    fin_cases i
    exacts [h0, h1]
  obtain ⟨S, -, rfl⟩ := hB
  -- the mixed profile `(s 0, t 1)` for any two equilibria
  have key : ∀ {s t : ∀ i, A i}, IsNash (zeroSum V) (Set.univ.pi S) s →
      IsNash (zeroSum V) (Set.univ.pi S) t →
      IsNash (zeroSum V) (Set.univ.pi S) (Function.update s 1 (t 1)) := by
    intro s t hs ht
    have ms := Set.mem_univ_pi.1 hs.1
    have mt := Set.mem_univ_pi.1 ht.1
    set p := Function.update s 1 (t 1) with hp
    set q := Function.update t 1 (s 1) with hq
    have p0 : p 0 = s 0 := by simp [hp]
    have p1 : p 1 = t 1 := by simp [hp]
    have q0 : q 0 = t 0 := by simp [hq]
    have q1 : q 1 = s 1 := by simp [hq]
    have mp : p ∈ Set.univ.pi S := Set.mem_univ_pi.2 (Fin.forall_fin_two.2
      ⟨p0 ▸ ms 0, p1 ▸ mt 1⟩)
    have mq : q ∈ Set.univ.pi S := Set.mem_univ_pi.2 (Fin.forall_fin_two.2
      ⟨q0 ▸ mt 0, q1 ▸ ms 1⟩)
    have dev0 : ∀ {u v : ∀ i, A i}, v 1 = u 1 → Deviates 0 u v := fun h j hj => by
      obtain rfl : j = 1 := by lia
      exact h
    have dev1 : ∀ {u v : ∀ i, A i}, v 0 = u 0 → Deviates 1 u v := fun h j hj => by
      obtain rfl : j = 0 := by lia
      exact h
    have h1 : V s q := hs.2 0 q mq (dev0 q1)
    have h2 : V p s := hs.2 1 p mp (dev1 p0)
    have h3 : V t p := ht.2 0 p mp (dev0 p1)
    have h4 : V q t := ht.2 1 q mq (dev1 q0)
    have hpt : V p t := hV.trans _ _ _ h2 (hV.trans _ _ _ h1 h4)
    have hsp : V s p := hV.trans _ _ _ h1 (hV.trans _ _ _ h4 h3)
    refine ⟨mp, fun i v hv hd => ?_⟩
    fin_cases i
    · have : v 1 = p 1 := hd 1 (by decide)
      exact hV.trans _ _ _ hpt (ht.2 0 v hv (dev0 (this.trans p1)))
    · have : v 0 = p 0 := hd 0 (by decide)
      exact hV.trans _ _ _ (hs.2 1 v hv (dev1 (this.trans p0))) hsp
  rcases hu 0 with h0 | h0 <;> rcases hu 1 with h1 | h1
  · rwa [ext' h0 h1]
  · have e : u = Function.update s 1 (t 1) := ext' (by simp [h0]) (by simp [h1])
    rw [e]
    exact key hs ht
  · have e : u = Function.update t 1 (s 1) := ext' (by simp [h0]) (by simp [h1])
    rw [e]
    exact key ht hs
  · rwa [ext' h0 h1]

/-- **Theorem 10.6** (SangMok Lee; Chambers-Echenique, p. 147): a choice function on all game forms
of two players is strongly Nash rationalizable by a zero-sum game iff it satisfies persistence
under expansion and under contraction and is interchangeable. -/
theorem theorem_10_6 (hc : ObservesAllForms c) :
    (∃ V, IsPreference V ∧ StronglyNash (zeroSum V) c) ↔
      PersistentExpansion c ∧ PersistentContraction c ∧ Interchangeable c := by
  constructor
  · rintro ⟨V, hV, h⟩
    refine ⟨claim_10_1_expansion_necessary hc h,
      claim_10_1_contraction_necessary (zeroSum_isPreference hV) h, fun B hB s hs t ht u hu => ?_⟩
    rw [h B hB] at hs ht ⊢
    exact claim_10_1_zeroSum_interchangeable hV ((hc B).1 hB) hs ht fun i => by
      simpa using Set.mem_univ_pi.1 hu i
  · rintro ⟨hE, hC, hI⟩
    obtain ⟨R, hR, h⟩ := (theorem_10_1 hc).2 ⟨hE, hC⟩
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    obtain ⟨V, hV, v0, v1⟩ := twoPlayer_preference (A := A) hne hall
      (U₀ := fun s t => R 0 t s) (U₁ := R 1)
      ⟨fun s t => (hR 0).complete t s, fun s t u h h' => (hR 0).trans _ _ _ h' h⟩ (hR 1)
      (fun a b d e hs x1 x2 x3 x4 => by
        have hB := (hc _).2 (hs.isGameForm hne hall)
        obtain ⟨na, nb, nd, ne⟩ := hs.isNash_iff hne hall hR
        obtain ⟨x, hx⟩ := c.choice_nonempty _ hB
        have hxB := c.choice_subset _ hB hx
        rw [h _ hB] at hx
        rcases hxB with rfl | rfl | rfl | rfl
        exacts [x3 (na.1 hx).2, x1 (nb.1 hx).1, x4 (nd.1 hx).2, x2 (ne.1 hx).1])
      (fun a b d e hs x1 x2 x3 x4 => by
        have hB := (hc _).2 (hs.isGameForm hne hall)
        obtain ⟨na, nb, nd, -⟩ := hs.isNash_iff hne hall hR
        have ha : a ∈ c.choice (corners a b d e) := by
          rw [h _ hB]
          exact na.2 ⟨x1, x4⟩
        have hd : d ∈ c.choice (corners a b d e) := by
          rw [h _ hB]
          exact nd.2 ⟨x3, x2⟩
        have hb := hI _ hB a ha d hd (a := b) (Set.mem_univ_pi.2 fun i => by
          rcases hall i with rfl | rfl
          · exact Or.inl (hs.ab 0 hne)
          · exact Or.inr (hs.bd 1 hne.symm).symm)
        rw [h _ hB] at hb
        exact nb.1 hb)
    refine ⟨V, hV, fun B hB => ?_⟩
    rw [h B hB]
    ext s
    refine and_congr_right fun _ => ⟨fun hn i t ht hd => ?_, fun hn i t ht hd => ?_⟩
    · have := hn i t ht hd
      rcases hall i with rfl | rfl
      · exact (v0 t s hd.symm this).1
      · exact (v1 s t hd this).1
    · have := hn i t ht hd
      by_contra hcon
      rcases hall i with rfl | rfl
      · exact (v0 s t hd (((hR 0).complete s t).resolve_left hcon)).2 hcon this
      · exact (v1 t s hd.symm (((hR 1).complete s t).resolve_left hcon)).2 hcon this

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Pareto and team rationalization

Chambers and Echenique, *Revealed Preference Theory*, pp. 145-146.

* Theorem 10.3: for single-valued choice, Pareto rationalizability and team rationalizability are
  equivalent. As the book notes, the product structure of the budgets plays no role:
  `theorem_10_3_general` is for any family of finite budgets (and at least one agent).
* Theorem 10.4, whose proof the book omits: with two players and single-valued choice from all game
  forms, strong Nash rationalizability implies Pareto rationalizability. The proof shows
  more: a strict team preference rationalizes `c`. Strategy sets may be infinite.
  `NashExamples` shows that the theorem fails for three players and for multi-valued choice.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

/-- `s` **Pareto dominates** `t`: all agents weakly prefer `s`, and some agent strictly. -/
def ParetoDominates {ι X : Type*} (R : ι → X → X → Prop) (s t : X) : Prop :=
  (∀ i, R i s t) ∧ ∃ i, StrictPart (R i) s t

/-- `R` **Pareto rationalizes** `c` (p. 145): the chosen elements are the undominated ones. -/
def ParetoRationalizes {ι X : Type*} (R : ι → X → X → Prop) (c : ChoiceFunction X) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {s | s ∈ B ∧ ¬ ∃ t ∈ B, ParetoDominates R t s}

/-- `c` is **team rationalizable** (p. 145): one preference relation strongly rationalizes it. -/
def TeamRationalizable {X : Type*} (c : ChoiceFunction X) : Prop :=
  ∃ R, IsPreference R ∧ c.StronglyRationalizes R

/-- `c` is **Pareto rationalizable** by preference relations of the agents `ι` (p. 145). -/
def ParetoRationalizable (ι : Type*) {X : Type*} (c : ChoiceFunction X) : Prop :=
  ∃ R : ι → X → X → Prop, (∀ i, IsPreference (R i)) ∧ ParetoRationalizes R c

variable {ι X : Type*}

/-- Team rationalizable choice is Pareto rationalizable: give every agent the preference of the
team. Choice may be multi-valued. -/
theorem claim_10_1_team_pareto [Nonempty ι] {c : ChoiceFunction X} (h : TeamRationalizable c) :
    ParetoRationalizable ι c := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨fun _ => R, fun _ => hR, fun B hB => ?_⟩
  rw [h B hB]
  ext s
  refine and_congr_right fun _ => ⟨fun hs => ?_, fun hs t ht => ?_⟩
  · rintro ⟨t, ht, -, _, hst⟩
    exact hst.2 (hs t ht)
  · by_contra hn
    have hst := hR.complete.strictPart_iff.2 hn
    exact hs ⟨t, ht, fun _ => hst.1, Classical.arbitrary ι, hst⟩

/-- The relation `≽*` in the proof of Theorem 10.3 is complete and quasitransitive, and its strict
part is Pareto dominance (p. 146). -/
theorem claim_10_1_pareto_relation {R : ι → X → X → Prop} (hR : ∀ i, IsPreference (R i)) :
    CompleteRel (fun s t => ¬ ParetoDominates R t s) ∧
      Quasitransitive (fun s t => ¬ ParetoDominates R t s) ∧
      ∀ s t, StrictPart (fun s t => ¬ ParetoDominates R t s) s t ↔ ParetoDominates R s t := by
  have has : ∀ s t, ParetoDominates R s t → ¬ ParetoDominates R t s :=
    fun s t h ⟨h', _⟩ => h.2.elim fun i hi => hi.2 (h' i)
  have hs : ∀ s t, StrictPart (fun s t => ¬ ParetoDominates R t s) s t ↔ ParetoDominates R s t :=
    fun s t => ⟨fun h => not_not.1 h.2, fun h => ⟨has s t h, not_not.2 h⟩⟩
  refine ⟨fun s t => ?_, fun s t u h1 h2 => ?_, hs⟩
  · by_cases h : ParetoDominates R t s
    exacts [Or.inr (has _ _ h), Or.inl h]
  · rw [hs] at h1 h2 ⊢
    obtain ⟨i, hi⟩ := h1.2
    exact ⟨fun j => (hR j).trans _ _ _ (h1.1 j) (h2.1 j), i, (hR i).trans.strict_weak hi (h2.1 i)⟩

/-- **Theorem 10.3**, the general form announced on p. 146: any family of finite budgets, not
necessarily game forms, and any nonempty set of agents. -/
theorem theorem_10_3_general [Nonempty ι] {c : ChoiceFunction X} (hf : ∀ B ∈ c.budgets, B.Finite)
    (hs : c.SingleValued) : ParetoRationalizable ι c ↔ TeamRationalizable c := by
  refine ⟨?_, claim_10_1_team_pareto⟩
  rintro ⟨R, hR, h⟩
  obtain ⟨h1, h2, -⟩ := claim_10_1_pareto_relation hR
  have h12 : (∃ R, (CompleteRel R ∧ Quasitransitive R) ∧ c.StronglyRationalizes R) ↔
      ∃ R, IsPreference R ∧ c.StronglyRationalizes R := (proposition_2_7 hf hs).out 1 2
  refine h12.1 ⟨_, ⟨h1, h2⟩, fun B hB => ?_⟩
  rw [h B hB]
  ext s
  simp only [not_exists, not_and, Set.mem_ofPred_eq]

variable {A : ι → Type*}

/-- **Theorem 10.3** (Sprumont; Chambers-Echenique, p. 145): a single-valued joint choice function
is Pareto rationalizable iff it is team rationalizable. -/
theorem theorem_10_3 [Finite ι] [∀ i, Finite (A i)] {c : ChoiceFunction (∀ i, A i)}
    (hs : c.SingleValued) : ParetoRationalizable ι c ↔ TeamRationalizable c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hall : ∀ B ∈ c.budgets, ∀ s ∈ B, s ∈ c.choice B := fun B hB s _ => by
      obtain ⟨t, ht⟩ := c.choice_nonempty B hB
      rwa [Subsingleton.elim s t]
    refine ⟨fun _ => ⟨fun _ _ => True, isPreference_true _, fun B hB => ?_⟩,
      fun _ => ⟨fun _ _ _ => True, fun _ => isPreference_true _, fun B hB => ?_⟩⟩
    · exact Set.Subset.antisymm (fun s h => ⟨c.choice_subset B hB h, fun _ _ => trivial⟩)
        fun s h => hall B hB s h.1
    · exact Set.Subset.antisymm (fun s h => ⟨c.choice_subset B hB h, fun ⟨_, _, _, i, _⟩ =>
        hι.elim i⟩) fun s h => hall B hB s h.1
  · exact theorem_10_3_general (fun B _ => Set.toFinite B) hs

/-- The stronger form of Theorem 10.4: the choice function is team rationalizable. -/
theorem theorem_10_4_team (h2 : Nat.card ι = 2) {c : ChoiceFunction (∀ i, A i)}
    (hc : ObservesAllForms c) (hs : c.SingleValued)
    (hN : ∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) :
    TeamRationalizable c := by
  classical
  obtain ⟨i₀, i₁, hne, hall⟩ := exists_two_players h2
  obtain ⟨R, hR, h⟩ := hN
  have huniq : ∀ {B}, IsGameForm B → ∀ {s t}, IsNash R B s → IsNash R B t → s = t := by
    intro B hB s t h1 h2
    obtain ⟨x, hx⟩ := hs B ((hc B).2 hB)
    rw [h B ((hc B).2 hB)] at hx
    exact (hx.subset h1).trans (hx.subset h2).symm
  -- preferences are strict along lines
  have hline : ∀ {i s t}, Deviates i s t → R i s t → R i t s → s = t := by
    intro i s t hd h1 h2
    have gen : ∀ {s t}, Deviates i s t → R i s t → IsNash R {s, t} s := by
      rintro s t hd h1
      refine ⟨by simp, fun j u hu hj => ?_⟩
      rcases hu with rfl | rfl
      · exact (hR j).refl _
      · by_cases hij : j = i
        · rwa [hij]
        · rw [hd.eq_of_ne (fun h => hij h.symm) hj]
          exact (hR j).refl _
    refine huniq (isGameForm_pair hd) (gen hd h1) ?_
    rw [Set.pair_comm]
    exact gen hd.symm h2
  have hRc := fun i => (hR i).complete
  obtain ⟨V, hV, v0, v1⟩ := twoPlayer_preference (A := A) hne hall
    (U₀ := fun s t => R i₀ t s) (U₁ := fun s t => R i₁ t s)
    ⟨fun s t => (hR _).complete t s, fun s t u h h' => (hR _).trans _ _ _ h' h⟩
    ⟨fun s t => (hR _).complete t s, fun s t u h h' => (hR _).trans _ _ _ h' h⟩
    (fun a b d e hq x1 x2 x3 x4 => by
      obtain ⟨-, nb, -, ne⟩ := hq.isNash_iff hne hall hR
      obtain rfl := huniq (hq.isGameForm hne hall)
        (nb.2 ⟨(hRc _ _ _).resolve_left x1, (hRc _ _ _).resolve_left x4⟩)
        (ne.2 ⟨(hRc _ _ _).resolve_left x2, (hRc _ _ _).resolve_left x3⟩)
      rw [hq.ea.eq_of_ne hne hq.ab.symm] at x1
      exact x1 ((hR _).refl _))
    (fun a b d e hq x1 x2 x3 x4 => by
      have hB := (hc _).2 (hq.isGameForm hne hall)
      obtain ⟨na, nb, nd, ne⟩ := hq.isNash_iff hne hall hR
      obtain ⟨x, hx⟩ := c.choice_nonempty _ hB
      have hxB := c.choice_subset _ hB hx
      rw [h _ hB] at hx
      rcases hxB with rfl | rfl | rfl | rfl
      · obtain ⟨y1, y0⟩ := na.1 hx
        obtain rfl := hline hq.ab y1 x1
        obtain rfl := hq.de.eq_of_ne hne.symm (hq.bd.symm.trans hq.ea.symm)
        exact ⟨y1, x4⟩
      · obtain ⟨y1, y0⟩ := nb.1 hx
        obtain rfl := hline hq.bd y0 x2
        obtain rfl := hq.ea.eq_of_ne hne (hq.de.symm.trans hq.ab.symm)
        exact ⟨x3, y0⟩
      · obtain ⟨y1, y0⟩ := nd.1 hx
        obtain rfl := hline hq.de y1 x3
        obtain rfl := hq.ab.eq_of_ne hne.symm (hq.ea.symm.trans hq.bd.symm)
        exact ⟨(hR _).refl _, x4⟩
      · obtain ⟨y1, y0⟩ := ne.1 hx
        obtain rfl := hline hq.ea y0 x4
        obtain rfl := hq.bd.eq_of_ne hne (hq.ab.symm.trans hq.de.symm)
        exact ⟨x3, (hR _).refl _⟩)
  refine ⟨V, hV, fun B hB => ?_⟩
  obtain ⟨s, hsB⟩ := hs B hB
  have hsN : IsNash R B s := by
    have : s ∈ c.choice B := by simp [hsB]
    rwa [h B hB] at this
  -- `s` is strictly better for the team than any other profile of `B`
  have key : ∀ t ∈ B, t ≠ s → StrictPart V s t := by
    intro t ht hts
    obtain ⟨S, hS, rfl⟩ := (hc B).1 hB
    have ms := Set.mem_univ_pi.1 hsN.1
    have mt := Set.mem_univ_pi.1 ht
    have mem : ∀ (u v : ∀ i, A i) (i), u ∈ Set.univ.pi S → v ∈ Set.univ.pi S →
        Function.update u i (v i) ∈ Set.univ.pi S := fun u v i hu hv =>
      Set.mem_univ_pi.2 fun j => by
        by_cases hj : j = i
        · subst hj
          simpa using Set.mem_univ_pi.1 hv j
        · simpa [Function.update_of_ne hj] using Set.mem_univ_pi.1 hu j
    set m := Function.update s i₁ (t i₁) with hm
    set n := Function.update s i₀ (t i₀) with hn
    have mm : m ∈ Set.univ.pi S := mem _ _ _ hsN.1 ht
    have mn : n ∈ Set.univ.pi S := mem _ _ _ hsN.1 ht
    have dsm : Deviates i₁ s m := fun j hj => Function.update_of_ne hj _ _
    have dsn : Deviates i₀ s n := fun j hj => Function.update_of_ne hj _ _
    have dmt : Deviates i₀ m t := fun j hj => by
      obtain rfl := (hall j).resolve_left hj
      simp [hm]
    have dnt : Deviates i₁ n t := fun j hj => by
      obtain rfl := (hall j).resolve_right hj
      simp [hn]
    have hsm := hsN.2 _ _ mm dsm
    have hsn := hsN.2 _ _ mn dsn
    have comb : ∀ {k : ∀ i, A i}, (V s k ∧ (k ≠ s → ¬ V k s)) → (V k t ∧ (k ≠ t → ¬ V t k)) →
        StrictPart V s t := by
      rintro k ⟨h1, h2⟩ ⟨h3, h4⟩
      by_cases hk : k = s
      · subst hk
        exact ⟨h3, h4 hts.symm⟩
      · exact hV.trans.strict_weak ⟨h1, h2 hk⟩ h3
    have e1 : ∀ {u v}, Deviates i₁ u v → R i₁ u v → V u v ∧ (v ≠ u → ¬ V v u) := fun hd hu => by
      have := v1 _ _ hd.symm hu
      exact ⟨this.1, fun hne' => this.2 fun h' => hne' (hline hd hu h').symm⟩
    have e0 : ∀ {u v}, Deviates i₀ u v → R i₀ u v → V u v ∧ (v ≠ u → ¬ V v u) := fun hd hu => by
      have := v0 _ _ hd.symm hu
      exact ⟨this.1, fun hne' => this.2 fun h' => hne' (hline hd hu h').symm⟩
    by_cases h0 : R i₀ m t
    · exact comb (e1 dsm hsm) ⟨(e0 dmt h0).1, fun hk => (e0 dmt h0).2 hk.symm⟩
    by_cases h1 : R i₁ n t
    · exact comb (e0 dsn hsn) ⟨(e1 dnt h1).1, fun hk => (e1 dnt h1).2 hk.symm⟩
    · have hq : IsSquare i₀ i₁ s m t n := ⟨dsm, dmt, dnt.symm, dsn.symm⟩
      obtain ⟨ns, -, nt, -⟩ := hq.isNash_iff hne hall hR
      exact absurd (huniq (hq.isGameForm hne hall) (nt.2 ⟨(hRc _ _ _).resolve_left h1,
        (hRc _ _ _).resolve_left h0⟩) (ns.2 ⟨hsm, hsn⟩)) hts
  rw [hsB]
  ext t
  refine ⟨?_, fun ⟨ht, hb⟩ => ?_⟩
  · rintro rfl
    refine ⟨hsN.1, fun u hu => ?_⟩
    by_cases hut : u = t
    · rw [hut]
      exact hV.refl t
    · exact (key u hu hut).1
  · by_contra hts
    exact (key t ht hts).2 (hb s hsN.1)

/-- **Theorem 10.4** (Sprumont; Chambers-Echenique, p. 146): for two players and single-valued
choice from all game forms, a strongly Nash rationalizable choice function is Pareto
rationalizable. -/
theorem theorem_10_4 (h2 : Nat.card ι = 2) {c : ChoiceFunction (∀ i, A i)}
    (hc : ObservesAllForms c) (hs : c.SingleValued)
    (hN : ∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ StronglyNash R c) :
    ParetoRationalizable ι c := by
  have : Nonempty ι := (Nat.card_pos_iff.1 (by lia)).1
  exact claim_10_1_team_pareto (theorem_10_4_team h2 hc hs hN)

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of joint choice functions

Chambers and Echenique, *Revealed Preference Theory*, §10.1 (pp. 143-147): concrete choice functions
on all game forms.

* `coordChoice`: player 1 is indifferent, player 2 wants to match. It satisfies the hypotheses of
  Theorems 10.1 and 10.5, its values are not products, it is not interchangeable, and the order
  pair printed in the proof of Theorem 10.5 is not acyclic.
* `teamChoice`: Pareto and team rationalizable, not Nash rationalizable, so persistence under
  contraction does not imply persistence under expansion.
* `cubeChoice`: three players with two strategies each: Nash rationalizable, single-valued, not
  Pareto rationalizable. Theorem 10.4 needs `|N| = 2`.
* `squareChoice`: two players with three strategies each: Nash rationalizable, multi-valued, not
  Pareto rationalizable. Theorem 10.4 needs single-valued choice.
* `sumChoice`: an instance of Theorems 10.4 and 10.6.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice Relation

/-- The joint choice function on all game forms with values `F`. -/
def formChoice {ι : Type*} {A : ι → Type*} (F : Set (∀ i, A i) → Set (∀ i, A i))
    (h : ∀ B, IsGameForm B → (F B).Nonempty ∧ F B ⊆ B) : ChoiceFunction (∀ i, A i) where
  budgets := {B | IsGameForm B}
  choice := F
  budget_nonempty _ hB := hB.nonempty
  choice_nonempty B hB := (h B hB).1
  choice_subset B hB := (h B hB).2

/-- The choice of all Nash equilibria, when every game form has one. -/
def nashChoice {ι : Type*} {A : ι → Type*} (R : ι → (∀ i, A i) → (∀ i, A i) → Prop)
    (h : ∀ B, IsGameForm B → ∃ s, IsNash R B s) : ChoiceFunction (∀ i, A i) :=
  formChoice (fun B => {s | IsNash R B s}) fun B hB => ⟨h B hB, fun _ hs => hs.1⟩

theorem nashChoice_all {ι : Type*} {A : ι → Type*} {R : ι → (∀ i, A i) → (∀ i, A i) → Prop}
    (h : ∀ B, IsGameForm B → ∃ s, IsNash R B s) :
    ObservesAllForms (nashChoice R h) ∧ StronglyNash R (nashChoice R h) :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

/-- Preferences given by a payoff function. -/
def payoffPref {X : Type*} (w : X → ℕ) (s t : X) : Prop := w t ≤ w s

theorem payoffPref_isPreference {X : Type*} (w : X → ℕ) : IsPreference (payoffPref w) :=
  ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩

theorem isGameForm_univ {ι : Type*} {A : ι → Type*} [∀ i, Nonempty (A i)] :
    IsGameForm (Set.univ : Set (∀ i, A i)) :=
  ⟨fun _ => Set.univ, fun _ => Set.univ_nonempty, by simp⟩

/-- Game forms with finite strategy sets, by finite sets. -/
theorem IsGameForm.exists_finset {n m : ℕ} {B : Set (Fin n → Fin m)} (hB : IsGameForm B) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, (S i).Nonempty) ∧ ∀ s, s ∈ B ↔ ∀ i, s i ∈ S i := by
  classical
  obtain ⟨S, hS, rfl⟩ := hB
  exact ⟨fun i => (S i).toFinset, fun i => by simpa using hS i, fun s => by simp⟩

/-! ### One indifferent player -/

/-- Player 0 is indifferent, player 1 wants to choose the same strategy as player 0. -/
def coordPayoff (i : Fin 2) (s : Fin 2 → Fin 2) : ℕ := if i = 1 ∧ s 0 = s 1 then 1 else 0

theorem coord_exists (B : Set (Fin 2 → Fin 2)) (hB : IsGameForm B) :
    ∃ s, IsNash (fun i => payoffPref (coordPayoff i)) B s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have key : ∀ S0 S1 : Finset (Fin 2), S0.Nonempty → S1.Nonempty → ∃ a ∈ S0, ∃ b ∈ S1,
      ∀ b' ∈ S1, coordPayoff 1 ![a, b'] ≤ coordPayoff 1 ![a, b] := by decide
  obtain ⟨a, ha, b, hb, h⟩ := key _ _ (hS 0) (hS 1)
  refine ⟨![a, b], (hm _).2 (Fin.forall_fin_two.2 ⟨ha, hb⟩), fun i t ht hd => ?_⟩
  fin_cases i
  · simp [payoffPref, coordPayoff]
  · have e : t = ![a, t 1] := by
      funext j
      fin_cases j
      exacts [hd 0 (by decide), rfl]
    have := h (t 1) ((hm t).1 ht 1)
    rw [← e] at this
    exact this

/-- All Nash equilibria of the matching game with an indifferent player. -/
def coordChoice : ChoiceFunction (Fin 2 → Fin 2) := nashChoice _ coord_exists

theorem coordChoice_univ (s : Fin 2 → Fin 2) : s ∈ coordChoice.choice Set.univ ↔ s 0 = s 1 := by
  change IsNash _ _ _ ↔ _
  simp only [IsNash, Set.mem_univ, true_and, forall_const, Deviates, payoffPref]
  revert s
  decide

/-- An instance of the hypotheses of Theorems 10.1 and 10.5, with multi-valued choice. -/
theorem theorem_10_1_instance : ObservesAllForms coordChoice ∧ LineClosed coordChoice ∧
    PersistentExpansion coordChoice ∧ PersistentContraction coordChoice ∧
      NCongruent coordChoice ∧ ¬ coordChoice.SingleValued := by
  obtain ⟨h1, h2⟩ := nashChoice_all coord_exists
  have hR := fun i => payoffPref_isPreference (coordPayoff i)
  have h3 := (theorem_10_1 (c := coordChoice) h1).1 ⟨_, hR, h2⟩
  refine ⟨h1, h1.lineClosed, h3.1, h3.2, (theorem_10_5 h1.lineClosed).1 ⟨_, hR, h2⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h _ ((h1 _).2 isGameForm_univ)
  have e0 : ![0, 0] = x := hx.subset ((coordChoice_univ ![0, 0]).2 rfl)
  have e1 : ![1, 1] = x := hx.subset ((coordChoice_univ ![1, 1]).2 rfl)
  exact absurd (e0.trans e1.symm) (by decide)

/-- "`c(S)` need not have a product structure" (p. 143). -/
theorem claim_10_1_choice_not_product :
    ¬ IsGameForm (coordChoice.choice Set.univ) := by
  rintro ⟨S, -, h⟩
  have h0 := h.subset ((coordChoice_univ ![0, 0]).2 rfl)
  have h1 := h.subset ((coordChoice_univ ![1, 1]).2 rfl)
  have : (![0, 1] : Fin 2 → Fin 2) ∈ Set.univ.pi S :=
    Set.mem_univ_pi.2 (Fin.forall_fin_two.2 ⟨h0 0 trivial, h1 1 trivial⟩)
  exact absurd ((coordChoice_univ _).1 (h.symm.subset this)) (by decide)

/-- Interchangeability is an additional restriction (p. 147): it does not follow from the
persistence axioms. -/
theorem theorem_10_6_interchangeable_needed : PersistentExpansion coordChoice ∧
    PersistentContraction coordChoice ∧ ¬ Interchangeable coordChoice := by
  obtain ⟨h1, -, h2, h3, -⟩ := theorem_10_1_instance
  refine ⟨h2, h3, fun h => ?_⟩
  have := h _ ((h1 _).2 isGameForm_univ) _ ((coordChoice_univ ![0, 0]).2 rfl) _
    ((coordChoice_univ ![1, 1]).2 rfl) (a := ![0, 1])
    (Set.mem_univ_pi.2 (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))
  exact absurd ((coordChoice_univ _).1 this) (by decide)

/-- **The proof of Theorem 10.5 as printed fails** (p. 146): N-congruence holds, but with the strict
revealed relation defined from arbitrary game forms the order pair is not acyclic.
Theorem 10.5 itself is true (`theorem_10_5`), with the relation restricted to lines. -/
theorem theorem_10_5_printed_pair_not_acyclic : NCongruent coordChoice ∧
    ¬ AcyclicPair (NashRevealed coordChoice 0) (NashStrictlyRevealed coordChoice 0) := by
  obtain ⟨h1, -, -, -, h2, -⟩ := theorem_10_1_instance
  have hd : Deviates (A := fun _ : Fin 2 => Fin 2) 0 ![0, 0] ![1, 0] := by
    unfold Deviates
    decide
  refine ⟨h2, fun h => h ![1, 0] ![0, 0] (ReflTransGen.single ⟨hd.symm, {![1, 0], ![0, 0]},
    (h1 _).2 (isGameForm_pair hd.symm), by simp, by simp, ?_⟩)
    ⟨hd, Set.univ, (h1 _).2 isGameForm_univ, trivial, trivial, (coordChoice_univ _).2 rfl,
      fun h => absurd ((coordChoice_univ _).1 h) (by decide)⟩⟩
  refine ⟨by simp, fun i t ht hd' => ?_⟩
  rcases ht with rfl | rfl
  · exact le_rfl
  · fin_cases i
    · simp [payoffPref, coordPayoff]
    · exact absurd (hd' 0 (by decide)) (by decide)

/-! ### Team choice -/

/-- Choice of the best profiles for a payoff function on finitely many profiles. -/
theorem best_exists {n m : ℕ} (w : (Fin n → Fin m) → ℕ) (B : Set (Fin n → Fin m))
    (hB : IsGameForm B) :
    {s | s ∈ B ∧ ∀ t ∈ B, w t ≤ w s}.Nonempty ∧ {s | s ∈ B ∧ ∀ t ∈ B, w t ≤ w s} ⊆ B :=
  ⟨Set.exists_max_image B w (Set.toFinite B) hB.nonempty, fun _ hs => hs.1⟩

/-- A joint team ranking with a second local optimum at `(1, 1)`. -/
def teamPayoff (s : Fin 2 → Fin 2) : ℕ :=
  if s 0 = 0 then (if s 1 = 0 then 3 else 1) else if s 1 = 1 then 2 else 0

/-- The team chooses the best profile of `teamPayoff`. -/
def teamChoice : ChoiceFunction (Fin 2 → Fin 2) := formChoice _ (best_exists teamPayoff)

/-- Team rationalizable choice satisfies persistence under contraction, on every domain. -/
theorem claim_10_1_team_contraction {ι : Type*} {A : ι → Type*} {c : ChoiceFunction (∀ i, A i)}
    (h : TeamRationalizable c) : PersistentContraction c := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨fun B hB B' hB' hsub s ⟨hs, hsB⟩ => ?_, fun B hB B' hB' _ hsub ⟨t, ht, htB⟩ s hs => ?_⟩
  · rw [h B' hB'] at hs
    rw [h B hB]
    exact ⟨hsB, fun t ht => hs.2 t (hsub ht)⟩
  · rw [h B' hB'] at ht ⊢
    rw [h B hB] at hs
    exact ⟨hsub hs.1, fun u hu => hR.trans _ _ _ (hs.2 t htB) (ht.2 u hu)⟩

theorem teamPayoff_injective : ∀ s t, teamPayoff s = teamPayoff t → s = t := by decide

/-- The implications of Nash rationalizability are strictly stronger than those of Pareto
rationalizability (p. 146): a single-valued choice function of two players that is team and Pareto
rationalizable but not Nash rationalizable. It satisfies persistence under contraction and not
persistence under expansion, so the latter cannot be dropped from Theorem 10.1. -/
theorem claim_10_1_pareto_not_nash : ObservesAllForms teamChoice ∧ teamChoice.SingleValued ∧
    TeamRationalizable teamChoice ∧ ParetoRationalizable (Fin 2) teamChoice ∧
    PersistentContraction teamChoice ∧ ¬ PersistentExpansion teamChoice ∧
    ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R teamChoice := by
  have hall : ObservesAllForms teamChoice := fun _ => Iff.rfl
  have ht : TeamRationalizable teamChoice :=
    ⟨payoffPref teamPayoff, payoffPref_isPreference _, fun _ _ => rfl⟩
  have hn : ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R teamChoice := by
    rintro ⟨R, hR, h⟩
    have pair : ∀ {i t}, Deviates i ![1, 1] t → teamPayoff t ≤ teamPayoff ![1, 1] →
        R i ![1, 1] t := by
      intro i t hd hw
      have hm : (![1, 1] : Fin 2 → Fin 2) ∈ teamChoice.choice {![1, 1], t} := by
        refine ⟨by simp, ?_⟩
        rintro u (rfl | rfl)
        exacts [le_rfl, hw]
      rw [h _ (isGameForm_pair hd)] at hm
      exact hm.2 i t (by simp) hd
    have hbig : (![1, 1] : Fin 2 → Fin 2) ∈ teamChoice.choice Set.univ := by
      rw [h _ isGameForm_univ]
      refine ⟨trivial, fun i t _ hd => pair hd ?_⟩
      revert i t
      unfold Deviates
      decide
    exact absurd (hbig.2 ![0, 0] trivial) (by decide)
  refine ⟨hall, fun B hB => ?_, ht, claim_10_1_team_pareto ht, claim_10_1_team_contraction ht,
    fun hE => hn ((theorem_10_1 hall).2 ⟨hE, claim_10_1_team_contraction ht⟩), hn⟩
  obtain ⟨s, hs⟩ := teamChoice.choice_nonempty B hB
  exact ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, fun t ht =>
    teamPayoff_injective _ _ (le_antisymm (hs.2 t ht.1) (ht.2 s hs.1))⟩⟩

/-- An instance of Theorem 10.2: `teamChoice` is weakly Nash rationalizable by strict preference
relations, although it is not strongly Nash rationalizable. -/
theorem theorem_10_2_instance : ObservesAllForms teamChoice ∧
    ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop,
      (∀ i, IsStrictPreference (R i)) ∧ WeaklyNash R teamChoice :=
  ⟨fun _ => Iff.rfl, fun _ => payoffPref teamPayoff, fun _ =>
    ⟨(payoffPref_isPreference _).complete, (payoffPref_isPreference _).trans, fun s t hne h h' =>
      hne (teamPayoff_injective s t (le_antisymm h' h))⟩, fun _ _ _ hs =>
        ⟨hs.1, fun _ t ht _ => hs.2 t ht⟩⟩

/-! ### Nash rationalizable, not Pareto rationalizable -/

/-- If a profile is rejected from a pair, Pareto rationalization makes the other one dominate. -/
theorem paretoRationalizes_pair {ι X : Type*} {R : ι → X → X → Prop} {c : ChoiceFunction X}
    (h : ParetoRationalizes R c) {s t : X} (hB : {s, t} ∈ c.budgets) (ht : t ∉ c.choice {s, t}) :
    ParetoDominates R s t := by
  rw [h _ hB] at ht
  by_contra hn
  refine ht ⟨by simp, ?_⟩
  rintro ⟨u, rfl | rfl, hu⟩
  exacts [hn hu, hu.2.elim fun i hi => hi.2 hi.1]

/-- A cycle of strict improvements of single players excludes Pareto rationalization of the choice
of all Nash equilibria. -/
theorem not_pareto_of_cycle {ι κ : Type*} {A : ι → Type*} {w : ι → (∀ i, A i) → ℕ}
    (hex : ∀ B, IsGameForm B → ∃ s, IsNash (fun i => payoffPref (w i)) B s) {s : ∀ i, A i}
    (h : TransGen (fun s t => ∃ i, Deviates i s t ∧ w i t < w i s) s s) :
    ¬ ParetoRationalizable κ (nashChoice _ hex) := by
  rintro ⟨R, hR, hP⟩
  have hq := (claim_10_1_pareto_relation hR).2.2
  have : ParetoDominates R s s := by
    refine claim_1_3_transGen_eq_inter.1 h _ (fun a b d h1 h2 => ?_) ?_
    · rw [← hq] at h1 h2 ⊢
      exact (claim_10_1_pareto_relation hR).2.1 _ _ _ h1 h2
    · rintro a b ⟨i, hd, hw⟩
      refine paretoRationalizes_pair hP (isGameForm_pair hd) fun hb => ?_
      exact absurd (hb.2 i a (by simp) hd.symm) (not_le.2 hw)
  exact this.2.elim fun i hi => hi.2 hi.1

/-- Three players with two strategies: player `i` gets 1 when choosing 1 exactly if player `i + 1`
chooses 1 and player `i + 2` chooses 0. -/
def cubePayoff (i : Fin 3) (s : Fin 3 → Fin 2) : ℕ :=
  if (s i = 1 ↔ s (i + 1) = 1 ∧ s (i + 2) = 0) then 1 else 0

theorem cube_exists (B : Set (Fin 3 → Fin 2)) (hB : IsGameForm B) :
    ∃ s, IsNash (fun i => payoffPref (cubePayoff i)) B s ∧
      ∀ t, IsNash (fun i => payoffPref (cubePayoff i)) B t → t = s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have key : ∀ S0 S1 S2 : Finset (Fin 2), S0.Nonempty → S1.Nonempty → S2.Nonempty →
      ∃ a ∈ S0, ∃ b ∈ S1, ∃ d ∈ S2, (∀ x ∈ S0, cubePayoff 0 ![x, b, d] ≤ cubePayoff 0 ![a, b, d]) ∧
        (∀ x ∈ S1, cubePayoff 1 ![a, x, d] ≤ cubePayoff 1 ![a, b, d]) ∧
        ∀ x ∈ S2, cubePayoff 2 ![a, b, x] ≤ cubePayoff 2 ![a, b, d] := by decide
  -- two equilibria of the same form agree
  have uniq : ∀ a b d a' b' d' : Fin 2,
      cubePayoff 0 ![a', b, d] ≤ cubePayoff 0 ![a, b, d] →
      cubePayoff 1 ![a, b', d] ≤ cubePayoff 1 ![a, b, d] →
      cubePayoff 2 ![a, b, d'] ≤ cubePayoff 2 ![a, b, d] →
      cubePayoff 0 ![a, b', d'] ≤ cubePayoff 0 ![a', b', d'] →
      cubePayoff 1 ![a', b, d'] ≤ cubePayoff 1 ![a', b', d'] →
      cubePayoff 2 ![a', b', d] ≤ cubePayoff 2 ![a', b', d'] →
      a' = a ∧ b' = b ∧ d' = d := by decide
  have eta : ∀ t : Fin 3 → Fin 2, t = ![t 0, t 1, t 2] := fun t => by
    funext j
    fin_cases j <;> rfl
  have mem : ∀ {x y z}, x ∈ S 0 → y ∈ S 1 → z ∈ S 2 → ![x, y, z] ∈ B := fun hx hy hz =>
    (hm _).2 fun i => by fin_cases i <;> assumption
  obtain ⟨a, ha, b, hb, d, hd, h0, h1, h2⟩ := key _ _ _ (hS 0) (hS 1) (hS 2)
  refine ⟨![a, b, d], ⟨mem ha hb hd, fun i t ht hdev => ?_⟩, fun t ht => ?_⟩
  · have ht' := (hm t).1 ht
    fin_cases i
    · have e : t = ![t 0, b, d] := by
        funext j
        fin_cases j
        exacts [rfl, hdev 1 (by decide), hdev 2 (by decide)]
      have := h0 _ (ht' 0)
      rw [← e] at this
      exact this
    · have e : t = ![a, t 1, d] := by
        funext j
        fin_cases j
        exacts [hdev 0 (by decide), rfl, hdev 2 (by decide)]
      have := h1 _ (ht' 1)
      rw [← e] at this
      exact this
    · have e : t = ![a, b, t 2] := by
        funext j
        fin_cases j
        exacts [hdev 0 (by decide), hdev 1 (by decide), rfl]
      have := h2 _ (ht' 2)
      rw [← e] at this
      exact this
  · have ht' := (hm t).1 ht.1
    have dev : ∀ (i : Fin 3) (v : Fin 3 → Fin 2), v ∈ B → Deviates i t v →
        cubePayoff i v ≤ cubePayoff i ![t 0, t 1, t 2] := fun i v hv hdv => by
      rw [← eta t]
      exact ht.2 i v hv hdv
    obtain ⟨e0, e1, e2⟩ := uniq a b d (t 0) (t 1) (t 2) (h0 _ (ht' 0)) (h1 _ (ht' 1))
      (h2 _ (ht' 2))
      (dev 0 _ (mem ha (ht' 1) (ht' 2)) fun j hj => by
        fin_cases j
        exacts [absurd rfl hj, rfl, rfl])
      (dev 1 _ (mem (ht' 0) hb (ht' 2)) fun j hj => by
        fin_cases j
        exacts [rfl, absurd rfl hj, rfl])
      (dev 2 _ (mem (ht' 0) (ht' 1) hd) fun j hj => by
        fin_cases j
        exacts [rfl, rfl, absurd rfl hj])
    rw [eta t, e0, e1, e2]

/-- The unique Nash equilibrium of every form of the three-player game. -/
def cubeChoice : ChoiceFunction (Fin 3 → Fin 2) :=
  nashChoice _ fun B hB => (cube_exists B hB).imp fun _ h => h.1

/-- **Theorem 10.4 fails for three players**: this choice function is single-valued and strongly
Nash rationalizable by preferences, but not Pareto rationalizable, for any set of agents, nor team
rationalizable. -/
theorem theorem_10_4_three_players_false : ObservesAllForms cubeChoice ∧
    cubeChoice.SingleValued ∧
    (∃ R : Fin 3 → (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R cubeChoice) ∧
    ¬ ParetoRationalizable (Fin 3) cubeChoice ∧ ¬ TeamRationalizable cubeChoice := by
  have hall := nashChoice_all fun B hB => (cube_exists B hB).imp fun _ h => h.1
  have hP : ¬ ParetoRationalizable (Fin 3) cubeChoice := by
    refine not_pareto_of_cycle (s := ![0, 0, 1]) _ ?_
    refine TransGen.head (b := ![1, 0, 1]) ⟨0, ?_⟩ <| TransGen.head (b := ![1, 0, 0]) ⟨2, ?_⟩ <|
      TransGen.head (b := ![1, 1, 0]) ⟨1, ?_⟩ <| TransGen.head (b := ![0, 1, 0]) ⟨0, ?_⟩ <|
      TransGen.head (b := ![0, 1, 1]) ⟨2, ?_⟩ <| TransGen.single ⟨1, ?_⟩ <;>
      unfold Deviates <;> decide
  refine ⟨hall.1, fun B hB => ?_, ⟨_, fun i => payoffPref_isPreference _, hall.2⟩, hP,
    fun h => hP (claim_10_1_team_pareto h)⟩
  obtain ⟨s, hs, hu⟩ := cube_exists B hB
  exact ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, hu⟩⟩

/-- Two players with three strategies: the payoffs `s_0 - s_1 + 1` and `s_1 - s_0` modulo 3. -/
def squarePayoff (i : Fin 2) (s : Fin 2 → Fin 3) : ℕ :=
  if i = 0 then (s 0 - s 1 + 1).val else (s 1 - s 0).val

theorem square_exists (B : Set (Fin 2 → Fin 3)) (hB : IsGameForm B) :
    ∃ s, IsNash (fun i => payoffPref (squarePayoff i)) B s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have key : ∀ S0 S1 : Finset (Fin 3), S0.Nonempty → S1.Nonempty → ∃ a ∈ S0, ∃ b ∈ S1,
      (∀ x ∈ S0, squarePayoff 0 ![x, b] ≤ squarePayoff 0 ![a, b]) ∧
      ∀ x ∈ S1, squarePayoff 1 ![a, x] ≤ squarePayoff 1 ![a, b] := by decide
  obtain ⟨a, ha, b, hb, h0, h1⟩ := key _ _ (hS 0) (hS 1)
  refine ⟨![a, b], (hm _).2 (Fin.forall_fin_two.2 ⟨ha, hb⟩), fun i t ht hd => ?_⟩
  fin_cases i
  · have e : t = ![t 0, b] := by
      funext j
      fin_cases j
      exacts [rfl, hd 1 (by decide)]
    have := h0 (t 0) ((hm t).1 ht 0)
    rw [← e] at this
    exact this
  · have e : t = ![a, t 1] := by
      funext j
      fin_cases j
      exacts [hd 0 (by decide), rfl]
    have := h1 (t 1) ((hm t).1 ht 1)
    rw [← e] at this
    exact this

/-- All Nash equilibria of the `3 × 3` game. -/
def squareChoice : ChoiceFunction (Fin 2 → Fin 3) := nashChoice _ square_exists

/-- **Theorem 10.4 needs single-valued choice**: with two players, a strongly Nash rationalizable
choice function (necessarily multi-valued) that is not Pareto rationalizable. -/
theorem theorem_10_4_single_valued_needed : ObservesAllForms squareChoice ∧
    (∃ R : Fin 2 → (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R squareChoice) ∧
    ¬ ParetoRationalizable (Fin 2) squareChoice ∧ ¬ squareChoice.SingleValued := by
  have hall := nashChoice_all square_exists
  have hN : ∃ R : Fin 2 → (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R squareChoice := ⟨_, fun i => payoffPref_isPreference _, hall.2⟩
  have hP : ¬ ParetoRationalizable (Fin 2) squareChoice := by
    refine not_pareto_of_cycle (s := ![0, 0]) _ ?_
    refine TransGen.head (b := ![2, 0]) ⟨0, ?_⟩ <| TransGen.head (b := ![2, 2]) ⟨1, ?_⟩ <|
      TransGen.head (b := ![1, 2]) ⟨0, ?_⟩ <| TransGen.head (b := ![1, 1]) ⟨1, ?_⟩ <|
      TransGen.head (b := ![0, 1]) ⟨0, ?_⟩ <| TransGen.single ⟨1, ?_⟩ <;>
      unfold Deviates <;> decide
  exact ⟨hall.1, hN, hP, fun h => hP (theorem_10_4 (by simp) hall.1 h hN)⟩

/-! ### An instance of Theorems 10.4 and 10.6 -/

/-- Each player likes larger own strategies and the opponent's smaller ones: the preference of
player 0 in the zero-sum game with payoff `s_0 - s_1`. -/
def sumPref (s t : Fin 2 → Fin 3) : Prop := (t 0).val + (s 1).val ≤ (s 0).val + (t 1).val

theorem sumPref_isPreference : IsPreference sumPref :=
  ⟨fun s t => by unfold sumPref; lia, fun s t u h h' => by unfold sumPref at *; lia⟩

theorem sum_exists (B : Set (Fin 2 → Fin 3)) (hB : IsGameForm B) :
    ∃ s, IsNash (zeroSum sumPref) B s ∧ ∀ t, IsNash (zeroSum sumPref) B t → t = s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have hle : ∀ i : Fin 2, ∀ x ∈ S i, x ≤ (S i).max' (hS i) := fun i x hx => Finset.le_max' _ x hx
  have hmem : (fun i => (S i).max' (hS i)) ∈ B := (hm _).2 fun i => Finset.max'_mem _ _
  refine ⟨fun i => (S i).max' (hS i), ⟨hmem, fun i t ht hd => ?_⟩, fun t ht => ?_⟩
  · have ht' := (hm t).1 ht
    fin_cases i
    · have h1 := hd 1 (by decide)
      have h0 := hle 0 _ (ht' 0)
      change sumPref (fun i => (S i).max' (hS i)) t
      unfold sumPref
      rw [h1]
      exact Nat.add_le_add_right h0 _
    · have h0 := hd 0 (by decide)
      have h1 := hle 1 _ (ht' 1)
      change sumPref t (fun i => (S i).max' (hS i))
      unfold sumPref
      rw [h0]
      exact Nat.add_le_add_left h1 _
  · have ht' := (hm t).1 ht.1
    have h0 := ht.2 0 (Function.update t 0 ((S 0).max' (hS 0))) ((hm _).2 (Fin.forall_fin_two.2
      ⟨by simpa using Finset.max'_mem _ _, by simpa using ht' 1⟩))
      fun j hj => Function.update_of_ne hj _ _
    have h1 := ht.2 1 (Function.update t 1 ((S 1).max' (hS 1))) ((hm _).2 (Fin.forall_fin_two.2
      ⟨by simpa using ht' 0, by simpa using Finset.max'_mem _ _⟩))
      fun j hj => Function.update_of_ne hj _ _
    change sumPref _ _ at h0
    change sumPref _ _ at h1
    simp only [sumPref, Function.update_self, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Function.update_of_ne] at h0 h1
    funext i
    fin_cases i
    · exact le_antisymm (hle 0 _ (ht' 0)) (Fin.le_def.2 (by lia))
    · exact le_antisymm (hle 1 _ (ht' 1)) (Fin.le_def.2 (by lia))

/-- The equilibria of the zero-sum game with payoff `s_0 - s_1`. -/
def sumChoice : ChoiceFunction (Fin 2 → Fin 3) :=
  nashChoice (zeroSum sumPref) fun B hB => (sum_exists B hB).imp fun _ h => h.1

/-- An instance of all hypotheses of Theorems 10.4 and 10.6. -/
theorem theorem_10_6_instance : ObservesAllForms sumChoice ∧ sumChoice.SingleValued ∧
    PersistentExpansion sumChoice ∧ PersistentContraction sumChoice ∧ Interchangeable sumChoice ∧
    TeamRationalizable sumChoice := by
  have hall := nashChoice_all fun B hB => (sum_exists B hB).imp fun _ h => h.1
  have hs : sumChoice.SingleValued := fun B hB => by
    obtain ⟨s, hs, hu⟩ := sum_exists B hB
    exact ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, hu⟩⟩
  obtain ⟨h1, h2, h3⟩ := (theorem_10_6 hall.1).1 ⟨_, sumPref_isPreference, hall.2⟩
  exact ⟨hall.1, hs, h1, h2, h3, theorem_10_4_team (by simp) hall.1 hs
    ⟨_, zeroSum_isPreference sumPref_isPreference, hall.2⟩⟩

/-- Footnote 3, p. 147: when each of two players cares about the difference of the material
payoffs, the payoffs add up to zero, and the game is a zero-sum game in the sense of the text. -/
theorem claim_10_1_footnote_3 {A : Fin 2 → Type*} (p : Fin 2 → (∀ i, A i) → ℝ) :
    (∀ s, (p 0 s - p 1 s) + (p 1 s - p 0 s) = 0) ∧
      zeroSum (fun s t => p 0 t - p 1 t ≤ p 0 s - p 1 s) =
        fun i s t => p i t - p (1 - i) t ≤ p i s - p (1 - i) s := by
  refine ⟨fun s => by ring, ?_⟩
  funext i s t
  fin_cases i
  · rfl
  · refine propext ⟨fun h => ?_, fun h => ?_⟩
    · change p 0 s - p 1 s ≤ p 0 t - p 1 t at h
      change p 1 t - p 0 t ≤ p 1 s - p 0 s
      linarith
    · change p 1 t - p 0 t ≤ p 1 s - p 0 s at h
      change p 0 s - p 1 s ≤ p 0 t - p 1 t
      linarith

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independence of the axioms, and the role of the domain

Chambers and Echenique, *Revealed Preference Theory*, §10.1 and §10.5 (pp. 144-146, 156).

* With one player, persistence under expansion is condition gamma of social choice theory, and
  condition alpha and the line property of persistence under contraction are independent of it and
  of each other. (Persistence under expansion does not follow from the other two:
  `claim_10_1_pareto_not_nash`.)
* Theorem 10.3 needs single-valued choice.
* Theorem 10.5 needs a line-closed domain.
* A choice function with one budget is always rationalizable (p. 156).
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice Relation

/-- With one player every nonempty set is a game form. -/
theorem isGameForm_of_unique {ι : Type*} {A : ι → Type*} [Unique ι] {B : Set (∀ i, A i)}
    (h : B.Nonempty) : IsGameForm B :=
  isGameForm_of_deviates (i := default) (s := h.some) h fun _ _ j hj =>
    absurd (Subsingleton.elim j default) hj

/-- With one player, persistence under expansion is condition gamma (p. 156): an element chosen
from two sets is chosen from their union. -/
theorem claim_10_5_gamma {ι : Type*} {A : ι → Type*} [Unique ι] (c : ChoiceFunction (∀ i, A i)) :
    PersistentExpansion c ↔ ∀ B B' : Set (∀ i, A i), B.Nonempty → B'.Nonempty →
      c.choice B ∩ c.choice B' ⊆ c.choice (B ∪ B') := by
  have hU : ∀ S S' : ∀ i, Set (A i),
      Set.univ.pi (fun i => S i ∪ S' i) = Set.univ.pi S ∪ Set.univ.pi S' := by
    intro S S'
    ext s
    simp only [Set.mem_union, Set.mem_univ_pi, Unique.forall_iff]
  constructor
  · intro h B B' hB hB'
    obtain ⟨S, hS, rfl⟩ := isGameForm_of_unique hB
    obtain ⟨S', hS', rfl⟩ := isGameForm_of_unique hB'
    rw [← hU]
    exact h S S' hS hS'
  · intro h S S' hS hS'
    rw [hU]
    exact h _ _ (isGameForm_pi hS).nonempty (isGameForm_pi hS').nonempty

/-- One player with strategies 0, 1, 2 who rejects 1 whenever 0 is available. -/
def gammaAlphaChoice : ChoiceFunction (Fin 1 → Fin 3) :=
  formChoice (fun B => {s | s ∈ B ∧ ¬ (s 0 = 1 ∧ ∃ t ∈ B, t 0 = 0)}) fun B hB => by
    refine ⟨?_, fun s hs => hs.1⟩
    by_cases h : ∃ t ∈ B, t 0 = 0
    · obtain ⟨t, ht, h0⟩ := h
      exact ⟨t, ht, fun h' => absurd (h0.symm.trans h'.1) (by decide)⟩
    · obtain ⟨t, ht⟩ := hB.nonempty
      exact ⟨t, ht, fun h' => h h'.2⟩

/-- The second property of persistence under contraction does not follow from the first together
with persistence under expansion. -/
theorem claim_10_1_line_contraction_independent : ObservesAllForms gammaAlphaChoice ∧
    PersistentExpansion gammaAlphaChoice ∧ gammaAlphaChoice.ConditionAlpha ∧
      ¬ LineContraction gammaAlphaChoice := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_, fun h => ?_⟩
  · rw [claim_10_5_gamma]
    rintro B B' - - s ⟨h1, h2⟩
    refine ⟨Or.inl h1.1, ?_⟩
    rintro ⟨hs, t, ht | ht, h0⟩
    exacts [h1.2 ⟨hs, t, ht, h0⟩, h2.2 ⟨hs, t, ht, h0⟩]
  · rintro B - B' - hsub s ⟨h1, hs⟩
    exact ⟨hs, fun ⟨h, t, ht, h0⟩ => h1.2 ⟨h, t, hsub ht, h0⟩⟩
  · have hm : (![1] : Fin 1 → Fin 3) ∈ gammaAlphaChoice.choice Set.univ := by
      refine h {![1], ![2]} (isGameForm_of_unique ⟨![1], by simp⟩) Set.univ isGameForm_univ
        ⟨0, fun s _ t _ j hj => absurd (Subsingleton.elim j 0) hj⟩ (Set.subset_univ _)
        ⟨![2], ⟨trivial, by simp⟩, by simp⟩ ⟨by simp, ?_⟩
      rintro ⟨-, t, rfl | rfl, h0⟩
      exacts [absurd h0 (by decide), absurd h0 (by decide)]
    exact hm.2 ⟨rfl, ![0], trivial, rfl⟩

/-- One player with strategies 0, 1, 2 who rejects 1 when 0 is available and 2 is not. -/
def gammaLineChoice : ChoiceFunction (Fin 1 → Fin 3) :=
  formChoice (fun B => {s | s ∈ B ∧ ¬ (s 0 = 1 ∧ (∃ t ∈ B, t 0 = 0) ∧ ∀ t ∈ B, t 0 ≠ 2)})
    fun B hB => by
      refine ⟨?_, fun s hs => hs.1⟩
      by_cases h : ∃ t ∈ B, t 0 = 0
      · obtain ⟨t, ht, h0⟩ := h
        exact ⟨t, ht, fun h' => absurd (h0.symm.trans h'.1) (by decide)⟩
      · obtain ⟨t, ht⟩ := hB.nonempty
        exact ⟨t, ht, fun h' => h h'.2.1⟩

/-- Condition alpha does not follow from persistence under expansion and the second property of
persistence under contraction. -/
theorem claim_10_1_alpha_independent : ObservesAllForms gammaLineChoice ∧
    PersistentExpansion gammaLineChoice ∧ LineContraction gammaLineChoice ∧
      ¬ gammaLineChoice.ConditionAlpha := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_, fun h => ?_⟩
  · rw [claim_10_5_gamma]
    rintro B B' - - s ⟨h1, h2⟩
    refine ⟨Or.inl h1.1, ?_⟩
    rintro ⟨hs, ⟨t, ht | ht, h0⟩, h3⟩
    exacts [h1.2 ⟨hs, ⟨t, ht, h0⟩, fun u hu => h3 u (Or.inl hu)⟩,
      h2.2 ⟨hs, ⟨t, ht, h0⟩, fun u hu => h3 u (Or.inr hu)⟩]
  · rintro B - B' - - hsub ⟨t, ht, htB⟩ s hs
    refine ⟨hsub hs.1, fun ⟨h1, ⟨u, hu, hu0⟩, h2⟩ => ?_⟩
    -- `B'` offers 0 and 1 only, so the element of `B` chosen from `B'` is 0
    have h3 : t 0 = 0 := by
      have a1 : t 0 ≠ 1 := fun h => ht.2 ⟨h, ⟨u, hu, hu0⟩, h2⟩
      have a2 := h2 t ht.1
      lia
    exact hs.2 ⟨h1, ⟨t, htB, h3⟩, fun v hv => h2 v (hsub hv)⟩
  · have hm := h {![0], ![1]} (isGameForm_of_unique ⟨![0], by simp⟩) Set.univ isGameForm_univ
      (Set.subset_univ _) (a := ![1]) ⟨⟨trivial, fun h' => h'.2.2 ![2] trivial rfl⟩, by simp⟩
    refine hm.2 ⟨rfl, ⟨![0], by simp, rfl⟩, ?_⟩
    rintro t (rfl | rfl) <;> decide

/-! ### Theorem 10.3 needs single-valued choice -/

/-- Two agents: `(0, 1)` dominates `(0, 0)`, `(1, 0)` is not comparable with these, and `(1, 1)`
is worst. -/
def paretoPayoff (i : Fin 2) (s : Fin 2 → Fin 2) : ℕ :=
  if s 0 = 0 then (if s 1 = 0 then 1 else 2) else if s 1 = 0 then (if i = 0 then 0 else 3) else 0

/-- All Pareto undominated profiles of a game form. -/
def paretoChoice : ChoiceFunction (Fin 2 → Fin 2) :=
  formChoice (fun B => {s | s ∈ B ∧ ¬ ∃ t ∈ B,
    ParetoDominates (fun i => payoffPref (paretoPayoff i)) t s}) fun B hB => by
      refine ⟨?_, fun s hs => hs.1⟩
      obtain ⟨s, hs, hmax⟩ := Set.exists_max_image B (fun s => paretoPayoff 0 s + paretoPayoff 1 s)
        (Set.toFinite B) hB.nonempty
      refine ⟨s, hs, fun ⟨t, ht, h1, i, h2⟩ => ?_⟩
      have a := hmax t ht
      have b0 : paretoPayoff 0 s ≤ paretoPayoff 0 t := h1 0
      have b1 : paretoPayoff 1 s ≤ paretoPayoff 1 t := h1 1
      have h3 := not_le.1 h2.2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at h3 <;> lia

/-- Without `|c(S)| = 1` Theorem 10.3 fails (p. 145): a Pareto rationalizable joint choice function
that is not team rationalizable. -/
theorem theorem_10_3_single_valued_needed : ObservesAllForms paretoChoice ∧
    ParetoRationalizable (Fin 2) paretoChoice ∧ ¬ TeamRationalizable paretoChoice := by
  refine ⟨fun _ => Iff.rfl, ⟨_, fun i => payoffPref_isPreference _, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨V, hV, h⟩
  have hd : Deviates (A := fun _ : Fin 2 => Fin 2) 1 ![0, 0] ![0, 1] := by
    unfold Deviates
    decide
  have hd' : Deviates (A := fun _ : Fin 2 => Fin 2) 0 ![0, 0] ![1, 0] := by
    unfold Deviates
    decide
  have h1 : (![0, 0] : Fin 2 → Fin 2) ∈ paretoChoice.choice {![0, 0], ![1, 0]} := by
    refine ⟨by simp, ?_⟩
    rintro ⟨t, rfl | rfl, ht⟩ <;> revert ht <;> unfold ParetoDominates StrictPart payoffPref <;>
      decide
  have h2 : (![1, 0] : Fin 2 → Fin 2) ∈ paretoChoice.choice Set.univ := by
    refine ⟨trivial, ?_⟩
    rintro ⟨t, -, ht⟩
    revert t
    unfold ParetoDominates StrictPart payoffPref
    decide
  have h3 : (![0, 0] : Fin 2 → Fin 2) ∉ paretoChoice.choice {![0, 0], ![0, 1]} := by
    refine fun hm => hm.2 ⟨![0, 1], by simp, ?_⟩
    unfold ParetoDominates StrictPart payoffPref
    decide
  rw [h _ (isGameForm_pair hd')] at h1
  rw [h _ isGameForm_univ] at h2
  rw [h _ (isGameForm_pair hd)] at h3
  refine h3 ⟨by simp, ?_⟩
  rintro t (rfl | rfl)
  · exact hV.refl _
  · exact hV.trans _ _ _ (h1.2 _ (by simp)) (h2.2 _ trivial)

/-! ### Theorem 10.5 needs a line-closed domain -/

/-- Three observed forms: all profiles, and the two lines of player 1. From the lines both profiles
are chosen, from the whole form only those in which player 1 plays 1. -/
def openDomainChoice : ChoiceFunction (Fin 2 → Fin 2) where
  budgets := {B | B = Set.univ ∨ ∃ a : Fin 2, B = {s | s 0 = a}}
  choice B := {s | s ∈ B ∧ (B = Set.univ → s 1 = 1)}
  budget_nonempty := by
    rintro B (rfl | ⟨a, rfl⟩)
    exacts [Set.univ_nonempty, ⟨fun _ => a, rfl⟩]
  choice_nonempty := by
    rintro B (rfl | ⟨a, rfl⟩)
    exacts [⟨![0, 1], trivial, fun _ => rfl⟩, ⟨![a, 1], rfl, fun _ => rfl⟩]
  choice_subset := fun _ _ _ hs => hs.1

/-- Line-closedness cannot be dropped from Theorem 10.5 (p. 146): this joint choice function
satisfies N-congruence and is not strongly Nash rationalizable by preferences. -/
theorem theorem_10_5_line_closed_needed : IsJoint openDomainChoice ∧ NCongruent openDomainChoice ∧
    ¬ LineClosed openDomainChoice ∧
    ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R openDomainChoice := by
  have hne : ∀ a : Fin 2, ({s | s 0 = a} : Set (Fin 2 → Fin 2)) ≠ Set.univ := fun a h => by
    have h0 : (![a + 1, 0] : Fin 2 → Fin 2) 0 = a := h.symm.subset (Set.mem_univ _)
    exact (show ∀ a : Fin 2, (![a + 1, 0] : Fin 2 → Fin 2) 0 ≠ a by decide) a h0
  have hN : NCongruent openDomainChoice := by
    rintro B (rfl | ⟨a, rfl⟩) s hs hT
    · refine ⟨trivial, fun _ => ?_⟩
      by_contra h1
      -- player 0 has no revealed comparison from `s`, except with `s` itself
      have key : ∀ t, TransGen (NashRevealed openDomainChoice 0) s t → s 1 ≠ 1 → t = s := by
        intro t ht
        refine claim_1_3_transGen_eq_inter.1 ht (fun x y => x 1 ≠ 1 → y = x)
          (fun x y z hxy hyz hx => ?_) ?_
        · obtain rfl := hxy hx
          exact hyz hx
        · rintro x y ⟨hd, D, rfl | ⟨b, rfl⟩, hx, hy, hc⟩ hx1
          · exact absurd (hc.2 rfl) hx1
          · exact hd.eq (Eq.trans hy (Eq.symm hx))
      have := key (Function.update s 0 (s 0 + 1)) (hT 0 _ trivial fun j hj =>
        Function.update_of_ne hj _ _) h1
      have h0 := congrFun this 0
      simp at h0
    · exact ⟨hs, fun h => absurd h (hne a)⟩
  have hR : ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R openDomainChoice := by
    rintro ⟨R, hR, h⟩
    have key : ∀ a b : Fin 2, a ≠ b → ¬ R 0 ![a, 0] ![b, 0] := by
      intro a b hab hr
      have hl : (![a, 0] : Fin 2 → Fin 2) ∈ openDomainChoice.choice {s | s 0 = a} :=
        ⟨rfl, fun h => absurd h (hne a)⟩
      rw [h _ (Or.inr ⟨a, rfl⟩)] at hl
      have hu : (![a, 0] : Fin 2 → Fin 2) ∈ openDomainChoice.choice Set.univ := by
        rw [h _ (Or.inl rfl)]
        refine ⟨trivial, fun i t _ hd => ?_⟩
        fin_cases i
        · by_cases hta : t 0 = a
          · rw [hd.eq hta]
            exact (hR 0).refl _
          · have : t = ![b, 0] := by
              funext j
              fin_cases j
              · change t 0 = b
                lia
              · exact hd 1 (by decide)
            rw [this]
            exact hr
        · exact hl.2 1 t (hd 0 (by decide)) hd
      exact absurd (show (0 : Fin 2) = 1 from hu.2 rfl) (by decide)
    exact ((hR 0).complete ![0, 0] ![1, 0]).elim (key 0 1 (by decide)) (key 1 0 (by decide))
  refine ⟨?_, hN, fun hl => hR ((theorem_10_5 hl).2 hN), hR⟩
  rintro B (rfl | ⟨a, rfl⟩)
  · exact isGameForm_univ
  · exact isGameForm_of_deviates (i := 1) (s := ![a, 0]) ⟨![a, 0], rfl⟩ fun t ht j hj => by
      obtain rfl : j = 0 := by lia
      exact ht

/-- "A choice function defined only on one budget is always rationalizable" (p. 156), by a
preference relation. -/
theorem claim_10_5_one_budget {X : Type*} (c : ChoiceFunction X) (h : c.budgets.Subsingleton) :
    ∃ R, IsPreference R ∧ c.StronglyRationalizes R := by
  rcases c.budgets.eq_empty_or_nonempty with he | ⟨B, hB⟩
  · exact ⟨_, isPreference_true X, fun D hD => absurd hD (by simp [he])⟩
  · refine ⟨fun x y => y ∈ c.choice B → x ∈ c.choice B, ⟨fun x y => by tauto,
      fun x y z h1 h2 h3 => h1 (h2 h3)⟩, fun D hD => ?_⟩
    obtain rfl := h hB hD
    obtain ⟨z, hz⟩ := c.choice_nonempty _ hB
    exact Set.Subset.antisymm (fun x hx => ⟨c.choice_subset _ hB hx, fun _ _ _ => hx⟩)
      fun x hx => hx.2 z (c.choice_subset _ hB hz) hz

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bayesian rationalization of direct revelation mechanisms

Chambers and Echenique, *Revealed Preference Theory*, §10.2 (pp. 147-149).

Agents `ι` (finitely many), finite type spaces `Ty i`, any set `X` of outcomes. A direct revelation
mechanism is a function `g : (∀ i, Ty i) → X`. Theorem 10.7 (Ledyard): every direct mechanism is
strongly rationalized by some Bayesian environment. The book argues with a theorem of the
alternative; here the environment is explicit: every agent gets 1 if the outcome is the one that the
mechanism assigns to the true types, and 0 otherwise, and beliefs are uniform. So a
common prior with full support and identical utilities are possible as well.

Type spaces must be nonempty, which the book leaves implicit (`theorem_10_7_empty_types`).
-/

namespace CE.Games

variable {ι : Type*} {Ty : ι → Type*} {X : Type*}

/-- Type profiles `t_-i` of the agents other than `i`. -/
abbrev OtherTypes (Ty : ι → Type*) (i : ι) : Type _ := ∀ j : {j // j ≠ i}, Ty j

/-- The type profile `(t_i, t_-i)`. -/
def joinType [DecidableEq ι] (i : ι) (a : Ty i) (o : OtherTypes Ty i) : ∀ j, Ty j :=
  fun j => if h : j = i then h ▸ a else o ⟨j, h⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ty i)]

variable (ι Ty X)

/-- A **Bayesian environment** (p. 148): utilities `u_i(x, t)` that may depend on all types, and
beliefs `p_i(t_-i | t_i)`. No common prior is assumed. -/
structure BayesianEnv where
  utility : ι → X → (∀ j, Ty j) → ℝ
  belief : ∀ i, Ty i → OtherTypes Ty i → ℝ
  belief_nonneg : ∀ i a o, 0 ≤ belief i a o
  belief_sum : ∀ i a, ∑ o, belief i a o = 1

variable {ι Ty X}

/-- Expected utility of agent `i` of type `a` who reports `b` when the others are truthful: the sums
in (10.1). -/
def interim (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) (i : ι) (a b : Ty i) : ℝ :=
  ∑ o, E.utility i (g (joinType i b o)) (joinType i a o) * E.belief i a o

/-- `b` is a report that changes the outcome for some types of the others: `b ∈ T_i'(a)`. -/
def Matters (g : (∀ j, Ty j) → X) (i : ι) (a b : Ty i) : Prop :=
  ∃ o, g (joinType i a o) ≠ g (joinType i b o)

/-- `E` **strongly rationalizes** the direct mechanism `g` (p. 148, (10.1)). -/
def StronglyRationalizesMechanism (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) : Prop :=
  ∀ i a b, Matters g i a b → interim E g i a b < interim E g i a a

/-- Truth-telling, or any strategy profile `σ`, is a **Bayesian Nash equilibrium** of the direct
revelation game. -/
def IsBayesNash (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) (σ : ∀ i, Ty i → Ty i) : Prop :=
  ∀ i a b, ∑ o, E.utility i (g (joinType i b fun j => σ j (o j))) (joinType i a o) *
      E.belief i a o ≤
    ∑ o, E.utility i (g (joinType i (σ i a) fun j => σ j (o j))) (joinType i a o) * E.belief i a o

/-- The environment used for Theorem 10.7: utility 1 for the outcome `g(t)`, uniform beliefs. -/
noncomputable def uniformEnv [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) : BayesianEnv ι Ty X where
  utility _ x t := by classical exact if x = g t then 1 else 0
  belief i _ _ := (Fintype.card (OtherTypes Ty i) : ℝ)⁻¹
  belief_nonneg _ _ _ := by positivity
  belief_sum i _ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem uniformEnv_strong [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) :
    StronglyRationalizesMechanism (uniformEnv g) g := by
  classical
  rintro i a b ⟨o, ho⟩
  have hpos : (0 : ℝ) < (Fintype.card (OtherTypes Ty i) : ℝ)⁻¹ := by
    have : 0 < Fintype.card (OtherTypes Ty i) := Fintype.card_pos
    positivity
  refine Finset.sum_lt_sum (fun o' _ => ?_) ⟨o, Finset.mem_univ _, ?_⟩
  · simp only [uniformEnv, ite_true]
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    split_ifs <;> norm_num
  · simp only [uniformEnv, ite_true, ho.symm, ite_false, zero_mul, one_mul]
    exact hpos

/-- **Theorem 10.7** (Ledyard; Chambers-Echenique, p. 148): for every direct revelation mechanism
there is a Bayesian environment that strongly rationalizes it. The set of outcomes may be infinite;
the type spaces are nonempty. -/
theorem theorem_10_7 [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) :
    ∃ E : BayesianEnv ι Ty X, StronglyRationalizesMechanism E g := ⟨_, uniformEnv_strong g⟩

/-- A sharper form of Theorem 10.7. The book does not assume a common prior (p. 148); one can have
it: beliefs are the conditional probabilities of one prior `μ` with full support, and all agents
have the same utility function. -/
theorem theorem_10_7_common_prior [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) :
    ∃ E : BayesianEnv ι Ty X, StronglyRationalizesMechanism E g ∧
      (∀ i j, E.utility i = E.utility j) ∧
      ∃ μ : (∀ j, Ty j) → ℝ, (∀ t, 0 < μ t) ∧ ∑ t, μ t = 1 ∧
        ∀ i a o, E.belief i a o = μ (joinType i a o) / ∑ o', μ (joinType i a o') := by
  refine ⟨_, uniformEnv_strong g, fun _ _ => rfl,
    fun _ => (Fintype.card (∀ j, Ty j) : ℝ)⁻¹, fun _ => ?_, ?_, fun i a o => ?_⟩
  · have : 0 < Fintype.card (∀ j, Ty j) := Fintype.card_pos
    positivity
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · have h1 : (Fintype.card (∀ j, Ty j) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := ∀ j, Ty j)).ne'
    have h2 : (Fintype.card (OtherTypes Ty i) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := OtherTypes Ty i)).ne'
    simp only [uniformEnv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- A strongly rationalizing environment makes truth-telling a Bayesian Nash equilibrium, and every
other best report gives the same outcomes (pp. 147-148). -/
theorem claim_10_2_truthful {E : BayesianEnv ι Ty X} {g : (∀ j, Ty j) → X}
    (h : StronglyRationalizesMechanism E g) : IsBayesNash E g (fun _ a => a) ∧
      ∀ i a b, interim E g i a a ≤ interim E g i a b →
        ∀ o, g (joinType i a o) = g (joinType i b o) := by
  refine ⟨fun i a b => ?_, fun i a b hle o => ?_⟩
  · by_cases hm : Matters g i a b
    · exact (h i a b hm).le
    · unfold Matters at hm
      push Not at hm
      refine (Finset.sum_congr rfl fun o _ => ?_).le
      change _ = E.utility i (g (joinType i a o)) _ * _
      rw [hm o]
  · by_contra hne
    exact absurd (h i a b ⟨o, hne⟩) (not_lt.2 hle)

/-- The question on p. 148, whether a mechanism can be the **unique** Bayesian Nash equilibrium of
the direct revelation game, has a negative answer in general, at the level of strategies: for this
mechanism every strongly rationalizing environment has a second equilibrium, in which both agents
always misreport. -/
theorem claim_10_2_not_unique :
    ∃ g : (Fin 2 → Bool) → Bool, ∀ E : BayesianEnv (Fin 2) (fun _ => Bool) Bool,
      StronglyRationalizesMechanism E g →
        IsBayesNash E g (fun _ a => a) ∧ IsBayesNash E g (fun _ a => !a) := by
  refine ⟨fun t => Bool.xor (t 0) (t 1), fun E hE => ⟨(claim_10_2_truthful hE).1, fun i a b => ?_⟩⟩
  let J := @joinType (Fin 2) (fun _ => Bool) _
  have key : ∀ (i : Fin 2) (b : Bool) (o : OtherTypes (fun _ : Fin 2 => Bool) i),
      Bool.xor (J i b (fun j => !(o j)) 0) (J i b (fun j => !(o j)) 1) =
        Bool.xor (J i (!b) o 0) (J i (!b) o 1) := by
    intro i b o
    fin_cases i <;> simp [J, joinType]
  have ht := (claim_10_2_truthful hE).1 i a (!b)
  simp only at ht ⊢
  simp only [J] at key
  simp only [key, Bool.not_not]
  exact ht

/-- With an empty type space there may be no Bayesian environment at all, so Theorem 10.7 needs
nonempty type spaces: here agent 0 has one type and agent 1 none. -/
theorem theorem_10_7_empty_types :
    IsEmpty (BayesianEnv (Fin 2) (fun i => {_n : Fin 1 // i = 0}) Bool) := by
  refine ⟨fun E => ?_⟩
  have h := E.belief_sum 0 ⟨0, rfl⟩
  have : IsEmpty (OtherTypes (fun i : Fin 2 => {_n : Fin 1 // i = 0}) 0) :=
    ⟨fun o => absurd (o ⟨1, by decide⟩).2 (by decide)⟩
  simp at h

/-! ### The steps of the proof in the book -/

variable [Fintype X] [DecidableEq X]

/-- The coefficients `1_{g(t_i, t_-i) = x} - 1_{g(t_i', t_-i) = x}` of (10.2) and (10.3). -/
def reportCoef (g : (∀ j, Ty j) → X) (i : ι) (a b : Ty i) (o : OtherTypes Ty i) (x : X) : ℝ :=
  (if g (joinType i a o) = x then 1 else 0) - if g (joinType i b o) = x then 1 else 0

/-- (10.1) is equivalent to (10.2), p. 148: the difference of the two sides. -/
theorem claim_10_2_display_10_2 (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) (i : ι)
    (a b : Ty i) : interim E g i a a - interim E g i a b =
      ∑ o, ∑ x, E.utility i x (joinType i a o) * E.belief i a o * reportCoef g i a b o x := by
  unfold interim
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp [reportCoef, mul_sub, Finset.sum_sub_distrib]

omit [∀ i, Fintype (Ty i)] [Fintype ι] in
/-- The other coordinates of `(t_i, t_-i)` are `t_-i`. -/
theorem joinType_other (i : ι) (a : Ty i) (o : OtherTypes Ty i) :
    (fun j : {j // j ≠ i} => joinType i a o j) = o := by
  funext j
  simp [joinType, j.2]

/-- For a given type `t_i`, (10.2) is solvable in `u_i` and `p_i` iff (10.3) is solvable in
`w : X × T_-i → ℝ` (p. 148). -/
theorem claim_10_2_display_10_3 [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) (i : ι) (a : Ty i) :
    (∃ E : BayesianEnv ι Ty X, ∀ b, Matters g i a b →
      0 < ∑ o, ∑ x, E.utility i x (joinType i a o) * E.belief i a o * reportCoef g i a b o x) ↔
    ∃ w : X → OtherTypes Ty i → ℝ, ∀ b, Matters g i a b →
      0 < ∑ o, ∑ x, w x o * reportCoef g i a b o x := by
  refine ⟨fun ⟨E, hE⟩ => ⟨fun x o => E.utility i x (joinType i a o) * E.belief i a o, hE⟩, ?_⟩
  rintro ⟨w, hw⟩
  refine ⟨{ uniformEnv g with
    utility := fun _ x t => w x (fun j => t j) * Fintype.card (OtherTypes Ty i) }, fun b hb => ?_⟩
  have h2 : (Fintype.card (OtherTypes Ty i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := OtherTypes Ty i)).ne'
  simpa only [uniformEnv, joinType_other, mul_assoc, mul_inv_cancel₀ h2, mul_one] using hw b hb

omit [Fintype ι] [Fintype X] in
/-- The certificate (10.4) of the theorem of the alternative does not exist (p. 149): nonnegative
weights on the reports that matter, for which all weighted coefficients cancel, are zero. -/
theorem claim_10_2_display_10_4 (g : (∀ j, Ty j) → X) (i : ι) (a : Ty i) (η : Ty i → ℝ)
    (h0 : ∀ b, 0 ≤ η b) (hsupp : ∀ b, ¬ Matters g i a b → η b = 0)
    (h : ∀ o x, ∑ b, η b * reportCoef g i a b o x = 0) : ∀ b, η b = 0 := by
  intro b
  by_cases hb : Matters g i a b
  · obtain ⟨o, ho⟩ := hb
    have hterm : ∀ b', 0 ≤ η b' * reportCoef g i a b' o (g (joinType i a o)) := fun b' => by
      refine mul_nonneg (h0 b') ?_
      unfold reportCoef
      split_ifs <;> simp_all
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hterm b').1 (h o _) b (Finset.mem_univ _)
    simpa [reportCoef, ho.symm] using this
  · exact hsupp b hb

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Aggregate matchings, their graphs, and minimal cycles

Chambers and Echenique, *Revealed Preference Theory*, §10.4, pp. 153-154: aggregate matchings,
blocking pairs, stability, stable-rationalizability, the graph of a matching, minimal paths and
minimal cycles.

A linear order of the book is complete, hence reflexive; the preferences in the definition of a
blocking pair are its strict part. A closed path `⟨v₀, …, v_N⟩`, `v_N = v₀`, is a function on
`ZMod N`.

The book calls a cycle minimal if for *any* two of its vertices the two paths between them along
the cycle are distinct and minimal. In an undirected graph two consecutive vertices are joined by an
edge, so that the long way round is never minimal: only the back-and-forth walks `⟨a, b, a⟩` satisfy
the printed definition. The repaired definition `MinimalCycle` asks for at least four vertices and
for minimal paths between any two vertices that are not consecutive; it is equivalent to the
cycle being chordless.
-/

namespace CE.Games

open CE.Foundations

variable {M W V : Type*}

/-- An aggregate matching with `KM m` men of type `m` and `KW w` women of type `w`, p. 154. -/
def IsAggregateMatching [Fintype M] [Fintype W] (KM : M → ℕ) (KW : W → ℕ) (X : M → W → ℕ) :
    Prop :=
  (∀ m, ∑ w, X m w = KM m) ∧ ∀ w, ∑ m, X m w = KW w

/-- A preference profile: a linear order over women for every type of man, and conversely. -/
def IsMatchingProfile (RM : M → W → W → Prop) (RW : W → M → M → Prop) : Prop :=
  (∀ m, IsStrictPreference (RM m)) ∧ ∀ w, IsStrictPreference (RW w)

/-- `(m, w)` is a blocking pair for `X`, p. 154. -/
def BlockingPair (RM : M → W → W → Prop) (RW : W → M → M → Prop) (X : M → W → ℕ) (m : M) (w : W) :
    Prop :=
  ∃ m' w', StrictPart (RW w) m m' ∧ StrictPart (RM m) w w' ∧ 0 < X m w' ∧ 0 < X m' w

/-- `X` is stable: there are no blocking pairs, p. 154. -/
def IsStableMatching (RM : M → W → W → Prop) (RW : W → M → M → Prop) (X : M → W → ℕ) : Prop :=
  ∀ m w, ¬ BlockingPair RM RW X m w

/-- `X` is stable-rationalizable, p. 154. The numbers of agents are the row and column sums. -/
def StableRationalizable (X : M → W → ℕ) : Prop :=
  ∃ RM RW, IsMatchingProfile RM RW ∧ IsStableMatching RM RW X

/-- The vertices of the graph of `X`: the nonzero entries, p. 154. -/
abbrev MatchVertex (X : M → W → ℕ) : Type _ := {p : M × W // 0 < X p.1 p.2}

/-- The graph of a matching, p. 154: an edge joins two different nonzero entries in the same row or
the same column. -/
def matchGraph (X : M → W → ℕ) : SimpleGraph (MatchVertex X) where
  Adj p q := p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every matrix of nonnegative integers is a matching for its own row and column sums. -/
theorem isAggregateMatching_self [Fintype M] [Fintype W] (X : M → W → ℕ) :
    IsAggregateMatching (fun m => ∑ w, X m w) (fun w => ∑ m, X m w) X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- `⟨v 0, …, v N⟩` is a path, p. 154. -/
def IsGraphPath (G : SimpleGraph V) (v : ℕ → V) (N : ℕ) : Prop := ∀ n < N, G.Adj (v n) (v (n + 1))

/-- The path `⟨v 0, …, v N⟩` is minimal: no proper subsequence is a path that connects `v 0` and
`v N`, p. 154. -/
def MinimalPath (G : SimpleGraph V) (v : ℕ → V) (N : ℕ) : Prop :=
  IsGraphPath G v N ∧ ¬ ∃ L < N, ∃ s : ℕ → ℕ, (∀ i < L, s i < s (i + 1)) ∧ s L ≤ N ∧
    v (s 0) = v 0 ∧ v (s L) = v N ∧ IsGraphPath G (fun i => v (s i)) L

/-- The closed path `⟨c 0, c 1, …, c (N - 1), c 0⟩` is a cycle, p. 154. -/
def IsClosedPath (G : SimpleGraph V) {N : ℕ} (c : ZMod N → V) : Prop :=
  0 < N ∧ ∀ a, G.Adj (c a) (c (a + 1))

/-- The path along the cycle `c` that starts at position `a`. -/
def cycleArc {N : ℕ} (c : ZMod N → V) (a : ZMod N) : ℕ → V := fun j => c (a + j)

/-- The definition of a minimal cycle as printed on p. 154: for any two vertices, the paths along
the cycle from the first to the second and from the second to the first are distinct and minimal. -/
def PrintedMinimalCycle (G : SimpleGraph V) {N : ℕ} (c : ZMod N → V) : Prop :=
  IsClosedPath G c ∧ ∀ a, ∀ k, 0 < k → k < N → c a ≠ c (a + k) →
    MinimalPath G (cycleArc c a) k ∧ MinimalPath G (cycleArc c (a + k)) (N - k) ∧
      ¬ (k = N - k ∧ ∀ j ≤ k, cycleArc c a j = cycleArc c (a + k) j)

/-- The printed definition when a path and its reversal count as the same path. -/
def PrintedMinimalCycleUnoriented (G : SimpleGraph V) {N : ℕ} (c : ZMod N → V) : Prop :=
  PrintedMinimalCycle G c ∧ ∀ a, ∀ k, 0 < k → k < N → c a ≠ c (a + k) →
      ¬ (k = N - k ∧ ∀ j ≤ k, cycleArc c a j = cycleArc c (a + k) (k - j))

/-- Minimal cycle, repaired: at least four vertices, and between any two vertices that are not
consecutive on the cycle both paths along the cycle are minimal. (The path from `a` to `a + k` is
one of the two paths, the other one is the path from `a' = a + k` to `a' + (N - k)`.) -/
def MinimalCycle (G : SimpleGraph V) {N : ℕ} (c : ZMod N → V) : Prop :=
  4 ≤ N ∧ IsClosedPath G c ∧ ∀ a, ∀ k, 2 ≤ k → k + 2 ≤ N → MinimalPath G (cycleArc c a) k

/-- Two cycles are the same if they differ by a rotation or a reversal. -/
def SameCycle {N N' : ℕ} (c : ZMod N → V) (c' : ZMod N' → V) : Prop :=
  N = N' ∧ ∃ s : ZMod N, (∀ t : ℕ, c' t = c (s + t)) ∨ ∀ t : ℕ, c' t = c (s - t)

/-- Two cycles are connected: a path joins a vertex of one to a vertex of the other, p. 154. -/
def CyclesConnected (G : SimpleGraph V) {N N' : ℕ} (c : ZMod N → V) (c' : ZMod N' → V) : Prop :=
  ∃ a b, ∃ v : ℕ → V, ∃ L, IsGraphPath G v L ∧ v 0 = c a ∧ v L = c' b

/-- Paths in the sense of the book connect exactly the vertices that are reachable in Mathlib's
sense. -/
theorem reachable_iff_path (G : SimpleGraph V) (x y : V) :
    G.Reachable x y ↔ ∃ v : ℕ → V, ∃ L, IsGraphPath G v L ∧ v 0 = x ∧ v L = y := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.getVert, p.length, fun n hn => p.adj_getVert_succ hn, p.getVert_zero,
      p.getVert_length⟩
  · rintro ⟨v, L, hp, rfl, rfl⟩
    have : ∀ n ≤ L, G.Reachable (v 0) (v n) := by
      intro n
      induction n with
      | zero => exact fun _ => SimpleGraph.Reachable.refl _
      | succ n ih => exact fun hn => (ih (by omega)).trans (hp n hn).reachable
    exact this L le_rfl

/-- A nonzero natural number below `N` is nonzero in `ZMod N`. -/
theorem zmod_cast_ne_zero {N k : ℕ} (h0 : 0 < k) (hk : k < N) : (k : ZMod N) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hk

/-- Every position is reached from every other by a number of steps smaller than `N`. -/
theorem zmod_exists_add {N : ℕ} (hN : 0 < N) (a b : ZMod N) : ∃ k : ℕ, k < N ∧ b = a + k := by
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨(b - a).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

/-- **Definition of a minimal cycle, p. 154, as printed**: it is only satisfied by back-and-forth
walks `⟨a, b, a⟩`, in every graph. -/
theorem claim_10_4_printed_minimal_cycle {G : SimpleGraph V} {N : ℕ} {c : ZMod N → V}
    (h : PrintedMinimalCycle G c) : N = 2 := by
  obtain ⟨⟨h0, hc⟩, h⟩ := h
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · obtain rfl : N = 1 := by omega
    exact absurd (congrArg c (Subsingleton.elim (0 : ZMod 1) (0 + 1))) (hc 0).ne
  · by_contra hne
    have hz : (0 : ZMod N) + (1 : ℕ) = 0 + 1 := by simp
    have h1 := (h 0 1 one_pos (by omega) (by rw [hz]; exact (hc 0).ne)).2.1
    have hend : cycleArc c (0 + (1 : ℕ)) (N - 1) = c 0 := by
      unfold cycleArc
      congr 1
      rw [zero_add, ← Nat.cast_add, show 1 + (N - 1) = N by omega, ZMod.natCast_self]
    have hst : cycleArc c (0 + (1 : ℕ)) 0 = c (0 + 1) := by simp [cycleArc]
    refine h1.2 ⟨1, by omega, fun i => i * (N - 1), fun i hi => ?_, by simp, by simp,
      by simp, ?_⟩
    · have : i = 0 := by omega
      subst this
      simp only [zero_mul, zero_add, one_mul]
      omega
    · intro n hn
      have : n = 0 := by omega
      subst this
      simp only [zero_mul, zero_add, one_mul]
      simp only [zero_add] at hend hst
      rw [hend, hst]
      simpa using (hc 0).symm

/-- Conversely every edge gives a cycle `⟨a, b, a⟩` that is minimal by the printed definition. -/
theorem claim_10_4_printed_minimal_cycle_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    PrintedMinimalCycle G (fun a : ZMod 2 => if a = 0 then x else y) := by
  have hp : ∀ v : ℕ → V, G.Adj (v 0) (v 1) → MinimalPath G v 1 := by
    intro v hv
    refine ⟨fun n hn => ?_, ?_⟩
    · obtain rfl : n = 0 := by omega
      exact hv
    · rintro ⟨L, hL, s, -, -, h0, h1, -⟩
      obtain rfl : L = 0 := by omega
      exact hv.ne (h0.symm.trans h1)
  have hc : ∀ a : ZMod 2, G.Adj (if a = 0 then x else y) (if a + 1 = 0 then x else y) := by
    intro a
    fin_cases a
    · exact h
    · exact h.symm
  refine ⟨⟨two_pos, hc⟩, fun a k h0 h2 _ => ?_⟩
  obtain rfl : k = 1 := by omega
  refine ⟨hp _ ?_, hp _ ?_, fun h => ?_⟩
  · simpa [cycleArc] using hc a
  · simpa [cycleArc] using hc (a + 1)
  · have := h.2 0 (by omega)
    simp only [cycleArc, Nat.cast_zero, add_zero, Nat.cast_one] at this
    exact (hc a).ne this

/-- If moreover a path and its reversal are not counted as distinct, no cycle at all is minimal by
the printed definition. -/
theorem claim_10_4_printed_minimal_cycle_unoriented {G : SimpleGraph V} {N : ℕ} (c : ZMod N → V) :
    ¬ PrintedMinimalCycleUnoriented G c := by
  rintro ⟨h, h'⟩
  obtain rfl := claim_10_4_printed_minimal_cycle h
  have hz : (0 : ZMod 2) + (1 : ℕ) = 0 + 1 := by simp
  refine h' 0 1 one_pos one_lt_two (by rw [hz]; exact (h.1.2 0).ne) ⟨rfl, fun j hj => ?_⟩
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  interval_cases j <;> simp [cycleArc, h2]

/-- The repaired definition of a minimal cycle is equivalent to: at least four vertices, all
different, and no edges other than those of the cycle. -/
theorem minimalCycle_iff_chordless {G : SimpleGraph V} {N : ℕ} {c : ZMod N → V} :
    MinimalCycle G c ↔ 4 ≤ N ∧ Function.Injective c ∧
      ∀ a b, G.Adj (c a) (c b) ↔ b = a + 1 ∨ a = b + 1 := by
  constructor
  · rintro ⟨h4, hc, hm⟩
    have hns : ∀ a, ∀ k : ℕ, 2 ≤ k → k + 2 ≤ N → c a ≠ c (a + k) ∧ ¬ G.Adj (c a) (c (a + k)) := by
      intro a k h2 hk
      have h := (hm a k h2 hk).2
      refine ⟨fun he => h ⟨0, by omega, fun _ => 0, fun i hi => by omega, Nat.zero_le _, rfl, ?_,
        fun i hi => by omega⟩, fun he => h ⟨1, by omega, fun i => i * k, fun i hi => ?_, by simp,
          by simp, by simp, fun i hi => ?_⟩⟩
      · simpa [cycleArc] using he
      · obtain rfl : i = 0 := by omega
        simp only [zero_mul, zero_add, one_mul]
        omega
      · obtain rfl : i = 0 := by omega
        simpa [cycleArc] using he
    have hcases : ∀ a b : ZMod N, b = a ∨ b = a + 1 ∨ a = b + 1 ∨
        ∃ k : ℕ, 2 ≤ k ∧ k + 2 ≤ N ∧ b = a + k := by
      intro a b
      obtain ⟨k, hk, rfl⟩ := zmod_exists_add (by omega) a b
      by_cases h0 : k = 0
      · left; simp [h0]
      by_cases h1 : k = 1
      · right; left; simp [h1]
      by_cases h2 : k + 1 = N
      · right; right; left
        have : ((k + 1 : ℕ) : ZMod N) = 0 := by rw [h2, ZMod.natCast_self]
        push_cast at this
        rw [add_assoc, this, add_zero]
      · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, by omega, rfl⟩))
    refine ⟨h4, fun a b hab => ?_, fun a b => ⟨fun h => ?_, ?_⟩⟩
    · rcases hcases a b with h | rfl | rfl | ⟨k, h2, hk, rfl⟩
      · exact h.symm
      · exact absurd hab (hc.2 a).ne
      · exact absurd hab.symm (hc.2 b).ne
      · exact absurd hab (hns a k h2 hk).1
    · rcases hcases a b with rfl | h' | h' | ⟨k, h2, hk, rfl⟩
      · exact absurd h (G.irrefl)
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd h (hns a k h2 hk).2
    · rintro (rfl | rfl)
      · exact hc.2 a
      · exact (hc.2 b).symm
  · rintro ⟨h4, hinj, hadj⟩
    have hc : IsClosedPath G c := ⟨by omega, fun a => (hadj _ _).2 (Or.inl rfl)⟩
    refine ⟨h4, hc, fun a k h2 hk => ⟨fun n _ => ?_, ?_⟩⟩
    · have := hc.2 (a + n)
      simpa [cycleArc, add_assoc] using this
    · rintro ⟨L, hL, s, hs, hsL, h0, hk', hp⟩
      have hcast : ∀ i j : ℕ, i < N → j < N → c (a + i) = c (a + j) → i = j := by
        intro i j hi hj h
        have h1 := (ZMod.natCast_eq_natCast_iff' i j N).1 (add_left_cancel (hinj h))
        rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
      have hle : ∀ d i, i + d = L → s i + d ≤ s L := by
        intro d
        induction d with
        | zero => rintro i rfl; simp
        | succ d ih =>
          intro i hi
          have h1 := ih (i + 1) (by omega)
          have h2 := hs i (by omega)
          omega
      have hform : ∀ i ≤ L, s i = i := by
        intro i
        induction i with
        | zero =>
          intro _
          have := hle L 0 (by omega)
          exact hcast _ _ (by omega) (by omega) h0
        | succ i ih =>
          intro hi
          have hsi := ih (by omega)
          have h3 := hs i (by omega)
          have h4' := hle (L - (i + 1)) (i + 1) (by omega)
          have h5 := (hadj _ _).1 (hp i (by omega))
          rw [hsi] at h5 h3
          rcases h5 with h5 | h5
          · refine hcast _ _ (by omega) (by omega) (congrArg c ?_)
            rw [h5]; push_cast; ring
          · exfalso
            have h6 : ((s (i + 1) + 1 - i : ℕ) : ZMod N) = 0 := by
              rw [Nat.cast_sub (by omega)]
              have := add_left_cancel (h5.trans (add_assoc _ _ _))
              push_cast
              rw [this]; ring
            exact zmod_cast_ne_zero (by omega) (by omega) h6
      have h6 := hform L le_rfl
      have := hcast _ _ (by omega) (by omega) hk'
      omega

/-- Minimal cycles with the same set of vertices are the same up to rotation and reversal, and
conversely. -/
theorem sameCycle_iff_range {G : SimpleGraph V} {N N' : ℕ} {c : ZMod N → V} {c' : ZMod N' → V}
    (hc : MinimalCycle G c) (hc' : MinimalCycle G c') :
    SameCycle c c' ↔ Set.range c = Set.range c' := by
  obtain ⟨h4, hinj, hadj⟩ := minimalCycle_iff_chordless.1 hc
  obtain ⟨h4', hinj', hadj'⟩ := minimalCycle_iff_chordless.1 hc'
  have : NeZero N := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  constructor
  · rintro ⟨rfl, s, h | h⟩
    · ext x
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨k, -, rfl⟩ := zmod_exists_add (by omega) s a
        exact ⟨k, h k⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨k, -, rfl⟩ := zmod_exists_add (by omega) 0 a
        exact ⟨s + k, by rw [zero_add, h k]⟩
    · ext x
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨k, -, hk⟩ := zmod_exists_add (by omega) a s
        exact ⟨k, by rw [h k, hk]; congr 1; ring⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨k, -, rfl⟩ := zmod_exists_add (by omega) 0 a
        exact ⟨s - k, by rw [zero_add, h k]⟩
  · intro hr
    have hN : N = N' := by
      have h1 := Set.ncard_image_of_injective Set.univ hinj
      have h2 := Set.ncard_image_of_injective Set.univ hinj'
      rw [Set.image_univ, Set.ncard_univ, Nat.card_zmod] at h1 h2
      rw [← h1, ← h2, hr]
    subst hN
    refine ⟨rfl, ?_⟩
    have hex : ∀ t : ZMod N, ∃ a, c a = c' t := fun t => by
      have : c' t ∈ Set.range c := hr ▸ Set.mem_range_self t
      exact this
    choose σ hσ using hex
    have hσinj : Function.Injective σ := fun a b h => hinj' (by rw [← hσ, ← hσ, h])
    have hstep : ∀ t, σ (t + 1) = σ t + 1 ∨ σ t = σ (t + 1) + 1 := fun t =>
      (hadj _ _).1 (by rw [hσ, hσ]; exact (hadj' _ _).2 (Or.inl rfl))
    have h2 : (2 : ZMod N) ≠ 0 := by
      have := zmod_cast_ne_zero (N := N) (k := 2) two_pos (by omega)
      simpa using this
    have hno : ∀ t, σ (t + 1 + 1) ≠ σ t := by
      intro t h
      have := hσinj h
      apply h2
      have h3 : t + 2 = t + 0 := by
        rw [add_zero, ← one_add_one_eq_two, ← add_assoc, this]
      exact add_left_cancel h3
    refine ⟨σ 0, (hstep 0).imp (fun h => ?_) fun h => ?_⟩
    · have : ∀ t : ℕ, σ t = σ 0 + t ∧ σ (t + 1) = σ 0 + t + 1 := by
        intro t
        induction t with
        | zero => simpa using h
        | succ t ih =>
          push_cast
          refine ⟨by rw [ih.2]; ring, ?_⟩
          rcases hstep (t + 1) with h' | h'
          · rw [h', ih.2]; ring
          · exact absurd (by rw [ih.1]; exact add_right_cancel (h'.symm.trans ih.2)) (hno t)
      intro t
      rw [← hσ, (this t).1]
    · have : ∀ t : ℕ, σ t = σ 0 - t ∧ σ (t + 1) = σ 0 - t - 1 := by
        intro t
        induction t with
        | zero =>
          refine ⟨by simp, ?_⟩
          simp only [Nat.cast_zero, sub_zero]
          exact eq_sub_of_add_eq h.symm
        | succ t ih =>
          push_cast
          refine ⟨by rw [ih.2]; ring, ?_⟩
          rcases hstep (t + 1) with h' | h'
          · exact absurd (by rw [h', ih.2, ih.1]; ring) (hno t)
          · rw [ih.2] at h'
            rw [eq_sub_of_add_eq h'.symm]; ring
      intro t
      rw [← hσ, (this t).1]

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stable matchings as orientations, and flows on minimal cycles

Chambers and Echenique, *Revealed Preference Theory*, §10.4, pp. 155-156: the necessity half of
Theorem 10.9 and the intuition given for it.

The rows and columns (types of men and women) are the elements of `M ⊕ W`; a nonzero entry `(m, w)`
has the two ends `m` and `w`. In a stable matching every nonzero entry `(m, w)` is the worst one
in its row for `m`, or the worst one in its column for `w`; otherwise `(m, w)` blocks. Hence a
matching is stable-rationalizable iff one can choose an end of every nonzero entry so that no end
is chosen twice (`stableRationalizable_iff_orientation`). On a minimal cycle such a choice is a
"flow" in one of the two directions, and it spreads along paths away from the cycle, so that two
connected minimal cycles have the same vertices.
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} {X : M → W → ℕ}

/-- The row and the column of a nonzero entry are its ends. -/
def IsEnd (p : MatchVertex X) (v : M ⊕ W) : Prop := v = Sum.inl p.1.1 ∨ v = Sum.inr p.1.2

/-- A choice of one end for every nonzero entry, no end being chosen twice. -/
def IsOrientation (X : M → W → ℕ) (φ : MatchVertex X → M ⊕ W) : Prop :=
  Function.Injective φ ∧ ∀ p, IsEnd p (φ p)

/-- An entry has only two ends. -/
theorem IsEnd.eq_or_eq {p : MatchVertex X} {u v w : M ⊕ W} (hu : IsEnd p u) (hv : IsEnd p v)
    (huv : u ≠ v) (hw : IsEnd p w) : w = u ∨ w = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- Two entries with the same two ends are equal. -/
theorem IsEnd.eq_of_two {p q : MatchVertex X} {u v : M ⊕ W} (huv : u ≠ v) (hu : IsEnd p u)
    (hv : IsEnd p v) (hu' : IsEnd q u) (hv' : IsEnd q v) : p = q := by
  apply Subtype.ext
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hu' with h | h <;>
    rcases hv' with h' | h' <;> simp_all [Prod.ext_iff]

/-- The two ends of an entry are on different sides of the market. -/
theorem IsEnd.isLeft_ne {p : MatchVertex X} {u v : M ⊕ W} (hu : IsEnd p u) (hv : IsEnd p v)
    (huv : u ≠ v) : v.isLeft = !u.isLeft := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

/-- Edges of the graph of a matching join different entries with a common end. -/
theorem matchGraph_adj_iff {p q : MatchVertex X} :
    (matchGraph X).Adj p q ↔ p ≠ q ∧ ∃ v, IsEnd p v ∧ IsEnd q v := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨Sum.inl p.1.1, Or.inl rfl, Or.inl (congrArg _ h)⟩
    · exact ⟨Sum.inr p.1.2, Or.inr rfl, Or.inr (congrArg _ h)⟩
  · rintro ⟨v, rfl | rfl, h | h⟩
    · exact Or.inl (Sum.inl_injective h)
    · simp at h
    · simp at h
    · exact Or.inr (Sum.inr_injective h)

/-- An injection into a linear order gives a linear order in the sense of the book; its strict part
is the strict comparison. -/
theorem isStrictPreference_of_injective {Y L : Type*} [LinearOrder L] {f : Y → L}
    (hf : Function.Injective f) : IsStrictPreference (fun x y => f y ≤ f x) :=
  ⟨fun x y => le_total (f y) (f x), fun _ _ _ h1 h2 => h2.trans h1,
    fun _ _ hne h1 h2 => hne (hf (le_antisymm h2 h1))⟩

/-- For a linear order, not `x R y` means that `y` is strictly better. -/
theorem strictPart_of_not {Y : Type*} {R : Y → Y → Prop} (hR : IsStrictPreference R) {x y : Y}
    (h : ¬ R x y) : StrictPart R y x := ⟨(hR.complete x y).resolve_left h, h⟩

/-- In a stable matching every nonzero entry is the worst of its row or the worst of its column. -/
theorem IsStableMatching.worst {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {m : M} {w : W} :
    (∀ w', 0 < X m w' → RM m w' w) ∨ ∀ m', 0 < X m' w → RW w m' m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨w', hw', h1⟩, m', hm', h2⟩ := hcon
  exact hs m w ⟨m', w', strictPart_of_not (hP.2 w) h2, strictPart_of_not (hP.1 m) h1, hw', hm'⟩

/-- A stable-rationalizable matching has an orientation: every entry is assigned to its row if it is
the worst of the row, and to its column otherwise. -/
theorem StableRationalizable.exists_orientation (h : StableRationalizable X) :
    ∃ φ, IsOrientation X φ := by
  classical
  obtain ⟨RM, RW, hP, hs⟩ := h
  refine ⟨fun p => if ∀ w', 0 < X p.1.1 w' → RM p.1.1 w' p.1.2 then Sum.inl p.1.1
    else Sum.inr p.1.2, ?_, fun p => ?_⟩
  · rintro ⟨⟨m, w⟩, hp⟩ ⟨⟨m', w'⟩, hq⟩ hpq
    simp only at hpq hp hq
    split_ifs at hpq with h1 h2 h2
    · obtain rfl := Sum.inl_injective hpq
      by_contra hne
      have hw : w ≠ w' := fun h => hne (by subst h; rfl)
      exact (hP.1 m).antisymm _ _ hw (h2 _ hp) (h1 _ hq)
    · obtain rfl := Sum.inr_injective hpq
      by_contra hne
      have hm : m ≠ m' := fun h => hne (by subst h; rfl)
      exact (hP.2 w).antisymm _ _ hm ((hs.worst hP).resolve_left h2 _ hp)
        ((hs.worst hP).resolve_left h1 _ hq)
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

open Classical in
/-- The rank of the woman `w` for the man `m` in the profile built from `φ`: women that are not
partners come last, just before them the partner in the entry assigned to `m`. -/
noncomputable def rowRank (φ : MatchVertex X → M ⊕ W) (m : M) (w : W) : ℕ :=
  if h : 0 < X m w then (if φ ⟨(m, w), h⟩ = Sum.inl m then 1 else 2) else 0

open Classical in
/-- The rank of the man `m` for the woman `w` in the profile built from `φ`. -/
noncomputable def colRank (φ : MatchVertex X → M ⊕ W) (w : W) (m : M) : ℕ :=
  if h : 0 < X m w then (if φ ⟨(m, w), h⟩ = Sum.inr w then 1 else 2) else 0

/-- The preference of type `y` with ranks `r` and ties broken by an enumeration `e`. -/
def rankPref {Y : Type*} (r : Y → ℕ) (e : Y → ℕ) (x y : Y) : Prop :=
  toLex (r y, e y) ≤ toLex (r x, e x)

/-- Preferences built from ranks are linear orders. -/
theorem rankPref_isStrictPreference {Y : Type*} (r : Y → ℕ) {e : Y → ℕ}
    (he : Function.Injective e) : IsStrictPreference (rankPref r e) :=
  isStrictPreference_of_injective (f := fun y => toLex (r y, e y)) fun _ _ h =>
    he (Prod.ext_iff.1 (toLex_inj.1 h)).2

/-- A strictly better alternative has a rank that is not smaller, and is different. -/
theorem rankPref_strict {Y : Type*} {r e : Y → ℕ} {x y : Y} (h : StrictPart (rankPref r e) x y) :
    r y ≤ r x ∧ x ≠ y := by
  refine ⟨?_, fun hxy => h.2 (hxy ▸ h.1)⟩
  have h1 := h.1
  unfold rankPref at h1
  rw [Prod.Lex.toLex_le_toLex] at h1
  rcases h1 with h1 | h1
  · exact h1.le
  · exact h1.1.le

/-- An alternative of a higher rank is strictly better. -/
theorem rankPref_of_lt {Y : Type*} {r e : Y → ℕ} {x y : Y} (h : r y < r x) :
    StrictPart (rankPref r e) x y := by
  unfold StrictPart rankPref
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  refine ⟨Or.inl h, ?_⟩
  simp only
  omega

/-- The profile built from an orientation makes the matching stable. -/
theorem IsOrientation.isStable {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) (eW : W → ℕ)
    (eM : M → ℕ) : IsStableMatching (fun m => rankPref (rowRank φ m) eW)
      (fun w => rankPref (colRank φ w) eM) X := by
  rintro m w ⟨m', w', h1, h2, hw', hm'⟩
  obtain ⟨h1, hm⟩ := rankPref_strict h1
  obtain ⟨h2, hw⟩ := rankPref_strict h2
  have hp : 0 < X m w := by
    by_contra h0
    simp only [rowRank, h0, hw', ↓reduceDIte] at h2
    split_ifs at h2 <;> omega
  rcases hφ.2 ⟨(m, w), hp⟩ with h | h
  · simp only at h
    simp only [rowRank, hp, hw', h, ↓reduceDIte, ↓reduceIte] at h2
    split_ifs at h2 with h3
    · have := congrArg (fun q => q.1.2) (hφ.1 (h.trans h3.symm))
      exact hw this
    · omega
  · simp only at h
    simp only [colRank, hp, hm', h, ↓reduceDIte, ↓reduceIte] at h1
    split_ifs at h1 with h3
    · have := congrArg (fun q => q.1.1) (hφ.1 (h.trans h3.symm))
      exact hm this
    · omega

/-- A matching is stable-rationalizable iff one can choose an end (row or column) of every nonzero
entry so that no end is chosen twice. -/
theorem stableRationalizable_iff_orientation [Countable M] [Countable W] :
    StableRationalizable X ↔ ∃ φ, IsOrientation X φ := by
  refine ⟨fun h => h.exists_orientation, ?_⟩
  rintro ⟨φ, hφ⟩
  obtain ⟨eM, heM⟩ := exists_injective_nat M
  obtain ⟨eW, heW⟩ := exists_injective_nat W
  exact ⟨_, _, ⟨fun m => rankPref_isStrictPreference _ heW,
    fun w => rankPref_isStrictPreference _ heM⟩, hφ.isStable eW eM⟩

/-- Consecutive entries of a minimal cycle have a common end, and these ends change along the
cycle: a minimal cycle alternates between rows and columns. -/
theorem MinimalCycle.exists_nodes {N : ℕ} {c : ZMod N → MatchVertex X}
    (hc : MinimalCycle (matchGraph X) c) :
    ∃ n : ZMod N → M ⊕ W, (∀ a, IsEnd (c a) (n a)) ∧ (∀ a, IsEnd (c (a + 1)) (n a)) ∧
      ∀ a, n a ≠ n (a + 1) := by
  obtain ⟨h4, hinj, hadj⟩ := minimalCycle_iff_chordless.1 hc
  have hex : ∀ a, ∃ v, IsEnd (c a) v ∧ IsEnd (c (a + 1)) v := fun a =>
    (matchGraph_adj_iff.1 (hc.2.1.2 a)).2
  choose n h1 h2 using hex
  refine ⟨n, h1, h2, fun a ha => ?_⟩
  have h2' : ((2 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
  have h3' : ((3 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
  have h1' : ((1 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
  have hne : c a ≠ c (a + 1 + 1) := fun h => by
    apply h2'
    have := hinj h
    rw [add_assoc, left_eq_add] at this
    rw [← this]; norm_num
  have := (hadj _ _).1 (matchGraph_adj_iff.2 ⟨hne, n a, h1 a, by rw [ha]; exact h2 _⟩)
  rcases this with h | h
  · apply h1'
    rw [Nat.cast_one]
    exact add_eq_left.1 h
  · apply h3'
    have h5 : a + ((3 : ℕ) : ZMod N) = a := by
      conv_rhs => rw [h]
      push_cast; ring
    exact add_eq_left.1 h5

/-- **"A cycle must be oriented as a flow"** (p. 155), in terms of ends: an orientation assigns to
every entry of a minimal cycle the end that it shares with the next entry, or to every entry the
end that it shares with the previous one. -/
theorem claim_10_4_flow_ends {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) {n : ZMod N → M ⊕ W}
    (h1 : ∀ a, IsEnd (c a) (n a)) (h2 : ∀ a, IsEnd (c (a + 1)) (n a))
    (h3 : ∀ a, n a ≠ n (a + 1)) : (∀ a, φ (c a) = n a) ∨ ∀ a, φ (c (a + 1)) = n a := by
  have hN : 0 < N := hc.2.1.1
  by_cases h : ∃ a, φ (c a) = n a
  · left
    obtain ⟨a, ha⟩ := h
    have : ∀ k : ℕ, φ (c (a + k)) = n (a + k) := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have hk : a + ((k + 1 : ℕ) : ZMod N) = a + k + 1 := by push_cast; ring
        rw [hk]
        refine ((h2 (a + k)).eq_or_eq (h1 _) (h3 _) (hφ.2 _)).resolve_left fun h => ?_
        exact (hc.2.1.2 (a + k)).ne (hφ.1 (ih.trans h.symm))
    intro b
    obtain ⟨k, -, rfl⟩ := zmod_exists_add hN a b
    exact this k
  · right
    push Not at h
    intro a
    exact ((h2 a).eq_or_eq (h1 _) (h3 _) (hφ.2 _)).resolve_right (h _)

/-- After a reversal if necessary, a minimal cycle flows in the direction of increasing positions.
-/
theorem MinimalCycle.exists_flow {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) :
    ∃ (d : ZMod N → MatchVertex X) (n : ZMod N → M ⊕ W), Set.range d = Set.range c ∧
      (∀ a, φ (d a) = n a) ∧ (∀ a, IsEnd (d (a + 1)) (n a)) ∧ ∀ a, n a ≠ n (a + 1) := by
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_nodes
  rcases claim_10_4_flow_ends hφ hc h1 h2 h3 with h | h
  · exact ⟨c, n, rfl, h, h2, h3⟩
  · refine ⟨fun a => c (-a), fun a => n (-a - 1), ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · exact (Equiv.neg (ZMod N)).surjective.range_comp c
    · have := h (-a - 1)
      rwa [sub_add_cancel] at this
    · have := h1 (-a - 1)
      change IsEnd (c (-(a + 1))) (n (-a - 1))
      rwa [show -a - 1 = -(a + 1) by ring] at this ⊢
    · have := h3 (-(a + 1) - 1)
      rw [sub_add_cancel, show -(a + 1) = -a - 1 by ring] at this
      change n (-a - 1) ≠ n (-(a + 1) - 1)
      rw [show -(a + 1) = -a - 1 by ring]
      exact this.symm

/-- `v` is entered from `u`: an entry with end `u` is assigned to `v`. -/
def FlowStep (φ : MatchVertex X → M ⊕ W) (u v : M ⊕ W) : Prop := ∃ p, φ p = v ∧ IsEnd p u

/-- The ends reached by the flow from the ends `n a` of a cycle. -/
def FlowReached (φ : MatchVertex X → M ⊕ W) {N : ℕ} (n : ZMod N → M ⊕ W) (v : M ⊕ W) : Prop :=
  ∃ a, Relation.ReflTransGen (FlowStep φ) (n a) v

/-- The flow out of a minimal cycle reaches, with one end of an entry, the other end too: it
spreads over the whole connected component. -/
theorem flowReached_closed {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N : ℕ}
    {d : ZMod N → MatchVertex X} {n : ZMod N → M ⊕ W} (h1 : ∀ a, φ (d a) = n a)
    (h2 : ∀ a, IsEnd (d (a + 1)) (n a)) (h3 : ∀ a, n a ≠ n (a + 1)) {p : MatchVertex X}
    {v w : M ⊕ W} (hv : FlowReached φ n v) (hpv : IsEnd p v) (hpw : IsEnd p w) :
    FlowReached φ n w := by
  by_cases hvw : v = w
  · exact hvw ▸ hv
  obtain ⟨a, ha⟩ := hv
  rcases hpv.eq_or_eq hpw hvw (hφ.2 p) with h | h
  · have key : ∀ v, Relation.ReflTransGen (FlowStep φ) (n a) v → ∀ p w, φ p = v → IsEnd p w →
        FlowReached φ n w := by
      intro v hv
      induction hv with
      | refl =>
        intro p w hp hw
        obtain rfl : p = d a := hφ.1 (hp.trans (h1 a).symm)
        have h4 := h2 (a - 1)
        have h5 := h3 (a - 1)
        rw [sub_add_cancel] at h4 h5
        rcases h4.eq_or_eq (hp ▸ hφ.2 (d a)) h5 hw with rfl | rfl
        · exact ⟨_, Relation.ReflTransGen.refl⟩
        · exact ⟨_, Relation.ReflTransGen.refl⟩
      | @tail b v hb hbv ih =>
        intro p w hp hw
        obtain ⟨q, hq, hqb⟩ := hbv
        obtain rfl : p = q := hφ.1 (hp.trans hq.symm)
        by_cases hbv' : b = v
        · exact ih p w (hp.trans hbv'.symm) hw
        · rcases hqb.eq_or_eq (hp ▸ hφ.2 p) hbv' hw with rfl | rfl
          · exact ⟨a, hb⟩
          · exact ⟨a, hb.tail ⟨p, hp, hqb⟩⟩
    exact key v ha p w h hpw
  · exact ⟨a, ha.tail ⟨p, h, hpv⟩⟩

/-- If the flow from one minimal cycle reaches another one, the two have a common end. -/
theorem exists_common_end {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N N' : ℕ}
    {n : ZMod N → M ⊕ W} {d' : ZMod N' → MatchVertex X} {n' : ZMod N' → M ⊕ W}
    (h1 : ∀ a, φ (d' a) = n' a) (h2 : ∀ a, IsEnd (d' (a + 1)) (n' a))
    (h3 : ∀ a, n' a ≠ n' (a + 1)) {b : ZMod N'} (hv : FlowReached φ n (n' b)) :
    ∃ a b, n a = n' b := by
  obtain ⟨a, ha⟩ := hv
  have key : ∀ v, Relation.ReflTransGen (FlowStep φ) (n a) v → ∀ b, v = n' b →
      ∃ a b, n a = n' b := by
    intro v hv
    induction hv with
    | refl => exact fun b hb => ⟨a, b, hb⟩
    | @tail u v _ huv ih =>
      rintro b rfl
      obtain ⟨q, hq, hqu⟩ := huv
      obtain rfl : q = d' b := hφ.1 (hq.trans (h1 b).symm)
      have h4 := h2 (b - 1)
      have h5 := h3 (b - 1)
      rw [sub_add_cancel] at h4 h5
      rcases h4.eq_or_eq (hq ▸ hφ.2 (d' b)) h5 hqu with h | h
      · exact ih _ h
      · exact ih _ h
  exact key _ ha b rfl

/-- Two flows with a common end run through the same entries. -/
theorem range_subset_of_common_end {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ)
    {N N' : ℕ} (hN : 0 < N) {d : ZMod N → MatchVertex X} {n : ZMod N → M ⊕ W}
    {d' : ZMod N' → MatchVertex X} {n' : ZMod N' → M ⊕ W} (h1 : ∀ a, φ (d a) = n a)
    (h2 : ∀ a, IsEnd (d (a + 1)) (n a)) (h3 : ∀ a, n a ≠ n (a + 1))
    (h1' : ∀ a, φ (d' a) = n' a) (h2' : ∀ a, IsEnd (d' (a + 1)) (n' a))
    (h3' : ∀ a, n' a ≠ n' (a + 1)) {a : ZMod N} {b : ZMod N'} (hab : n a = n' b) :
    Set.range d ⊆ Set.range d' := by
  have key : ∀ k : ℕ, n (a - k) = n' (b - k) := by
    intro k
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      have hd : d (a - k) = d' (b - k) := hφ.1 (by rw [h1, h1', ih])
      have h4 := h2 (a - k - 1)
      have h5 := h3 (a - k - 1)
      have h4' := h2' (b - k - 1)
      have h5' := h3' (b - k - 1)
      rw [sub_add_cancel] at h4 h5 h4' h5'
      rw [← hd] at h4'
      rw [← ih] at h5'
      push_cast
      rw [← sub_sub, ← sub_sub]
      exact ((h4.eq_or_eq (h1 (a - k) ▸ hφ.2 _) h5 h4').resolve_right h5').symm
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, -, hk⟩ := zmod_exists_add hN x a
  refine ⟨b - k, hφ.1 ?_⟩
  rw [h1, h1', ← key k, hk]
  congr 1
  ring

/-- **Theorem 10.9, necessity**: under an orientation, two connected minimal cycles have the same
vertices. -/
theorem IsOrientation.range_eq {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) {N N' : ℕ}
    {c : ZMod N → MatchVertex X} {c' : ZMod N' → MatchVertex X}
    (hc : MinimalCycle (matchGraph X) c) (hc' : MinimalCycle (matchGraph X) c')
    (hcon : CyclesConnected (matchGraph X) c c') : Set.range c = Set.range c' := by
  obtain ⟨d, n, hr, h1, h2, h3⟩ := hc.exists_flow hφ
  obtain ⟨d', n', hr', h1', h2', h3'⟩ := hc'.exists_flow hφ
  obtain ⟨a, b, v, L, hv, h0, hL⟩ := hcon
  have hstart : ∀ w, IsEnd (v 0) w → FlowReached φ n w := by
    intro w hw
    obtain ⟨x, hx⟩ : v 0 ∈ Set.range d := by rw [hr, h0]; exact Set.mem_range_self a
    refine flowReached_closed hφ h1 h2 h3 (v := n x) ⟨x, Relation.ReflTransGen.refl⟩ ?_ hw
    rw [← hx, ← h1 x]
    exact hφ.2 _
  have hall : ∀ k ≤ L, ∀ w, IsEnd (v k) w → FlowReached φ n w := by
    intro k
    induction k with
    | zero => exact fun _ => hstart
    | succ k ih =>
      intro hk w hw
      obtain ⟨-, u, hu, hu'⟩ := matchGraph_adj_iff.1 (hv k (by omega))
      exact flowReached_closed hφ h1 h2 h3 (ih (by omega) u hu) hu' hw
  obtain ⟨y, hy⟩ : v L ∈ Set.range d' := by rw [hr', hL]; exact Set.mem_range_self b
  have hend := hall L le_rfl (n' y) (by rw [← hy, ← h1' y]; exact hφ.2 _)
  obtain ⟨x, y, hxy⟩ := exists_common_end hφ h1' h2' h3' hend
  rw [← hr, ← hr']
  exact Set.Subset.antisymm
    (range_subset_of_common_end hφ hc.2.1.1 h1 h2 h3 h1' h2' h3' hxy)
    (range_subset_of_common_end hφ hc'.2.1.1 h1' h2' h3' h1 h2 h3 hxy.symm)

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 10.9: which aggregate matchings are stable-rationalizable

Chambers and Echenique, *Revealed Preference Theory*, §10.4, p. 155: a matching is
stable-rationalizable iff its graph does not contain two connected distinct minimal cycles
(Echenique, Lee, Shum and Yenmez). The book omits the proof; the one here is complete.

*Necessity* is in `MatchingOrientation`. *Sufficiency*: by Hall's theorem an orientation exists
unless some set of nonzero entries has more elements than it has ends. A smallest such set is
connected and stays, after removing one entry of a minimal cycle in it, a set with at least as many
elements as ends; such a set contains a minimal cycle, which is different from the first.

With the printed definition of a minimal cycle the theorem is false
(`theorem_10_9_printed_false`, `theorem_10_9_printed_false_unoriented`).
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} {X : M → W → ℕ}

open Classical in
/-- The two ends of an entry as a finite set. -/
noncomputable def endSet (p : MatchVertex X) : Finset (M ⊕ W) := {Sum.inl p.1.1, Sum.inr p.1.2}

theorem mem_endSet {p : MatchVertex X} {v : M ⊕ W} : v ∈ endSet p ↔ IsEnd p v := by
  simp [endSet, IsEnd]

open Classical in
/-- The rows and columns met by a set of entries. -/
noncomputable def endsOf (T : Finset (MatchVertex X)) : Finset (M ⊕ W) := T.biUnion endSet

theorem mem_endsOf {T : Finset (MatchVertex X)} {v : M ⊕ W} :
    v ∈ endsOf T ↔ ∃ p ∈ T, IsEnd p v := by
  simp [endsOf, mem_endSet]

/-- **Construction of minimal cycles**: an infinite walk that alternates between rows and columns
and never stays at an entry contains a minimal cycle, if there are finitely many types. -/
theorem exists_minimalCycle_of_walk [Finite M] [Finite W] (p : ℕ → MatchVertex X)
    (v : ℕ → M ⊕ W) (h1 : ∀ t, IsEnd (p t) (v t)) (h2 : ∀ t, IsEnd (p (t + 1)) (v t))
    (h3 : ∀ t, v t ≠ v (t + 1)) (h4 : ∀ t, p t ≠ p (t + 1)) :
    ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c ∧
      ∀ a, ∃ t, c a = p t := by
  classical
  have hrep : ∃ L, 0 < L ∧ ∃ i, v i = v (i + L) := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨j - i, by omega, i, by rw [h]; congr 1; omega⟩
    · exact ⟨i - j, by omega, j, by rw [← h]; congr 1; omega⟩
  obtain ⟨hL0, i, hi⟩ := Nat.find_spec hrep
  have hmin := fun K (hK : K < Nat.find hrep) => Nat.find_min hrep hK
  set L := Nat.find hrep with hLdef
  clear_value L
  have hdist : ∀ s K, 0 < K → K < L → v s ≠ v (s + K) := fun s K h0 hK h =>
    hmin K hK ⟨h0, s, h⟩
  have hside : ∀ s K, (v (s + K)).isLeft = ((v s).isLeft ^^ decide (K % 2 = 1)) := by
    intro s K
    induction K with
    | zero => simp
    | succ K ih =>
      have := IsEnd.isLeft_ne (h2 (s + K)) (h1 (s + K + 1)) (h3 (s + K))
      rw [← add_assoc, this, ih]
      rcases Nat.mod_two_eq_zero_or_one K with hK | hK
      · have : (K + 1) % 2 = 1 := by omega
        simp [hK, this]
      · have : (K + 1) % 2 = 0 := by omega
        simp [hK, this]
  have heven : L % 2 = 0 := by
    have := hside i L
    rw [← hi] at this
    by_contra hodd
    have hodd' : L % 2 = 1 := by omega
    cases h : (v i).isLeft <;> simp [hodd', h] at this
  have hL2 : L ≠ 2 := by
    rintro rfl
    refine h4 (i + 1) (IsEnd.eq_of_two (h3 i) (h2 i) (h1 (i + 1)) ?_ (h2 (i + 1)))
    rw [hi]
    exact h1 (i + 2)
  have hL4 : 4 ≤ L := by omega
  have hNZ : NeZero L := ⟨by omega⟩
  let m : ZMod L → M ⊕ W := fun a => v (i + a.val)
  let c : ZMod L → MatchVertex X := fun a => p (i + a.val + 1)
  have hmsucc : ∀ a : ZMod L, m (a + 1) = v (i + a.val + 1) := by
    intro a
    rcases Nat.lt_or_ge (a.val + 1) L with h | h
    · simp only [m]
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_one'' (by omega)]; exact h),
        ZMod.val_one'' (by omega), add_assoc]
    · have hv : a.val + 1 = L := le_antisymm (ZMod.val_lt a) h
      have h0 : a + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, hv, ZMod.natCast_self]
      simp only [m]
      rw [h0, ZMod.val_zero, add_zero, add_assoc, hv, hi]
  have hc1 : ∀ a, IsEnd (c a) (m a) := fun a => h2 _
  have hc2 : ∀ a, IsEnd (c a) (m (a + 1)) := fun a => by rw [hmsucc]; exact h1 _
  have hminj : Function.Injective m := by
    intro a b hab
    by_contra hne
    have hvne : a.val ≠ b.val := fun h => hne (ZMod.val_injective L h)
    rcases Nat.lt_or_gt_of_ne hvne with h | h
    · refine hdist (i + a.val) (b.val - a.val) (by omega) (by have := ZMod.val_lt b; omega) ?_
      rw [show i + a.val + (b.val - a.val) = i + b.val by omega]
      exact hab
    · refine hdist (i + b.val) (a.val - b.val) (by omega) (by have := ZMod.val_lt a; omega) ?_
      rw [show i + b.val + (a.val - b.val) = i + a.val by omega]
      exact hab.symm
  have h1' : (1 : ZMod L) ≠ 0 := by
    simpa using zmod_cast_ne_zero (N := L) (k := 1) one_pos (by omega)
  have h2' : (1 : ZMod L) + 1 ≠ 0 := by
    simpa [one_add_one_eq_two] using zmod_cast_ne_zero (N := L) (k := 2) two_pos (by omega)
  have hmne : ∀ a, m a ≠ m (a + 1) := fun a h => h1' (left_eq_add.1 (hminj h))
  have hshare : ∀ a b u, IsEnd (c a) u → IsEnd (c b) u → b = a ∨ b = a + 1 ∨ a = b + 1 := by
    intro a b u ha hb
    rcases (hc1 a).eq_or_eq (hc2 a) (hmne a) ha with rfl | rfl <;>
      rcases (hc1 b).eq_or_eq (hc2 b) (hmne b) hb with h | h
    · exact Or.inl (hminj h).symm
    · exact Or.inr (Or.inr (hminj h))
    · exact Or.inr (Or.inl (hminj h).symm)
    · exact Or.inl (add_right_cancel (hminj h)).symm
  have hcinj : Function.Injective c := by
    intro a b hab
    have ha := (hc1 b).eq_or_eq (hc2 b) (hmne b) (hab ▸ hc1 a)
    have hb := (hc1 b).eq_or_eq (hc2 b) (hmne b) (hab ▸ hc2 a)
    rcases ha with h | h
    · exact hminj h
    · rcases hb with h' | h'
      · exfalso
        have e1 := hminj h
        have e2 := hminj h'
        rw [e1, add_assoc] at e2
        exact h2' (add_eq_left.1 e2)
      · exact add_right_cancel (hminj h')
  refine ⟨L, c, minimalCycle_iff_chordless.2 ⟨hL4, hcinj, fun a b => ?_⟩, fun a => ⟨_, rfl⟩⟩
  rw [matchGraph_adj_iff]
  constructor
  · rintro ⟨hne, u, ha, hb⟩
    exact (hshare a b u ha hb).resolve_left fun h => hne (h ▸ rfl)
  · rintro (rfl | rfl)
    · exact ⟨fun h => h1' (left_eq_add.1 (hcinj h)), _, hc2 a, hc1 _⟩
    · exact ⟨fun h => h1' (left_eq_add.1 (hcinj h.symm)), _, hc1 _, hc2 b⟩

/-- A nonempty set of entries without an entry that is alone in its row or its column contains a
minimal cycle. -/
theorem exists_minimalCycle_of_noLeaf [Finite M] [Finite W] {D : Set (MatchVertex X)}
    (hne : D.Nonempty) (hD : ∀ p ∈ D, ∀ v, IsEnd p v → ∃ q ∈ D, q ≠ p ∧ IsEnd q v) :
    ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c ∧ ∀ a, c a ∈ D := by
  classical
  have hother : ∀ (p : MatchVertex X) (v : M ⊕ W), ∃ w, IsEnd p w ∧ v ≠ w := by
    intro p v
    by_cases h : v = Sum.inl p.1.1
    · exact ⟨Sum.inr p.1.2, Or.inr rfl, by rw [h]; exact Sum.inl_ne_inr⟩
    · exact ⟨Sum.inl p.1.1, Or.inl rfl, h⟩
  let S := {s : MatchVertex X × (M ⊕ W) // s.1 ∈ D ∧ IsEnd s.1 s.2}
  have hstep : ∀ s : S, ∃ t : S, s.1.1 ≠ t.1.1 ∧ IsEnd t.1.1 s.1.2 ∧ s.1.2 ≠ t.1.2 := by
    rintro ⟨⟨p, v⟩, hp, hv⟩
    obtain ⟨q, hq, hqp, hqv⟩ := hD p hp v hv
    obtain ⟨w, hw, hvw⟩ := hother q v
    exact ⟨⟨(q, w), hq, hw⟩, hqp.symm, hqv, hvw⟩
  choose f hf1 hf2 hf3 using hstep
  obtain ⟨p0, hp0⟩ := hne
  let s : ℕ → S := fun t => f^[t] ⟨(p0, Sum.inl p0.1.1), hp0, Or.inl rfl⟩
  have hs : ∀ t, s (t + 1) = f (s t) := fun t => Function.iterate_succ_apply' f t _
  obtain ⟨N, c, hc, hm⟩ := exists_minimalCycle_of_walk (fun t => (s t).1.1) (fun t => (s t).1.2)
    (fun t => (s t).2.2) (fun t => by rw [hs]; exact hf2 _) (fun t => by rw [hs]; exact hf3 _)
    (fun t => by rw [hs]; exact hf1 _)
  refine ⟨N, c, hc, fun a => ?_⟩
  obtain ⟨t, ht⟩ := hm a
  rw [ht]
  exact (s t).2.1

/-- A nonempty finite set of entries that has at least as many elements as ends contains a minimal
cycle. -/
theorem exists_minimalCycle_of_card [Finite M] [Finite W] (T : Finset (MatchVertex X))
    (hne : T.Nonempty) (hcard : (endsOf T).card ≤ T.card) :
    ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c ∧ ∀ a, c a ∈ T := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hleaf : ∀ p ∈ T, ∀ v, IsEnd p v → ∃ q ∈ T, q ≠ p ∧ IsEnd q v
    · exact exists_minimalCycle_of_noLeaf (D := {p | p ∈ T}) hne hleaf
    · push Not at hleaf
      obtain ⟨p, hp, v, hv, hq⟩ := hleaf
      have hsub : endsOf (T.erase p) ⊆ (endsOf T).erase v := by
        intro u hu
        obtain ⟨q, hqT, hqu⟩ := mem_endsOf.1 hu
        have hqT' := Finset.mem_erase.1 hqT
        refine Finset.mem_erase.2 ⟨?_, mem_endsOf.2 ⟨q, hqT'.2, hqu⟩⟩
        rintro rfl
        exact hq q hqT'.2 hqT'.1 hqu
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_endsOf.2 ⟨p, hp, hv⟩)] at h1
      have h2 := Finset.card_erase_of_mem hp
      have hpos : 0 < T.card := Finset.card_pos.2 hne
      have hne' : (T.erase p).Nonempty := by
        rw [← Finset.card_pos]
        have h3 : 2 ≤ (endsOf T).card := by
          have h4 : endSet p ⊆ endsOf T := fun u hu => mem_endsOf.2 ⟨p, hp, mem_endSet.1 hu⟩
          have h5 : (endSet p).card = 2 := by
            unfold endSet
            exact Finset.card_pair Sum.inl_ne_inr
          rw [← h5]
          exact Finset.card_le_card h4
        omega
      obtain ⟨N, c, hc, hcT⟩ := ih (T.erase p).card (by omega) (T.erase p) hne' (by omega) rfl
      exact ⟨N, c, hc, fun a => Finset.mem_of_mem_erase (hcT a)⟩

/-- The two connected distinct minimal cycles of Theorem 10.9. -/
def HasTwoConnectedCycles (X : M → W → ℕ) : Prop :=
  ∃ (N N' : ℕ) (c : ZMod N → MatchVertex X) (c' : ZMod N' → MatchVertex X),
    MinimalCycle (matchGraph X) c ∧ MinimalCycle (matchGraph X) c' ∧ ¬ SameCycle c c' ∧
      CyclesConnected (matchGraph X) c c'

/-- **Theorem 10.9, sufficiency**: a set of entries with more elements than ends yields two
connected distinct minimal cycles. -/
theorem hasTwoConnectedCycles_of_card [Finite M] [Finite W] (S : Finset (MatchVertex X))
    (hS : (endsOf S).card < S.card) : HasTwoConnectedCycles X := by
  classical
  have hex : ∃ n, ∃ T : Finset (MatchVertex X), (endsOf T).card < T.card ∧ T.card = n :=
    ⟨_, S, hS, rfl⟩
  obtain ⟨T, hT, hTn⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Finset (MatchVertex X), T'.card < T.card →
      T'.card ≤ (endsOf T').card := by
    intro T' h
    by_contra hcon
    exact Nat.find_min hex (hTn ▸ h) ⟨T', not_le.1 hcon, rfl⟩
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hconn : ∀ p ∈ T, ∀ q ∈ T, (matchGraph X).Reachable p q := by
    intro p hp q hq
    by_contra hpq
    let T1 := T.filter fun r => (matchGraph X).Reachable p r
    let T2 := T.filter fun r => ¬ (matchGraph X).Reachable p r
    have hsum : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
    have h1 : 0 < T1.card :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, SimpleGraph.Reachable.refl _⟩⟩
    have h2 : 0 < T2.card := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, hpq⟩⟩
    have hdisj : Disjoint (endsOf T1) (endsOf T2) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨r, hr, hru⟩ := mem_endsOf.1 hu1
      obtain ⟨s, hs, hsu⟩ := mem_endsOf.1 hu2
      have hr' := (Finset.mem_filter.1 hr).2
      have hs' := (Finset.mem_filter.1 hs).2
      by_cases hrs : r = s
      · exact hs' (hrs ▸ hr')
      · exact hs' (hr'.trans (matchGraph_adj_iff.2 ⟨hrs, u, hru, hsu⟩).reachable)
    have hun : endsOf T1 ∪ endsOf T2 ⊆ endsOf T := by
      intro u hu
      rcases Finset.mem_union.1 hu with h | h <;> obtain ⟨r, hr, hru⟩ := mem_endsOf.1 h <;>
        exact mem_endsOf.2 ⟨r, (Finset.mem_filter.1 hr).1, hru⟩
    have h3 := Finset.card_le_card hun
    rw [Finset.card_union_of_disjoint hdisj] at h3
    have h4 := hmin T1 (by omega)
    have h5 := hmin T2 (by omega)
    omega
  obtain ⟨N, c, hc, hcT⟩ := exists_minimalCycle_of_card T hTne hT.le
  have hsub : endsOf (T.erase (c 0)) ⊆ endsOf T := by
    intro u hu
    obtain ⟨r, hr, hru⟩ := mem_endsOf.1 hu
    exact mem_endsOf.2 ⟨r, Finset.mem_of_mem_erase hr, hru⟩
  have hcard := Finset.card_erase_of_mem (hcT 0)
  have hne' : (T.erase (c 0)).Nonempty :=
    ⟨c (0 + 1), Finset.mem_erase.2 ⟨(hc.2.1.2 0).ne.symm, hcT _⟩⟩
  obtain ⟨N', c', hc', hcT'⟩ := exists_minimalCycle_of_card (T.erase (c 0)) hne' (by
    have := Finset.card_le_card hsub
    omega)
  refine ⟨N, N', c, c', hc, hc', fun hsame => ?_, 0, 0, ?_⟩
  · have hr := (sameCycle_iff_range hc hc').1 hsame
    obtain ⟨b, hb⟩ : c 0 ∈ Set.range c' := hr ▸ Set.mem_range_self 0
    exact (Finset.mem_erase.1 (hcT' b)).1 hb
  · exact (reachable_iff_path _ _ _).1 (hconn _ (hcT 0) _ (Finset.mem_of_mem_erase (hcT' 0)))

/-- **Theorem 10.9** (Chambers-Echenique, p. 155; Echenique, Lee, Shum and Yenmez): an aggregate
matching is stable-rationalizable iff its graph does not contain two connected distinct minimal
cycles. "Minimal cycle" is the repaired notion `MinimalCycle`, and cycles that differ by a rotation
or a reversal are not distinct. -/
theorem theorem_10_9 [Finite M] [Finite W] (X : M → W → ℕ) :
    StableRationalizable X ↔ ¬ HasTwoConnectedCycles X := by
  classical
  rw [stableRationalizable_iff_orientation]
  constructor
  · rintro ⟨φ, hφ⟩ ⟨N, N', c, c', hc, hc', hne, hcon⟩
    exact hne ((sameCycle_iff_range hc hc').2 (hφ.range_eq hc hc' hcon))
  · intro h
    have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (endSet : MatchVertex X → Finset (M ⊕ W))).1 fun S => by
        by_contra hcon
        refine h (hasTwoConnectedCycles_of_card S (not_le.1 fun hle => hcon (hle.trans ?_)))
        exact Finset.card_le_card fun u hu => by
          simpa [mem_endSet] using mem_endsOf.1 hu
    obtain ⟨φ, hinj, hφ⟩ := hall
    exact ⟨φ, hinj, fun p => mem_endSet.1 (hφ p)⟩

/-- The matching of the example on p. 155. -/
def exampleMatching : Fin 3 → Fin 3 → ℕ := ![![11, 9, 10], ![0, 22, 41], ![13, 91, 0]]

/-- A matching with more nonzero entries than types is not stable-rationalizable. -/
theorem not_stableRationalizable_of_card [Fintype M] [Fintype W] [Fintype (MatchVertex X)]
    (h : Fintype.card M + Fintype.card W < Fintype.card (MatchVertex X)) :
    ¬ StableRationalizable X := by
  intro hX
  obtain ⟨φ, hφ, -⟩ := hX.exists_orientation
  have := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sum] at this
  omega

/-- The matching on p. 155 is not stable-rationalizable. -/
theorem claim_10_4_example_not_rationalizable : ¬ StableRationalizable exampleMatching := by
  have : Fintype.card (MatchVertex exampleMatching) = 7 := by decide
  exact not_stableRationalizable_of_card (by rw [this]; decide)

/-- **"In fact, it has more than one cycle, and they are connected"**, p. 155. -/
theorem claim_10_4_example_two_cycles : HasTwoConnectedCycles exampleMatching := by
  by_contra h
  exact claim_10_4_example_not_rationalizable ((theorem_10_9 _).2 h)

/-- The cycle through the entries 11, 9, 91 and 13 drawn on p. 155. -/
def exampleCycle : ZMod 4 → MatchVertex exampleMatching :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(2, 0), by decide⟩]

/-- The cycle drawn on p. 155 is minimal. -/
theorem claim_10_4_example_cycle : MinimalCycle (matchGraph exampleMatching) exampleCycle := by
  rw [minimalCycle_iff_chordless]
  refine ⟨le_rfl, by decide, ?_⟩
  unfold matchGraph
  decide

/-- A matching with one type of men is stable-rationalizable. -/
theorem stableRationalizable_row : StableRationalizable (fun (_ : Fin 1) (_ : Fin 3) => 1) := by
  refine stableRationalizable_iff_orientation.2 ⟨fun p => Sum.inr p.1.2, fun p q h => ?_,
    fun p => Or.inr rfl⟩
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Sum.inr_injective h))

/-- **Theorem 10.9 is false with the printed definition of a minimal cycle**: one type of men and
three types of women, all matched, is stable-rationalizable, but `⟨a, b, a⟩` and `⟨a, c, a⟩` are
connected and distinct and satisfy the printed definition. -/
theorem theorem_10_9_printed_false :
    ¬ ∀ X : Fin 1 → Fin 3 → ℕ, StableRationalizable X ↔
      ¬ ∃ (N N' : ℕ) (c : ZMod N → MatchVertex X) (c' : ZMod N' → MatchVertex X),
        PrintedMinimalCycle (matchGraph X) c ∧ PrintedMinimalCycle (matchGraph X) c' ∧
          Set.range c ≠ Set.range c' ∧ CyclesConnected (matchGraph X) c c' := by
  intro h
  refine (h fun _ _ => 1).1 stableRationalizable_row ?_
  let x : Fin 3 → MatchVertex (fun (_ : Fin 1) (_ : Fin 3) => 1) := fun i => ⟨(0, i), one_pos⟩
  have hx : ∀ i j, x i = x j → i = j := fun i j h => congrArg (fun q => q.1.2) h
  have hadj : ∀ i j, i ≠ j → (matchGraph _).Adj (x i) (x j) := fun i j hij =>
    ⟨fun h => hij (hx i j h), Or.inl rfl⟩
  refine ⟨2, 2, _, _, claim_10_4_printed_minimal_cycle_of_adj (hadj 0 1 (by decide)),
    claim_10_4_printed_minimal_cycle_of_adj (hadj 0 2 (by decide)), fun hr => ?_,
      0, 0, fun _ => x 0, 0, fun n hn => absurd hn (Nat.not_lt_zero n), rfl, rfl⟩
  have h1 : x 1 ∈ Set.range (fun a : ZMod 2 => if a = 0 then x 0 else x 2) := by
    rw [← hr]
    exact ⟨1, rfl⟩
  obtain ⟨a, ha⟩ := h1
  simp only at ha
  split_ifs at ha
  · exact absurd (hx _ _ ha) (by decide)
  · exact absurd (hx _ _ ha) (by decide)

/-- **Theorem 10.9 is also false if a path and its reversal are not counted as distinct** in the
printed definition: then there are no minimal cycles at all, but the matching with all six entries
positive for two types of men and three types of women is not stable-rationalizable. -/
theorem theorem_10_9_printed_false_unoriented :
    ¬ ∀ X : Fin 2 → Fin 3 → ℕ, StableRationalizable X ↔
      ¬ ∃ (N N' : ℕ) (c : ZMod N → MatchVertex X) (c' : ZMod N' → MatchVertex X),
        PrintedMinimalCycleUnoriented (matchGraph X) c ∧
          PrintedMinimalCycleUnoriented (matchGraph X) c' ∧
            Set.range c ≠ Set.range c' ∧ CyclesConnected (matchGraph X) c c' := by
  intro h
  have hcard : Fintype.card (MatchVertex (fun (_ : Fin 2) (_ : Fin 3) => 1)) = 6 := by decide
  refine not_stableRationalizable_of_card (by rw [hcard]; decide) ((h fun _ _ => 1).2 ?_)
  rintro ⟨N, N', c, c', hc, -⟩
  exact claim_10_4_printed_minimal_cycle_unoriented c hc

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The orientation of the graph of a stable matching by preferences

Chambers and Echenique, *Revealed Preference Theory*, §10.4, pp. 155-156: the claims made in the
discussion of Theorem 10.9. An edge of the graph is oriented so that it points to the entry that is
preferred by the type (of men or women) shared by its two entries.

* No entry is pointed at both from its row and from its column (`claim_10_4_right_angle`).
* A minimal cycle is oriented as a flow (`claim_10_4_flow`).
* The printed principle that any path leaving a cycle points away from it is false for a path that
  starts at an arbitrary vertex of the cycle (`claim_10_4_leaving_printed_false`): the starting
  vertex has to be chosen suitably (`claim_10_4_leaving_edge`).
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} {X : M → W → ℕ}

/-- The edge between `p` and `q` points to `q`: the common row, or the common column, strictly
prefers `q`, p. 155. -/
def PointsTo (RM : M → W → W → Prop) (RW : W → M → M → Prop) (p q : MatchVertex X) : Prop :=
  (p.1.1 = q.1.1 ∧ StrictPart (RM p.1.1) q.1.2 p.1.2) ∨
    (p.1.2 = q.1.2 ∧ StrictPart (RW p.1.2) q.1.1 p.1.1)

/-- Every edge has an orientation. -/
theorem pointsTo_total {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) {p q : MatchVertex X} (h : (matchGraph X).Adj p q) :
    PointsTo RM RW p q ∨ PointsTo RM RW q p := by
  obtain ⟨⟨m, w⟩, hp⟩ := p
  obtain ⟨⟨m', w'⟩, hq⟩ := q
  obtain ⟨hne, h | h⟩ := h
  · simp only at h
    subst h
    have hw : w ≠ w' := fun h => hne (by subst h; rfl)
    by_cases h1 : RM m w w'
    · exact Or.inr (Or.inl ⟨rfl, h1, (hP.1 m).antisymm _ _ hw h1⟩)
    · exact Or.inl (Or.inl ⟨rfl, strictPart_of_not (hP.1 m) h1⟩)
  · simp only at h
    subst h
    have hm : m ≠ m' := fun h => hne (by subst h; rfl)
    by_cases h1 : RW w m m'
    · exact Or.inr (Or.inr ⟨rfl, h1, (hP.2 w).antisymm _ _ hm h1⟩)
    · exact Or.inl (Or.inr ⟨rfl, strictPart_of_not (hP.2 w) h1⟩)

/-- An edge has only one orientation. -/
theorem PointsTo.asymm {RM : M → W → W → Prop} {RW : W → M → M → Prop} {p q : MatchVertex X}
    (hne : p ≠ q) (h : PointsTo RM RW p q) : ¬ PointsTo RM RW q p := by
  obtain ⟨⟨m, w⟩, hp⟩ := p
  obtain ⟨⟨m', w'⟩, hq⟩ := q
  rcases h with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rintro (⟨h', h2⟩ | ⟨h', h2⟩) <;> simp only at h h' h1 h2
  · subst h
    exact h1.2 h2.1
  · exact hne (by subst h; subst h'; rfl)
  · exact hne (by subst h; subst h'; rfl)
  · subst h
    exact h1.2 h2.1

/-- **"For any two consecutive edges which form a right angle in the graph, one must be oriented to
point away from the other"**, p. 155: in a stable matching no entry `p` is pointed at both by an
entry `q` of one of its lines and by an entry `r` of the other. -/
theorem claim_10_4_right_angle {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hs : IsStableMatching RM RW X) {p q r : MatchVertex X} {u v : M ⊕ W} (huv : u ≠ v)
    (hpu : IsEnd p u) (hqu : IsEnd q u) (hpv : IsEnd p v) (hrv : IsEnd r v) (hqp : q ≠ p)
    (hrp : r ≠ p) : ¬ (PointsTo RM RW q p ∧ PointsTo RM RW r p) := by
  have key : ∀ {q r : MatchVertex X}, IsEnd q (Sum.inl p.1.1) → IsEnd r (Sum.inr p.1.2) → q ≠ p →
      r ≠ p → PointsTo RM RW q p → PointsTo RM RW r p → False := by
    intro q r hq hr hqp hrp h1 h2
    have hq' : q.1.1 = p.1.1 := (hq.resolve_right Sum.inl_ne_inr |> Sum.inl_injective).symm
    have hr' : r.1.2 = p.1.2 := (hr.resolve_left Sum.inr_ne_inl |> Sum.inr_injective).symm
    have h1' : StrictPart (RM p.1.1) p.1.2 q.1.2 := by
      rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [hq'] at h
      · exact absurd (Subtype.ext (Prod.ext hq' h)) hqp
    have h2' : StrictPart (RW p.1.2) p.1.1 r.1.1 := by
      rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (Subtype.ext (Prod.ext h hr')) hrp
      · rwa [hr'] at h
    refine hs p.1.1 p.1.2 ⟨r.1.1, q.1.2, h2', h1', ?_, ?_⟩
    · have := q.2
      rwa [hq'] at this
    · have := r.2
      rwa [hr'] at this
  rintro ⟨h1, h2⟩
  rcases hpu with rfl | rfl <;> rcases hpv with rfl | rfl
  · exact huv rfl
  · exact key hqu hrv hqp hrp h1 h2
  · exact key hrv hqu hrp hqp h2 h1
  · exact huv rfl

/-- A path that points away keeps pointing away as long as it alternates between rows and columns,
p. 156: if `p` points to `q` and the next edge from `q` to `r` is on the other line of `q`, then `q`
points to `r`. -/
theorem claim_10_4_path_points_away {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {p q r : MatchVertex X}
    {u v : M ⊕ W} (huv : u ≠ v) (hqu : IsEnd q u) (hpu : IsEnd p u) (hqv : IsEnd q v)
    (hrv : IsEnd r v) (hpq : p ≠ q) (hrq : r ≠ q) (h : PointsTo RM RW p q) :
    PointsTo RM RW q r := by
  refine (pointsTo_total hP
    (matchGraph_adj_iff.2 ⟨hrq.symm, v, hqv, hrv⟩)).resolve_right fun h' => ?_
  exact claim_10_4_right_angle hs huv hqu hpu hqv hrv hpq hrq ⟨h, h'⟩

/-- **"A cycle must be oriented as a flow"**, p. 155: along a minimal cycle all edges point forward
or all edges point backward. -/
theorem claim_10_4_flow {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) :
    (∀ a, PointsTo RM RW (c a) (c (a + 1))) ∨ ∀ a, PointsTo RM RW (c (a + 1)) (c a) := by
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_nodes
  have hN : 0 < N := hc.2.1.1
  have hadj := hc.2.1.2
  by_cases h : ∃ a, PointsTo RM RW (c a) (c (a + 1))
  · left
    obtain ⟨a, ha⟩ := h
    have : ∀ k : ℕ, PointsTo RM RW (c (a + k)) (c (a + k + 1)) := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have hk : a + ((k + 1 : ℕ) : ZMod N) = a + k + 1 := by push_cast; ring
        rw [hk]
        exact claim_10_4_path_points_away hP hs (h3 (a + k)) (h2 _) (h1 _) (h1 _) (h2 _)
          (hadj _).ne (hadj _).ne.symm ih
    intro b
    obtain ⟨k, -, rfl⟩ := zmod_exists_add hN a b
    exact this k
  · right
    push Not at h
    exact fun a => (pointsTo_total hP (hadj a)).resolve_left (h a)

/-- **Edges that leave a minimal cycle**, p. 156, corrected: if an entry `q` outside the cycle is
joined to the cycle, then some entry of the cycle on the same line points to `q`. -/
theorem claim_10_4_leaving_edge {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hP : IsMatchingProfile RM RW) (hs : IsStableMatching RM RW X) {N : ℕ}
    {c : ZMod N → MatchVertex X} (hc : MinimalCycle (matchGraph X) c) {q : MatchVertex X}
    (hq : q ∉ Set.range c) {a : ZMod N} (haq : (matchGraph X).Adj (c a) q) :
    ∃ b, (matchGraph X).Adj (c b) q ∧ PointsTo RM RW (c b) q := by
  obtain ⟨n, h1, h2, h3⟩ := hc.exists_nodes
  have hadj := hc.2.1.2
  have hne : ∀ b, q ≠ c b := fun b h => hq ⟨b, h.symm⟩
  obtain ⟨b, hb⟩ : ∃ b, IsEnd q (n b) := by
    obtain ⟨-, v, hv, hqv⟩ := matchGraph_adj_iff.1 haq
    have h4 := h2 (a - 1)
    have h5 := h3 (a - 1)
    rw [sub_add_cancel] at h4 h5
    rcases h4.eq_or_eq (h1 a) h5 hv with rfl | rfl
    · exact ⟨_, hqv⟩
    · exact ⟨_, hqv⟩
  rcases claim_10_4_flow hP hs hc with h | h
  · refine ⟨b, matchGraph_adj_iff.2 ⟨(hne b).symm, _, h1 b, hb⟩, ?_⟩
    have h4 := h2 (b - 1)
    have h5 := h3 (b - 1)
    have h6 := h (b - 1)
    have h7 := hadj (b - 1)
    rw [sub_add_cancel] at h4 h5 h6 h7
    exact claim_10_4_path_points_away hP hs h5 h4 (h1 _) (h1 b) hb h7.ne (hne b) h6
  · refine ⟨b + 1, matchGraph_adj_iff.2 ⟨(hne _).symm, _, h2 b, hb⟩, ?_⟩
    exact claim_10_4_path_points_away hP hs (h3 b).symm (h1 _) (h2 _) (h2 b) hb
      (hadj (b + 1)).ne.symm (hne _) (h (b + 1))

/-- The first step of the example on p. 155: if type 1 men prefer type 2 women to type 1 women, then
type 2 women prefer type 3 men to type 1 men. (Types are numbered from 0 here. The printed
explanation has "women of type 3" for the women of type 2.) -/
theorem claim_10_4_example_step {RM : Fin 3 → Fin 3 → Fin 3 → Prop}
    {RW : Fin 3 → Fin 3 → Fin 3 → Prop} (hP : IsMatchingProfile RM RW)
    (hs : IsStableMatching RM RW exampleMatching) (h : StrictPart (RM 0) 1 0) :
    StrictPart (RW 1) 2 0 := by
  refine strictPart_of_not (hP.2 1) fun h' => hs 0 1 ⟨2, 0, ?_, h, by decide, by decide⟩
  exact ⟨h', (hP.2 1).antisymm _ _ (by decide) h'⟩

/-- The edge that leaves the cycle of the example, pp. 155-156: if type 1 women prefer type 1 men to
type 3 men (the edge between `13` and `11` points up), then type 1 men prefer type 3 women to type 1
women (the edge between `11` and `10` points away from the cycle). -/
theorem claim_10_4_example_leaving {RM : Fin 3 → Fin 3 → Fin 3 → Prop}
    {RW : Fin 3 → Fin 3 → Fin 3 → Prop} (hP : IsMatchingProfile RM RW)
    (hs : IsStableMatching RM RW exampleMatching) (h : StrictPart (RW 0) 0 2) :
    StrictPart (RM 0) 2 0 := by
  refine strictPart_of_not (hP.1 0) fun h' => hs 0 0 ⟨2, 2, h, ?_, by decide, by decide⟩
  exact ⟨h', (hP.1 0).antisymm _ _ (by decide) h'⟩

/-- Two types of men, three types of women, and every pair but one matched. -/
def cornerMatching : Fin 2 → Fin 3 → ℕ := ![![1, 1, 1], ![1, 1, 0]]

/-- The cycle in the first two columns of `cornerMatching`. -/
def cornerCycle : ZMod 4 → MatchVertex cornerMatching :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 0), by decide⟩]

/-- **The printed principle "any path leaving a cycle must point away from the cycle", p. 156, is
false** when the path may start at any vertex of the cycle. With two types of men, three types of
women and nonzero entries everywhere except in one corner, the edge from the entry `(1, 2)` of the
cycle to the entry `(1, 3)` outside the cycle can point into the cycle. -/
theorem claim_10_4_leaving_printed_false :
    ¬ ∀ (X : Fin 2 → Fin 3 → ℕ) (RM : Fin 2 → Fin 3 → Fin 3 → Prop)
      (RW : Fin 3 → Fin 2 → Fin 2 → Prop) (c : ZMod 4 → MatchVertex X), IsMatchingProfile RM RW →
        IsStableMatching RM RW X → MinimalCycle (matchGraph X) c → ∀ q ∉ Set.range c, ∀ a,
          (matchGraph X).Adj (c a) q → PointsTo RM RW (c a) q := by
  intro h
  let rM : Fin 2 → Fin 3 → ℕ := ![![0, 2, 1], ![2, 1, 0]]
  let rW : Fin 3 → Fin 2 → ℕ := ![![1, 0], ![0, 1], ![1, 0]]
  have hP : IsMatchingProfile (fun m w w' => rM m w' ≤ rM m w) (fun w m m' => rW w m' ≤ rW w m) :=
    ⟨fun m => isStrictPreference_of_injective (by revert m; decide),
      fun w => isStrictPreference_of_injective (by revert w; decide)⟩
  have hs : IsStableMatching (fun m w w' => rM m w' ≤ rM m w)
      (fun w m m' => rW w m' ≤ rW w m) cornerMatching := by
    unfold IsStableMatching BlockingPair StrictPart
    decide
  have hc : MinimalCycle (matchGraph cornerMatching) cornerCycle := by
    rw [minimalCycle_iff_chordless]
    refine ⟨le_rfl, by decide, ?_⟩
    unfold matchGraph
    decide
  have hq : ¬ ∃ y, cornerCycle y = ⟨(0, 2), by decide⟩ := by decide
  have := h cornerMatching _ _ cornerCycle hP hs hc ⟨(0, 2), by decide⟩ hq 1
    (by unfold matchGraph; decide)
  revert this
  unfold PointsTo StrictPart
  decide

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Matchings with transfers and matchings that are optimal for one side

Chambers and Echenique, *Revealed Preference Theory*, p. 157 (chapter references): a matching is
rationalizable with monetary transfers iff it is rationalizable as stable and optimal for one side
of the market. The book states this without defining the terms; they are made precise here as
follows.

* `TransferRationalizable X`: for some matrix of surpluses, `X` is the only matching with the same
  numbers of agents that maximizes the total surplus. (Without uniqueness, zero surplus would
  rationalize every matching.)
* `MenOptimalRationalizable X`: for some preference profile, `X` is stable, and for every stable
  matching `Y` with the same numbers of agents, every type `m` of men and every woman `w`, at least
  as many men of type `m` have a partner at least as good as `w` in `X` as in `Y`.

All these notions are equivalent to the graph of `X` having no minimal cycle at all
(`claim_10_5_transfers`); they are strictly stronger than stable-rationalizability
(`claim_10_5_transfers_strict`).
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} [Fintype M] [Fintype W] {X Y : M → W → ℕ}

/-- `X` and `Y` have the same numbers of agents of every type. -/
def SameMargins (X Y : M → W → ℕ) : Prop :=
  (∀ m, ∑ w, X m w = ∑ w, Y m w) ∧ ∀ w, ∑ m, X m w = ∑ m, Y m w

/-- `X` is rationalizable with transfers: it is the unique matching of maximal total surplus. -/
def TransferRationalizable (X : M → W → ℕ) : Prop :=
  ∃ α : M → W → ℝ, ∀ Y, SameMargins X Y → Y ≠ X →
    ∑ m, ∑ w, α m w * Y m w < ∑ m, ∑ w, α m w * X m w

open Classical in
/-- `X` is rationalizable as a stable matching that is optimal for the men. -/
def MenOptimalRationalizable (X : M → W → ℕ) : Prop :=
  ∃ RM RW, IsMatchingProfile RM RW ∧ IsStableMatching RM RW X ∧
    ∀ Y, SameMargins X Y → IsStableMatching RM RW Y →
      ∀ m w, ∑ w' with RM m w' w, Y m w' ≤ ∑ w' with RM m w' w, X m w'

open Classical in
/-- `X` is rationalizable as a stable matching that is optimal for the women. -/
def WomenOptimalRationalizable (X : M → W → ℕ) : Prop :=
  ∃ RM RW, IsMatchingProfile RM RW ∧ IsStableMatching RM RW X ∧
    ∀ Y, SameMargins X Y → IsStableMatching RM RW Y →
      ∀ w m, ∑ m' with RW w m' m, Y m' w ≤ ∑ m' with RW w m' m, X m' w

/-- The graph of `X` has no minimal cycle. -/
def NoMinimalCycle (X : M → W → ℕ) : Prop :=
  ¬ ∃ (N : ℕ) (c : ZMod N → MatchVertex X), MinimalCycle (matchGraph X) c

/-- If two nonnegative matrices have the same sum over a finite set and one is larger at some place,
the other is larger at another place. -/
theorem exists_lt_of_sum_eq {J : Type*} [Fintype J] {f g : J → ℕ} (h : ∑ j, f j = ∑ j, g j) {i : J}
    (hi : f i < g i) : ∃ j, j ≠ i ∧ g j < f j := by
  by_contra hcon
  push Not at hcon
  have : ∑ j, f j < ∑ j, g j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
    by_cases hj : j = i
    · exact hj ▸ hi.le
    · exact hcon j hj
  omega

/-- If two nonnegative matrices have the same sum over a finite set and differ at some place, they
differ at another place. -/
theorem exists_ne_of_sum_eq {J : Type*} [Fintype J] {f g : J → ℕ} (h : ∑ j, f j = ∑ j, g j) {i : J}
    (hi : f i ≠ g i) : ∃ j, j ≠ i ∧ f j ≠ g j := by
  rcases Nat.lt_or_gt_of_ne hi with h' | h'
  · obtain ⟨j, hj, hj'⟩ := exists_lt_of_sum_eq h h'
    exact ⟨j, hj, hj'.ne'⟩
  · obtain ⟨j, hj, hj'⟩ := exists_lt_of_sum_eq h.symm h'
    exact ⟨j, hj, hj'.ne⟩

/-- A change of the matching along a minimal cycle, alternating between `1` and `-1`, keeps all row
and column sums at zero. The sign at an entry is `1` if its common end with the next entry is a type
of men. -/
theorem exists_alternating {N : ℕ} {c : ZMod N → MatchVertex X} (hinj : Function.Injective c)
    (hN : 0 < N) {n : ZMod N → M ⊕ W} (h1 : ∀ a, IsEnd (c a) (n a))
    (h2 : ∀ a, IsEnd (c (a + 1)) (n a)) (h3 : ∀ a, n a ≠ n (a + 1)) :
    ∃ Z : M → W → ℤ, (∀ m, ∑ w, Z m w = 0) ∧ (∀ w, ∑ m, Z m w = 0) ∧
      (∀ a, Z (c a).1.1 (c a).1.2 = if (n a).isLeft then 1 else -1) ∧
        ∀ m w, Z m w ≠ 0 → ∃ a, (c a).1 = (m, w) := by
  classical
  have hNZ : NeZero N := ⟨hN.ne'⟩
  let e : ZMod N → ℤ := fun a => if (n a).isLeft then 1 else -1
  have h2' : ∀ a, IsEnd (c a) (n (a - 1)) := fun a => by simpa using h2 (a - 1)
  have h3' : ∀ a, n (a - 1) ≠ n a := fun a => by simpa using h3 (a - 1)
  have hrow : ∀ a m, (if (c a).1.1 = m then e a else 0) =
      (if n a = Sum.inl m then 1 else 0) - (if n (a - 1) = Sum.inl m then 1 else 0) := by
    intro a m
    have h4 := h1 a
    have h5 := h2' a
    have h6 := h3' a
    simp only [e]
    rcases h4 with h | h <;> rcases h5 with h' | h' <;> rw [h, h'] at h6 ⊢ <;> simp_all
    all_goals split_ifs <;> rfl
  have hcol : ∀ a w, (if (c a).1.2 = w then e a else 0) =
      (if n (a - 1) = Sum.inr w then 1 else 0) - (if n a = Sum.inr w then 1 else 0) := by
    intro a w
    have h4 := h1 a
    have h5 := h2' a
    have h6 := h3' a
    simp only [e]
    rcases h4 with h | h <;> rcases h5 with h' | h' <;> rw [h, h'] at h6 ⊢ <;> simp_all
    all_goals split_ifs <;> rfl
  have hshift : ∀ f : ZMod N → ℤ, ∑ a, f (a - 1) = ∑ a, f a := fun f =>
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) f
  refine ⟨fun m w => ∑ a, if (c a).1 = (m, w) then e a else 0, fun m => ?_, fun w => ?_,
    fun a => ?_, fun m w h => ?_⟩
  · rw [Finset.sum_comm]
    have : ∀ a, (∑ w, if (c a).1 = (m, w) then e a else 0) = if (c a).1.1 = m then e a else 0 := by
      intro a
      by_cases hm : (c a).1.1 = m
      · rw [Finset.sum_eq_single (c a).1.2]
        · simp [Prod.ext_iff, hm]
        · intro w _ hw
          simp [Prod.ext_iff, hm, Ne.symm hw]
        · simp
      · simp [Prod.ext_iff, hm]
    simp only [this, hrow, Finset.sum_sub_distrib]
    rw [hshift fun a => if n a = Sum.inl m then 1 else 0, sub_self]
  · rw [Finset.sum_comm]
    have : ∀ a, (∑ m, if (c a).1 = (m, w) then e a else 0) = if (c a).1.2 = w then e a else 0 := by
      intro a
      by_cases hm : (c a).1.2 = w
      · rw [Finset.sum_eq_single (c a).1.1]
        · simp [Prod.ext_iff, hm]
        · intro m _ hw
          simp [Prod.ext_iff, hm, Ne.symm hw]
        · simp
      · simp [Prod.ext_iff, hm]
    simp only [this, hcol, Finset.sum_sub_distrib]
    rw [hshift fun a => if n a = Sum.inr w then 1 else 0, sub_self]
  · beta_reduce
    rw [Finset.sum_eq_single a]
    · simp [e]
    · intro b _ hb
      have : (c b).1 ≠ ((c a).1.1, (c a).1.2) := fun h => hb (hinj (Subtype.ext h))
      simp [this]
    · simp
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨a, by by_contra hcon; simp [hcon] at ha⟩

/-- Moving one unit along a minimal cycle, in either direction, gives a matching with the same
numbers of agents whose nonzero entries are among those of `X`. -/
theorem exists_shifted {Z : M → W → ℤ} (hr : ∀ m, ∑ w, Z m w = 0) (hc : ∀ w, ∑ m, Z m w = 0)
    (hZ : ∀ m w, -(X m w : ℤ) ≤ Z m w) :
    ∃ Y : M → W → ℕ, SameMargins X Y ∧ ∀ m w, (Y m w : ℤ) = X m w + Z m w := by
  have hY : ∀ m w, (((X m w : ℤ) + Z m w).toNat : ℤ) = X m w + Z m w := fun m w =>
    Int.toNat_of_nonneg (by linarith [hZ m w])
  refine ⟨fun m w => ((X m w : ℤ) + Z m w).toNat, ⟨fun m => ?_, fun w => ?_⟩, hY⟩
  · have : ((∑ w, X m w : ℕ) : ℤ) = ((∑ w, ((X m w : ℤ) + Z m w).toNat : ℕ) : ℤ) := by
      push_cast [hY]
      rw [Finset.sum_add_distrib, hr, add_zero]
    exact_mod_cast this
  · have : ((∑ m, X m w : ℕ) : ℤ) = ((∑ m, ((X m w : ℤ) + Z m w).toNat : ℕ) : ℤ) := by
      push_cast [hY]
      rw [Finset.sum_add_distrib, hc, add_zero]
    exact_mod_cast this

/-- A matching that is rationalizable with transfers has no minimal cycle. -/
theorem TransferRationalizable.noMinimalCycle (h : TransferRationalizable X) :
    NoMinimalCycle X := by
  rintro ⟨N, c, hcyc⟩
  obtain ⟨h4, hinj, -⟩ := minimalCycle_iff_chordless.1 hcyc
  obtain ⟨n, h1, h2, h3⟩ := hcyc.exists_nodes
  obtain ⟨Z, hr, hc, hval, hsupp⟩ := exists_alternating hinj (by omega) h1 h2 h3
  obtain ⟨α, hα⟩ := h
  have hZ : ∀ m w, -(X m w : ℤ) ≤ Z m w ∧ -(X m w : ℤ) ≤ -Z m w := by
    intro m w
    by_cases h0 : Z m w = 0
    · rw [h0]; simp
    · obtain ⟨a, ha⟩ := hsupp m w h0
      have h5 := hval a
      have h6 := (c a).2
      rw [ha] at h5 h6
      simp only at h5 h6
      have : (1 : ℤ) ≤ X m w := by exact_mod_cast h6
      split_ifs at h5 <;> rw [h5] <;> constructor <;> linarith
  have hZ0 : Z (c 0).1.1 (c 0).1.2 ≠ 0 := by
    rw [hval 0]; split_ifs <;> decide
  obtain ⟨Y1, hY1, hY1'⟩ := exists_shifted hr hc fun m w => (hZ m w).1
  obtain ⟨Y2, hY2, hY2'⟩ := exists_shifted (X := X) (Z := fun m w => -Z m w)
    (fun m => by rw [Finset.sum_neg_distrib, hr, neg_zero])
    (fun w => by rw [Finset.sum_neg_distrib, hc, neg_zero]) fun m w => (hZ m w).2
  have hne1 : Y1 ≠ X := by
    rintro rfl
    have := hY1' (c 0).1.1 (c 0).1.2
    omega
  have hne2 : Y2 ≠ X := by
    rintro rfl
    have := hY2' (c 0).1.1 (c 0).1.2
    omega
  have e1 := hα Y1 hY1 hne1
  have e2 := hα Y2 hY2 hne2
  have e3 : ∑ m, ∑ w, α m w * Y1 m w + ∑ m, ∑ w, α m w * Y2 m w =
      ∑ m, ∑ w, α m w * X m w + ∑ m, ∑ w, α m w * X m w := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => ?_
    have a1 : (Y1 m w : ℝ) = X m w + Z m w := by exact_mod_cast hY1' m w
    have a2 : (Y2 m w : ℝ) = X m w - Z m w := by
      have := hY2' m w
      rw [← sub_eq_add_neg] at this
      exact_mod_cast this
    rw [a1, a2]; ring
  linarith

/-- A matching without minimal cycles is the only one with its numbers of agents and its nonzero
entries, so that it is rationalizable with transfers: give surplus `0` to the matched pairs and `-1`
to the others. -/
theorem NoMinimalCycle.transferRationalizable (h : NoMinimalCycle X) :
    TransferRationalizable X := by
  classical
  refine ⟨fun m w => if 0 < X m w then 0 else -1, fun Y hY hne => ?_⟩
  have hX : ∑ m, ∑ w, (if 0 < X m w then (0 : ℝ) else -1) * X m w = 0 := by
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h0
    · simp
    · have : X m w = 0 := by omega
      simp [this]
  rw [hX]
  have hterm : ∀ m w, (if 0 < X m w then (0 : ℝ) else -1) * Y m w ≤ 0 := by
    intro m w
    have : (0 : ℝ) ≤ Y m w := Nat.cast_nonneg _
    split_ifs <;> linarith
  by_contra hcon
  have hzero : ∑ m, ∑ w, (if 0 < X m w then (0 : ℝ) else -1) * Y m w = 0 :=
    le_antisymm (Finset.sum_nonpos fun m _ => Finset.sum_nonpos fun w _ => hterm m w)
      (not_lt.1 hcon)
  have hsupp : ∀ m w, X m w = 0 → Y m w = 0 := by
    intro m w h0
    have e1 := (Finset.sum_eq_zero_iff_of_nonpos fun m _ =>
      Finset.sum_nonpos fun w _ => hterm m w).1 hzero m (Finset.mem_univ _)
    have e2 := (Finset.sum_eq_zero_iff_of_nonpos fun w _ => hterm m w).1 e1 w (Finset.mem_univ _)
    simpa [h0] using e2
  apply h
  have hpos : ∀ m w, Y m w ≠ X m w → 0 < X m w := by
    intro m w hmw
    by_contra h0
    have h0' : X m w = 0 := by omega
    exact hmw (by rw [hsupp m w h0', h0'])
  obtain ⟨m, w, hmw⟩ : ∃ m w, Y m w ≠ X m w := by
    by_contra hall
    push Not at hall
    exact hne (funext fun m => funext fun w => hall m w)
  obtain ⟨N, c, hc, -⟩ := exists_minimalCycle_of_noLeaf
    (D := {p : MatchVertex X | Y p.1.1 p.1.2 ≠ X p.1.1 p.1.2}) ⟨⟨(m, w), hpos m w hmw⟩, hmw⟩ (by
      rintro ⟨⟨m, w⟩, hp⟩ hD v hv
      simp only [Set.mem_ofPred_eq] at hD
      rcases hv with rfl | rfl
      · obtain ⟨w', hw, hw'⟩ := exists_ne_of_sum_eq (hY.1 m).symm hD
        exact ⟨⟨(m, w'), hpos m w' hw'⟩, hw', fun h => hw (congrArg (fun q => q.1.2) h), Or.inl rfl⟩
      · obtain ⟨m', hm, hm'⟩ := exists_ne_of_sum_eq (hY.2 w).symm hD
        exact ⟨⟨(m', w), hpos m' w hm'⟩, hm', fun h => hm (congrArg (fun q => q.1.1) h),
          Or.inr rfl⟩)
  exact ⟨N, c, hc⟩

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal matchings for one side, and the equivalence with transfers

Chambers and Echenique, *Revealed Preference Theory*, p. 157 (chapter references). A matching is
rationalizable with transfers, iff it is rationalizable as a stable matching that is optimal for the
men, iff it is rationalizable as a stable matching that is optimal for the women, iff its graph has
no minimal cycle. The definitions, which the book does not give, are in `MatchingTransfers`.
-/

namespace CE.Games

open CE.Foundations

variable {M W : Type*} [Fintype M] [Fintype W] {X Y : M → W → ℕ}

omit [Fintype M] [Fintype W] in
/-- Stability only depends on which entries are nonzero, and is inherited by matchings with fewer
nonzero entries. -/
theorem IsStableMatching.of_support {RM : M → W → W → Prop} {RW : W → M → M → Prop}
    (hs : IsStableMatching RM RW X) (h : ∀ m w, 0 < Y m w → 0 < X m w) :
    IsStableMatching RM RW Y := by
  rintro m w ⟨m', w', h1, h2, h3, h4⟩
  exact hs m w ⟨m', w', h1, h2, h _ _ h3, h _ _ h4⟩

/-- A stable matching that is optimal for the men has no minimal cycle: moving one unit along the
flow of a cycle would be better for the men. -/
theorem MenOptimalRationalizable.noMinimalCycle (h : MenOptimalRationalizable X) :
    NoMinimalCycle X := by
  classical
  rintro ⟨N, c, hcyc⟩
  obtain ⟨RM, RW, hP, hs, hopt⟩ := h
  obtain ⟨h4, hinj, hadj⟩ := minimalCycle_iff_chordless.1 hcyc
  obtain ⟨n, h1, h2, h3⟩ := hcyc.exists_nodes
  obtain ⟨Z, hr, hc, hval, hsupp⟩ := exists_alternating hinj (by omega) h1 h2 h3
  obtain ⟨a, m, ham⟩ : ∃ a m, n a = Sum.inl m := by
    have h5 := IsEnd.isLeft_ne (h2 0) (h1 (0 + 1)) (h3 0)
    cases h6 : n 0 with
    | inl m => exact ⟨0, m, h6⟩
    | inr w =>
      cases h7 : n (0 + 1) with
      | inl m => exact ⟨_, m, h7⟩
      | inr w' => rw [h6, h7] at h5; simp at h5
  have hrow : ∀ x, IsEnd (c x) (Sum.inl m) → (c x).1.1 = m := fun x hx =>
    (hx.resolve_right Sum.inl_ne_inr |> Sum.inl_injective).symm
  have hma : (c a).1.1 = m := hrow a (ham ▸ h1 a)
  have hmb : (c (a + 1)).1.1 = m := hrow _ (ham ▸ h2 a)
  have hva : Z m (c a).1.2 = 1 := by
    have := hval a
    rw [hma, ham] at this
    simpa using this
  have hvb : Z m (c (a + 1)).1.2 = -1 := by
    have h5 := IsEnd.isLeft_ne (h2 a) (h1 (a + 1)) (h3 a)
    have := hval (a + 1)
    rw [hmb, h5, ham] at this
    simpa using this
  have honly : ∀ w, Z m w ≠ 0 → w = (c a).1.2 ∨ w = (c (a + 1)).1.2 := by
    intro w hw
    obtain ⟨x, hx⟩ := hsupp m w hw
    have hxe : IsEnd (c x) (n a) := by rw [ham]; exact Or.inl (by rw [hx])
    by_cases hxa : x = a
    · left; rw [← hxa, hx]
    by_cases hxb : x = a + 1
    · right; rw [← hxb, hx]
    exfalso
    have e1 := (hadj _ _).1 (matchGraph_adj_iff.2 ⟨fun h => hxa (hinj h), _, hxe, h1 a⟩)
    have e2 := (hadj _ _).1 (matchGraph_adj_iff.2 ⟨fun h => hxb (hinj h), _, hxe, h2 a⟩)
    have e3 : a = x + 1 := e1.resolve_right hxb
    rcases e2 with e2 | e2
    · exact hxa (add_right_cancel e2).symm
    · have h3' : ((3 : ℕ) : ZMod N) ≠ 0 := zmod_cast_ne_zero (by omega) (by omega)
      apply h3'
      have e5 : a + ((3 : ℕ) : ZMod N) = a := by
        conv_rhs => rw [e3, e2]
        push_cast; ring
      exact add_eq_left.1 e5
  obtain ⟨Z', g, b, hr', hc', hZ', hg, hgb, hzero⟩ : ∃ (Z' : M → W → ℤ) (g b : W),
      (∀ m, ∑ w, Z' m w = 0) ∧ (∀ w, ∑ m, Z' m w = 0) ∧
        (∀ m w, -(X m w : ℤ) ≤ Z' m w ∧ (X m w = 0 → Z' m w = 0)) ∧ Z' m g = 1 ∧
          StrictPart (RM m) g b ∧ ∀ w, Z' m w ≠ 0 → w = g ∨ w = b := by
    have hb : ∀ m w, (-(X m w : ℤ) ≤ Z m w ∧ -(X m w : ℤ) ≤ -Z m w) ∧ (X m w = 0 → Z m w = 0) := by
      intro m w
      by_cases h0 : Z m w = 0
      · rw [h0]; simp
      · obtain ⟨x, hx⟩ := hsupp m w h0
        have h5 := hval x
        have h6 := (c x).2
        rw [hx] at h5 h6
        simp only at h5 h6
        have : (1 : ℤ) ≤ X m w := by exact_mod_cast h6
        refine ⟨?_, fun h => absurd h h6.ne'⟩
        split_ifs at h5 <;> rw [h5] <;> constructor <;> linarith
    have hne : (c a).1.2 ≠ (c (a + 1)).1.2 := by
      intro h
      rw [h, hvb] at hva
      exact absurd hva (by decide)
    rcases claim_10_4_flow hP hs hcyc with hf | hf
    · refine ⟨fun m w => -Z m w, (c (a + 1)).1.2, (c a).1.2, fun m => ?_, fun w => ?_,
        fun m w => ⟨(hb m w).1.2, fun h => by simp [(hb m w).2 h]⟩, by simp [hvb], ?_,
          fun w hw => (honly w (by simpa using hw)).symm⟩
      · rw [Finset.sum_neg_distrib, hr, neg_zero]
      · rw [Finset.sum_neg_distrib, hc, neg_zero]
      · rcases hf a with ⟨-, h⟩ | ⟨h, -⟩
        · rwa [hma] at h
        · exact absurd h hne
    · refine ⟨Z, (c a).1.2, (c (a + 1)).1.2, hr, hc, fun m w => ⟨(hb m w).1.1, (hb m w).2⟩, hva,
        ?_, honly⟩
      rcases hf a with ⟨-, h⟩ | ⟨h, -⟩
      · rwa [hmb] at h
      · exact absurd h.symm hne
  obtain ⟨Y, hY, hYv⟩ := exists_shifted hr' hc' fun m w => (hZ' m w).1
  have hYs : IsStableMatching RM RW Y := hs.of_support fun m w h0 => by
    by_contra hcon
    have h5 : X m w = 0 := by omega
    have h6 := hYv m w
    rw [(hZ' m w).2 h5, h5] at h6
    simp only [Nat.cast_zero, add_zero] at h6
    omega
  have hle := hopt Y hY hYs m g
  have hsum : ((∑ w' with RM m w' g, Y m w' : ℕ) : ℤ) = (∑ w' with RM m w' g, X m w' : ℕ) + 1 := by
    push_cast
    simp only [hYv, Finset.sum_add_distrib]
    congr 1
    rw [← hg]
    refine Finset.sum_eq_single g (fun w hw hwg => ?_) fun hnot => ?_
    · by_contra h0
      rcases hzero w h0 with h | h
      · exact hwg h
      · exact hgb.2 (h ▸ (Finset.mem_filter.1 hw).2)
    · refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) hnot
      exact ((hP.1 m).complete g g).elim id id
  omega

omit [Fintype M] [Fintype W] in
/-- The rank of a partner is positive; it is `1` in the entry assigned to `m`, `2` otherwise. -/
theorem rowRank_eq {φ : MatchVertex X → M ⊕ W} (hφ : IsOrientation X φ) (p : MatchVertex X) :
    (φ p = Sum.inl p.1.1 ∧ rowRank φ p.1.1 p.1.2 = 1 ∧ colRank φ p.1.2 p.1.1 = 2) ∨
      (φ p = Sum.inr p.1.2 ∧ rowRank φ p.1.1 p.1.2 = 2 ∧ colRank φ p.1.2 p.1.1 = 1) := by
  obtain ⟨⟨m, w⟩, hp⟩ := p
  rcases hφ.2 ⟨(m, w), hp⟩ with h | h
  · left
    simp only at h hp
    simp [rowRank, colRank, hp, h]
  · right
    simp only at h hp
    simp [rowRank, colRank, hp, h]

omit [Fintype M] [Fintype W] in
/-- Women that are not partners of `m` have rank `0`. -/
theorem rowRank_eq_zero {φ : MatchVertex X → M ⊕ W} {m : M} {w : W} (h : ¬ 0 < X m w) :
    rowRank φ m w = 0 := by simp [rowRank, h]

omit [Fintype M] [Fintype W] in
/-- Men that are not partners of `w` have rank `0`. -/
theorem colRank_eq_zero {φ : MatchVertex X → M ⊕ W} {m : M} {w : W} (h : ¬ 0 < X m w) :
    colRank φ w m = 0 := by simp [colRank, h]

/-- Without minimal cycles, no stable matching with the same numbers of agents has more than `X` in
an entry that is assigned to its column: otherwise one could follow a walk that never ends. -/
theorem le_of_noMinimalCycle (h : NoMinimalCycle X) {φ : MatchVertex X → M ⊕ W}
    (hφ : IsOrientation X φ) {eW : W → ℕ} {eM : M → ℕ} (hY : SameMargins X Y)
    (hs : IsStableMatching (fun m => rankPref (rowRank φ m) eW)
      (fun w => rankPref (colRank φ w) eM) Y) (p : MatchVertex X) (hp : φ p = Sum.inr p.1.2) :
    Y p.1.1 p.1.2 ≤ X p.1.1 p.1.2 := by
  by_contra hcon
  let good : MatchVertex X → Prop := fun p =>
    (φ p = Sum.inr p.1.2 ∧ X p.1.1 p.1.2 < Y p.1.1 p.1.2) ∨
      (φ p = Sum.inl p.1.1 ∧ Y p.1.1 p.1.2 < X p.1.1 p.1.2 ∧
        ∃ m0, 0 < Y m0 p.1.2 ∧ colRank φ p.1.2 m0 < 2)
  have hstep : ∀ s : {p // good p}, ∃ t : {p // good p}, IsEnd t.1 (φ s.1) ∧ φ s.1 ≠ φ t.1 := by
    rintro ⟨⟨⟨m, w⟩, hp⟩, ⟨h1, h2⟩ | ⟨h1, h2, m0, h3, h4⟩⟩ <;> simp only at h1 h2 hp
    · obtain ⟨m', hm', h5⟩ := exists_lt_of_sum_eq (hY.2 w) h2
      have hq : 0 < X m' w := by omega
      have hφq : φ ⟨(m', w), hq⟩ ≠ Sum.inr w := fun h6 =>
        hm' (congrArg (fun q => q.1.1) (hφ.1 (h6.trans h1.symm)))
      refine ⟨⟨⟨(m', w), hq⟩, Or.inr ⟨(hφ.2 _).resolve_right hφq, h5, m, by simp only; omega, ?_⟩⟩,
        by rw [h1]; exact Or.inr rfl, by rw [h1]; exact hφq.symm⟩
      rcases rowRank_eq hφ ⟨(m, w), hp⟩ with h6 | h6
      · rw [h1] at h6
        exact absurd h6.1 Sum.inr_ne_inl
      · have := h6.2.2
        simp only at this ⊢
        omega
    · simp only at h3 h4
      obtain ⟨w', hw', h5⟩ := exists_lt_of_sum_eq (hY.1 m).symm h2
      have hranks : rowRank φ m w = 1 ∧ colRank φ w m = 2 := by
        rcases rowRank_eq hφ ⟨(m, w), hp⟩ with h6 | h6
        · exact h6.2
        · rw [h1] at h6
          exact absurd h6.1 Sum.inl_ne_inr
      have hq : 0 < X m w' := by
        by_contra h0
        refine hs m w ⟨m0, w', rankPref_of_lt ?_, rankPref_of_lt ?_, by omega, h3⟩
        · rw [hranks.2]; exact h4
        · rw [hranks.1, rowRank_eq_zero h0]; exact one_pos
      have hφq : φ ⟨(m, w'), hq⟩ ≠ Sum.inl m := fun h6 =>
        hw' (congrArg (fun q => q.1.2) (hφ.1 (h6.trans h1.symm)))
      exact ⟨⟨⟨(m, w'), hq⟩, Or.inl ⟨(hφ.2 _).resolve_left hφq, h5⟩⟩,
        by rw [h1]; exact Or.inl rfl, by rw [h1]; exact hφq.symm⟩
  choose f hf1 hf2 using hstep
  let s : ℕ → {p // good p} := fun t => f^[t] ⟨p, Or.inl ⟨hp, not_le.1 hcon⟩⟩
  have hsucc : ∀ t, s (t + 1) = f (s t) := fun t => Function.iterate_succ_apply' f t _
  obtain ⟨N, c, hc, -⟩ := exists_minimalCycle_of_walk (fun t => (s t).1) (fun t => φ (s t).1)
    (fun t => hφ.2 _) (fun t => by rw [hsucc]; exact hf1 _) (fun t => by rw [hsucc]; exact hf2 _)
    (fun t h5 => hf2 (s t) (by rw [← hsucc]; exact congrArg φ h5))
  exact h ⟨N, c, hc⟩

/-- A matching without minimal cycles is optimal for the men for a suitable profile. -/
theorem NoMinimalCycle.menOptimalRationalizable (h : NoMinimalCycle X) :
    MenOptimalRationalizable X := by
  classical
  obtain ⟨φ, hφ⟩ := ((theorem_10_9 X).2
    (by rintro ⟨N, -, c, -, hc, -⟩; exact h ⟨N, c, hc⟩)).exists_orientation
  obtain ⟨eM, heM⟩ := exists_injective_nat M
  obtain ⟨eW, heW⟩ := exists_injective_nat W
  refine ⟨fun m => rankPref (rowRank φ m) eW, fun w => rankPref (colRank φ w) eM,
    ⟨fun m => rankPref_isStrictPreference _ heW, fun w => rankPref_isStrictPreference _ heM⟩,
      hφ.isStable eW eM, fun Y hY hs m w => ?_⟩
  by_cases hall : ∀ w', 0 < X m w' → rankPref (rowRank φ m) eW w' w
  · calc ∑ w' with rankPref (rowRank φ m) eW w' w, Y m w' ≤ ∑ w', Y m w' :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ w', X m w' := (hY.1 m).symm
      _ = ∑ w' with rankPref (rowRank φ m) eW w' w, X m w' := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun w' _ hw' => ?_).symm
          by_contra h0
          exact hw' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall w' (Nat.pos_of_ne_zero h0)⟩)
  · push Not at hall
    obtain ⟨w0, hw0, hnot⟩ := hall
    have hlt := rankPref_strict (strictPart_of_not (rankPref_isStrictPreference (rowRank φ m) heW)
      hnot)
    have h0 := rowRank_eq hφ ⟨(m, w0), hw0⟩
    have hw : 0 < X m w := by
      by_contra h1
      rw [rowRank_eq_zero h1] at hlt
      rcases h0 with h0 | h0 <;> have := h0.2.1 <;> simp only at this <;> omega
    have htwo : ∀ w', w' ≠ w0 → 0 < X m w' → φ ⟨(m, w0), hw0⟩ = Sum.inl m →
        rowRank φ m w' = 2 := by
      intro w' hne hw' h1
      rcases rowRank_eq hφ ⟨(m, w'), hw'⟩ with h2 | h2
      · exact absurd (congrArg (fun q => q.1.2) (hφ.1 (h2.1.trans h1.symm))) hne
      · exact h2.2.1
    have hw2 : rowRank φ m w = 2 := by
      rcases h0 with h0 | h0
      · exact htwo w hlt.2 hw h0.1
      · have h1 := h0.2.1
        simp only at h1
        rcases rowRank_eq hφ ⟨(m, w), hw⟩ with h2 | h2
        · have := h2.2.1
          simp only at this
          omega
        · exact h2.2.1
    refine Finset.sum_le_sum fun w' hw' => ?_
    have h1 := (Finset.mem_filter.1 hw').2
    have h2 : 2 ≤ rowRank φ m w' := by
      by_contra hcon
      have h3 : rowRank φ m w' < rowRank φ m w := by omega
      exact (rankPref_of_lt (e := eW) h3).2 h1
    have h3 : 0 < X m w' := by
      by_contra h4
      rw [rowRank_eq_zero h4] at h2
      omega
    refine le_of_noMinimalCycle h hφ hY hs ⟨(m, w'), h3⟩ ?_
    rcases rowRank_eq hφ ⟨(m, w'), h3⟩ with h4 | h4
    · have := h4.2.1
      simp only at this
      omega
    · exact h4.1

/-- Rationalizability with transfers treats the two sides alike. -/
theorem transferRationalizable_swap :
    TransferRationalizable (fun w m => X m w) ↔ TransferRationalizable X := by
  constructor
  · rintro ⟨α, h⟩
    refine ⟨fun m w => α w m, fun Y hY hne => ?_⟩
    have := h (fun w m => Y m w) ⟨hY.2, hY.1⟩ fun h' => hne (funext fun m => funext fun w =>
      congrFun (congrFun h' w) m)
    rw [Finset.sum_comm] at this
    rwa [Finset.sum_comm (f := fun w m => α w m * (X m w : ℝ))] at this
  · rintro ⟨α, h⟩
    refine ⟨fun w m => α m w, fun Y hY hne => ?_⟩
    have := h (fun m w => Y w m) ⟨hY.2, hY.1⟩ fun h' => hne (funext fun w => funext fun m =>
      congrFun (congrFun h' m) w)
    rw [Finset.sum_comm] at this
    rwa [Finset.sum_comm (f := fun m w => α m w * (X m w : ℝ))] at this

/-- Optimality for the women is optimality for the men after exchanging the two sides. -/
theorem womenOptimalRationalizable_iff_swap :
    WomenOptimalRationalizable X ↔ MenOptimalRationalizable (fun w m => X m w) := by
  have hst : ∀ (RM : M → W → W → Prop) (RW : W → M → M → Prop) (Y : M → W → ℕ),
      IsStableMatching RM RW Y ↔ IsStableMatching RW RM (fun w m => Y m w) := by
    intro RM RW Y
    constructor
    · rintro h w m ⟨w', m', h1, h2, h3, h4⟩
      exact h m w ⟨m', w', h2, h1, h4, h3⟩
    · rintro h m w ⟨m', w', h1, h2, h3, h4⟩
      exact h w m ⟨w', m', h2, h1, h4, h3⟩
  constructor
  · rintro ⟨RM, RW, hP, hs, h⟩
    exact ⟨RW, RM, ⟨hP.2, hP.1⟩, (hst _ _ _).1 hs, fun Y hY hYs =>
      h (fun m w => Y w m) ⟨hY.2, hY.1⟩ ((hst _ _ _).2 hYs)⟩
  · rintro ⟨RW, RM, hP, hs, h⟩
    exact ⟨RM, RW, ⟨hP.2, hP.1⟩, (hst _ _ _).2 hs, fun Y hY hYs =>
      h (fun w m => Y m w) ⟨hY.2, hY.1⟩ ((hst _ _ _).1 hYs)⟩

/-- **Matchings with transfers** (Chambers-Echenique, p. 157; Echenique, Lee, Shum and Yenmez): the
following are equivalent: the graph of `X` has no minimal cycle; `X` is rationalizable with
transfers; `X` is rationalizable as stable and optimal for the men; `X` is rationalizable as stable
and optimal for the women. -/
theorem claim_10_5_transfers (X : M → W → ℕ) :
    [NoMinimalCycle X, TransferRationalizable X, MenOptimalRationalizable X,
      WomenOptimalRationalizable X].TFAE := by
  tfae_have 1 ↔ 2 := ⟨fun h => h.transferRationalizable, fun h => h.noMinimalCycle⟩
  tfae_have 1 ↔ 3 := ⟨fun h => h.menOptimalRationalizable, fun h => h.noMinimalCycle⟩
  tfae_have 2 ↔ 4 := by
    rw [womenOptimalRationalizable_iff_swap, ← transferRationalizable_swap]
    exact ⟨fun h => h.noMinimalCycle.menOptimalRationalizable,
      fun h => h.noMinimalCycle.transferRationalizable⟩
  tfae_finish

/-- Two types on each side, all pairs matched. -/
def squareMatching : Fin 2 → Fin 2 → ℕ := fun _ _ => 1

/-- The cycle of `squareMatching`. -/
def squareCycle : ZMod 4 → MatchVertex squareMatching :=
  ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 0), by decide⟩]

/-- The notions with transfers are strictly stronger than stable-rationalizability: with two types
on each side and all pairs matched there is one minimal cycle, so that the matching is
stable-rationalizable but not rationalizable with transfers. -/
theorem claim_10_5_transfers_strict :
    StableRationalizable squareMatching ∧ ¬ TransferRationalizable squareMatching := by
  constructor
  · refine stableRationalizable_iff_orientation.2
      ⟨fun p => if p.1.1 = p.1.2 then Sum.inl p.1.1 else Sum.inr p.1.2, ?_, ?_⟩
    · decide
    · unfold IsEnd
      decide
  · intro h
    refine h.noMinimalCycle ⟨4, squareCycle, ?_⟩
    rw [minimalCycle_iff_chordless]
    refine ⟨le_rfl, by decide, ?_⟩
    unfold matchGraph
    decide

/-- A concrete matching that is rationalizable with transfers: every type of men is matched to one
type of women. -/
theorem claim_10_5_transfers_instance :
    TransferRationalizable (fun (m w : Fin 2) => if m = w then 1 else 0) := by
  refine NoMinimalCycle.transferRationalizable ?_
  rintro ⟨N, c, hc⟩
  have h := (hc.2.1.2 0)
  have h1 : ∀ p : MatchVertex (fun (m w : Fin 2) => if m = w then 1 else 0), p.1.1 = p.1.2 := by
    decide
  obtain ⟨hne, h | h⟩ := h
  · exact hne (Subtype.ext (Prod.ext h (by rw [← h1, ← h1, h])))
  · exact hne (Subtype.ext (Prod.ext (by rw [h1, h1, h]) h))

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maximizing the Nash product: first-order conditions without derivatives

Chambers and Echenique, *Revealed Preference Theory*, §12.2.1, pp. 182-183: the first step in the
proof of Proposition 12.2. For concave, strictly increasing utilities that need not be
differentiable, a division `x` that gives every agent more than the disagreement point maximizes the
Nash product iff there are supergradients `μ i` of `u i` at `x i` for which the ratio of `μ i` to
the gain `u i (x i) - u i (d i)` is the same for all agents. The proof compares the slopes of
chords. The maximizer is then unique.
-/

namespace CE.Games

variable {ι : Type*} [Fintype ι]

/-- `μ` is a supergradient at `p` of the function `f` on the nonnegative half-line. -/
def IsHalfLineSupergradient (f : ℝ → ℝ) (p μ : ℝ) : Prop := ∀ z, 0 ≤ z → f z ≤ f p + μ * (z - p)

/-- `x` maximizes the Nash product for the disagreement point `d` among the divisions of at most
`∑ i, x i` that give every agent at least the disagreement outcome. -/
def MaximizesNashProduct (u : ι → ℝ → ℝ) (d x : ι → ℝ) : Prop :=
  ∀ y : ι → ℝ, (∀ i, d i ≤ y i) → ∑ i, y i ≤ ∑ i, x i →
    ∏ i, (u i (y i) - u i (d i)) ≤ ∏ i, (u i (x i) - u i (d i))

/-- A number between two sets of numbers. -/
theorem exists_separating {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : ∃ c, (∀ a ∈ A, a ≤ c) ∧ ∀ b ∈ B, c ≤ b := by
  obtain ⟨b0, hb0⟩ := hB
  exact ⟨sSup A, fun a ha => le_csSup ⟨b0, fun a ha => h a ha b0 hb0⟩ ha,
    fun b hb => csSup_le hA fun a ha => h a ha b hb⟩

/-- A concave function on the half-line has a supergradient at every positive point. -/
theorem exists_halfLineSupergradient {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {p : ℝ}
    (hp : 0 < p) : ∃ μ, IsHalfLineSupergradient f p μ := by
  obtain ⟨c, h1, h2⟩ := exists_separating
    (A := {r | ∃ z, p < z ∧ r = (f z - f p) / (z - p)})
    (B := {r | ∃ z, 0 ≤ z ∧ z < p ∧ r = (f p - f z) / (p - z)})
    ⟨_, p + 1, by linarith, rfl⟩ ⟨_, 0, le_rfl, hp, rfl⟩ (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨t, ht, htp, rfl⟩
      exact hf.slope_anti_adjacent ht (Set.mem_Ici.2 (hp.trans hz).le) htp hz)
  refine ⟨c, fun z hz => ?_⟩
  rcases lt_trichotomy z p with h | rfl | h
  · have := h2 _ ⟨z, hz, h, rfl⟩
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := h1 _ ⟨z, h, rfl⟩
    rw [div_le_iff₀ (by linarith)] at this
    linarith

/-- A supergradient of a strictly increasing function is positive. -/
theorem IsHalfLineSupergradient.pos {f : ℝ → ℝ} {p μ : ℝ} (h : IsHalfLineSupergradient f p μ)
    (hf : StrictMonoOn f (Set.Ici 0)) (hp : 0 ≤ p) : 0 < μ := by
  have h1 := h (p + 1) (by linarith)
  have h2 := hf (Set.mem_Ici.2 hp) (Set.mem_Ici.2 (by linarith : 0 ≤ p + 1)) (by linarith)
  linarith

/-- On a chord a concave function lies above the chord. -/
theorem chord_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {p q e : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (he : 0 ≤ e) (he1 : e ≤ 1) :
    f p + e * (f q - f p) ≤ f (p + e * (q - p)) := by
  have := hf.2 (Set.mem_Ici.2 hp) (Set.mem_Ici.2 hq) (sub_nonneg.2 he1) he (by ring)
  simp only [smul_eq_mul] at this
  rw [show p + e * (q - p) = (1 - e) * p + e * q by ring]
  linarith

/-- **Sufficiency of the first-order conditions, with uniqueness.** If supergradients at `x` are
proportional to the utility gains, then every other feasible division has a smaller Nash product. -/
theorem nashProduct_lt {u : ι → ℝ → ℝ} {d x μ : ι → ℝ}
    (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0)) (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i)
    (hμ : ∀ i, IsHalfLineSupergradient (u i) (x i) (μ i))
    (heq : ∀ i j, μ i / (u i (x i) - u i (d i)) = μ j / (u j (x j) - u j (d j)))
    {y : ι → ℝ} (hy : ∀ i, d i ≤ y i) (hsum : ∑ i, y i ≤ ∑ i, x i) (hne : y ≠ x) :
    ∏ i, (u i (y i) - u i (d i)) < ∏ i, (u i (x i) - u i (d i)) := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hne
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i =>
    sub_pos.2 (hu i (hd i) ((hd i).trans (hx i).le) (hx i))
  set c := μ i0 / (u i0 (x i0) - u i0 (d i0)) with hc
  have hc0 : 0 < c := div_pos ((hμ i0).pos (hu i0) ((hd i0).trans (hx i0).le)) (hG i0)
  have hμc : ∀ i, μ i = c * (u i (x i) - u i (d i)) := fun i =>
    (div_eq_iff (hG i).ne').1 (heq i i0)
  have hle : ∀ i, u i (y i) - u i (d i) ≤
      (u i (x i) - u i (d i)) * (1 + c * (y i - x i)) := by
    intro i
    have h1 := hμ i (y i) ((hd i).trans (hy i))
    rw [hμc i] at h1
    linarith
  have h0 : ∀ i, 0 ≤ u i (y i) - u i (d i) := fun i =>
    sub_nonneg.2 ((hu i).monotoneOn (hd i) ((hd i).trans (hy i)) (hy i))
  have h1 : ∀ i, 0 ≤ 1 + c * (y i - x i) := fun i =>
    nonneg_of_mul_nonneg_right ((h0 i).trans (hle i)) (hG i)
  have hP : 0 < ∏ i, (u i (x i) - u i (d i)) := Finset.prod_pos fun i _ => hG i
  have h2 : ∏ i, (1 + c * (y i - x i)) < 1 := by
    have h3 : Real.exp (∑ i, c * (y i - x i)) ≤ 1 := by
      rw [Real.exp_le_one_iff, ← Finset.mul_sum, Finset.sum_sub_distrib]
      exact mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)
    refine lt_of_lt_of_le ?_ h3
    rw [Real.exp_sum]
    by_cases hz : ∃ i, 1 + c * (y i - x i) = 0
    · obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      exact Finset.prod_pos fun i _ => Real.exp_pos _
    · push Not at hz
      refine Finset.prod_lt_prod₀ (fun i _ => lt_of_le_of_ne (h1 i) (hz i).symm)
        (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
      · rw [add_comm]
        exact Real.add_one_le_exp _
      · rw [add_comm]
        exact Real.add_one_lt_exp (mul_ne_zero hc0.ne' (sub_ne_zero.2 hi0))
  calc ∏ i, (u i (y i) - u i (d i))
      ≤ ∏ i, ((u i (x i) - u i (d i)) * (1 + c * (y i - x i))) :=
        Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => hle i
    _ = (∏ i, (u i (x i) - u i (d i))) * ∏ i, (1 + c * (y i - x i)) := Finset.prod_mul_distrib
    _ < (∏ i, (u i (x i) - u i (d i))) * 1 := mul_lt_mul_of_pos_left h2 hP
    _ = _ := mul_one _

/-- Moving a small amount from agent `j` to agent `i` cannot raise the Nash product: the slope of a
chord of `u i` above `x i`, relative to the gain of `i`, is at most the slope of a chord of `u j`
below `x j`, relative to the gain of `j`. -/
theorem MaximizesNashProduct.slope_le {u : ι → ℝ → ℝ} {d x : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) (hmax : MaximizesNashProduct u d x) {i j : ι}
    {z t : ℝ} (hz : x i < z) (ht : 0 ≤ t) (htx : t < x j) :
    (u i z - u i (x i)) / (z - x i) / (u i (x i) - u i (d i)) ≤
      (u j (x j) - u j t) / (x j - t) / (u j (x j) - u j (d j)) := by
  classical
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hd i).trans (hx i).le
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i => sub_pos.2 (hu i (hd i) (hx0 i) (hx i))
  by_cases hij : i = j
  · subst hij
    exact div_le_div_of_nonneg_right
      ((hcu i).slope_anti_adjacent ht (Set.mem_Ici.2 ((hx0 i).trans hz.le)) htx hz) (hG i).le
  set a := (u i z - u i (x i)) / (z - x i) with ha
  set b := (u j (x j) - u j t) / (x j - t) with hb
  have ha0 : 0 < a := div_pos (sub_pos.2 (hu i (hx0 i) ((hx0 i).trans hz.le) hz)) (by linarith)
  have hb0 : 0 < b := div_pos (sub_pos.2 (hu j ht (hx0 j) htx)) (by linarith)
  rw [div_le_div_iff₀ (hG i) (hG j)]
  by_contra hcon
  push Not at hcon
  set Gi := u i (x i) - u i (d i) with hGi
  set Gj := u j (x j) - u j (d j) with hGj
  have hgap : 0 < a * Gj - b * Gi := by linarith
  obtain ⟨e, he0, he⟩ : ∃ e, 0 < e ∧ e ≤ z - x i ∧ e ≤ x j - t ∧ e ≤ x j - d j ∧
      e < (a * Gj - b * Gi) / (a * b) := by
    refine ⟨min (min (z - x i) (x j - t)) (min (x j - d j) ((a * Gj - b * Gi) / (a * b) / 2)), ?_,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · have h1 : 0 < (a * Gj - b * Gi) / (a * b) := div_pos hgap (mul_pos ha0 hb0)
      have h2 := hx j
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith
    · have h1 : 0 < (a * Gj - b * Gi) / (a * b) := div_pos hgap (mul_pos ha0 hb0)
      refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) ?_
      linarith
  obtain ⟨he1, he2, he3, he4⟩ := he
  rw [lt_div_iff₀ (mul_pos ha0 hb0)] at he4
  have hzx : 0 < z - x i := by linarith
  have hxt : 0 < x j - t := by linarith
  have hi : u i (x i) + a * e ≤ u i (x i + e) := by
    have := chord_le (hcu i) (hx0 i) ((hx0 i).trans hz.le) (div_nonneg he0.le hzx.le)
      ((div_le_one hzx).2 he1)
    rw [div_mul_cancel₀ _ hzx.ne'] at this
    calc u i (x i) + a * e = u i (x i) + e / (z - x i) * (u i z - u i (x i)) := by rw [ha]; ring
      _ ≤ _ := this
  have hj : u j (x j) - b * e ≤ u j (x j - e) := by
    have := chord_le (hcu j) (hx0 j) ht (div_nonneg he0.le hxt.le) ((div_le_one hxt).2 he2)
    rw [show x j + e / (x j - t) * (t - x j) = x j - e by field_simp; ring] at this
    calc u j (x j) - b * e = u j (x j) + e / (x j - t) * (u j t - u j (x j)) := by rw [hb]; ring
      _ ≤ _ := this
  let y : ι → ℝ := Function.update (Function.update x i (x i + e)) j (x j - e)
  have hyj : y j = x j - e := Function.update_self _ _ _
  have hyi : y i = x i + e := by
    simp only [y]
    rw [Function.update_of_ne hij, Function.update_self]
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k h1 h2 => by
    simp only [y]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hsplit : ∀ {R : Type} [CommMonoid R] (f : ι → R),
      ∏ k, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro R _ f
    rw [Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  have hsplit' : ∀ f : ι → ℝ,
      ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, y k = x k := fun k hk => by
    have h1 := Finset.mem_erase.1 hk
    exact hyk k (Finset.mem_erase.1 h1.2).1 h1.1
  have hle := hmax y (fun k => by
    by_cases h1 : k = j
    · rw [h1, hyj]; linarith
    by_cases h2 : k = i
    · rw [h2, hyi]; linarith [hx i]
    rw [hyk k h2 h1]
    exact (hx k).le) (by
      rw [hsplit' y, hsplit' x, hyi, hyj, Finset.sum_congr rfl hrest]
      linarith)
  rw [hsplit fun k => u k (y k) - u k (d k), hsplit fun k => u k (x k) - u k (d k), hyi, hyj,
    Finset.prod_congr rfl fun k hk => by rw [hrest k hk], ← mul_assoc, ← mul_assoc] at hle
  have hle' := le_of_mul_le_mul_right hle (Finset.prod_pos fun k _ => hG k)
  have h1 : Gi + a * e ≤ u i (x i + e) - u i (d i) := by rw [hGi]; linarith
  have h2 : Gj - b * e ≤ u j (x j - e) - u j (d j) := by rw [hGj]; linarith
  have h3 : 0 ≤ u j (x j - e) - u j (d j) :=
    sub_nonneg.2 ((hu j).monotoneOn (hd j) (Set.mem_Ici.2 (by linarith [hd j])) (by linarith))
  have h4 : (Gi + a * e) * (Gj - b * e) ≤ Gi * Gj :=
    calc (Gi + a * e) * (Gj - b * e) ≤ (Gi + a * e) * (u j (x j - e) - u j (d j)) :=
          mul_le_mul_of_nonneg_left h2 (by have := hG i; positivity)
      _ ≤ (u i (x i + e) - u i (d i)) * (u j (x j - e) - u j (d j)) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := hle'
  have h5 : (Gi + a * e) * (Gj - b * e) = Gi * Gj + e * (a * Gj - b * Gi - e * (a * b)) := by ring
  have h6 : 0 < e * (a * Gj - b * Gi - e * (a * b)) := mul_pos he0 (by linarith)
  linarith

/-- **First step of the proof of Proposition 12.2** (pp. 182-183): for concave and strictly
increasing utilities, a division `x ≫ d ≥ 0` maximizes the Nash product iff there are supergradients
`μ i` of `u i` at `x i` whose ratios to the utility gains coincide. No differentiability is
assumed. -/
theorem claim_12_2_first_order {u : ι → ℝ → ℝ} {d x : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) :
    MaximizesNashProduct u d x ↔ ∃ μ : ι → ℝ, (∀ i, IsHalfLineSupergradient (u i) (x i) (μ i)) ∧
      ∀ i j, μ i / (u i (x i) - u i (d i)) = μ j / (u j (x j) - u j (d j)) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hd i).trans (hx i).le
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i => sub_pos.2 (hu i (hd i) (hx0 i) (hx i))
  constructor
  · intro hmax
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨fun _ => 0, fun i => (h.false i).elim, fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i0⟩ := h
      obtain ⟨c, h1, h2⟩ := exists_separating
        (A := {r | ∃ i z, x i < z ∧
          r = (u i z - u i (x i)) / (z - x i) / (u i (x i) - u i (d i))})
        (B := {r | ∃ j t, 0 ≤ t ∧ t < x j ∧
          r = (u j (x j) - u j t) / (x j - t) / (u j (x j) - u j (d j))})
        ⟨_, i0, x i0 + 1, by linarith, rfl⟩ ⟨_, i0, 0, le_rfl, (hd i0).trans_lt (hx i0), rfl⟩ (by
          rintro _ ⟨i, z, hz, rfl⟩ _ ⟨j, t, ht, htx, rfl⟩
          exact hmax.slope_le hcu hu hd hx hz ht htx)
      refine ⟨fun i => c * (u i (x i) - u i (d i)), fun i z hz => ?_, fun i j => ?_⟩
      · rcases lt_trichotomy z (x i) with h | rfl | h
        · have := h2 _ ⟨i, z, hz, h, rfl⟩
          rw [le_div_iff₀ (hG i), le_div_iff₀ (by linarith)] at this
          linarith
        · simp
        · have := h1 _ ⟨i, z, h, rfl⟩
          rw [div_le_iff₀ (hG i), div_le_iff₀ (by linarith)] at this
          linarith
      · rw [mul_div_cancel_right₀ _ (hG i).ne', mul_div_cancel_right₀ _ (hG j).ne']
  · rintro ⟨μ, hμ, heq⟩ y hy hsum
    by_cases hne : y = x
    · rw [hne]
    · exact (nashProduct_lt hu hd hx hμ heq hy hsum hne).le

/-- The maximizer of the Nash product is unique, p. 183. -/
theorem claim_12_2_unique_maximizer {u : ι → ℝ → ℝ} {d x y : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) (hmax : MaximizesNashProduct u d x)
    (hy : ∀ i, d i ≤ y i) (hsum : ∑ i, y i ≤ ∑ i, x i)
    (heq : ∏ i, (u i (x i) - u i (d i)) ≤ ∏ i, (u i (y i) - u i (d i))) : y = x := by
  obtain ⟨μ, hμ, h⟩ := (claim_12_2_first_order hcu hu hd hx).1 hmax
  by_contra hne
  exact absurd (nashProduct_lt hu hd hx hμ h hy hsum hne) (not_lt.2 heq)

/-- **The weighted sum in the proof** (p. 183): `x` maximizes the Nash product iff it maximizes the
sum of the utilities weighted by `λ j = ∏_{i ≠ j} (u i (x i) - u i (d i))`. -/
theorem claim_12_2_weighted_sum [DecidableEq ι] {u : ι → ℝ → ℝ} {d x : ι → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, d i < x i) :
    MaximizesNashProduct u d x ↔ ∀ y : ι → ℝ, (∀ i, d i ≤ y i) → ∑ i, y i ≤ ∑ i, x i →
      ∑ j, (∏ i ∈ Finset.univ.erase j, (u i (x i) - u i (d i))) * u j (y j) ≤
        ∑ j, (∏ i ∈ Finset.univ.erase j, (u i (x i) - u i (d i))) * u j (x j) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hd i).trans (hx i).le
  have hG : ∀ i, 0 < u i (x i) - u i (d i) := fun i => sub_pos.2 (hu i (hd i) (hx0 i) (hx i))
  set P := ∏ i, (u i (x i) - u i (d i)) with hPdef
  have hP : 0 < P := Finset.prod_pos fun i _ => hG i
  have hlam : ∀ j, ∏ i ∈ Finset.univ.erase j, (u i (x i) - u i (d i)) =
      P / (u j (x j) - u j (d j)) := fun j => by
    rw [eq_div_iff (hG j).ne', mul_comm]
    exact Finset.mul_prod_erase _ (fun i => u i (x i) - u i (d i)) (Finset.mem_univ j)
  simp only [hlam]
  constructor
  · intro hmax y hy hsum
    obtain ⟨μ, hμ, heq⟩ := (claim_12_2_first_order hcu hu hd hx).1 hmax
    cases isEmpty_or_nonempty ι with
    | inl h => simp
    | inr h =>
      obtain ⟨i0⟩ := h
      set c := μ i0 / (u i0 (x i0) - u i0 (d i0)) with hc
      have hc0 : 0 < c := div_pos ((hμ i0).pos (hu i0) (hx0 i0)) (hG i0)
      have hterm : ∀ j, P / (u j (x j) - u j (d j)) * u j (y j) ≤
          P / (u j (x j) - u j (d j)) * u j (x j) + P * c * (y j - x j) := by
        intro j
        have h1 := hμ j (y j) ((hd j).trans (hy j))
        rw [(div_eq_iff (hG j).ne').1 (heq j i0)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hP (hG j)).le
        refine h2.trans (le_of_eq ?_)
        have := (hG j).ne'
        rw [mul_add]
        congr 1
        rw [← hc]
        field_simp
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have : P * c * (∑ i, y i - ∑ i, x i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hP hc0).le (by linarith)
      linarith
  · intro h y hy hsum
    have h1 := h y hy hsum
    have h0 : ∀ i, 0 ≤ u i (y i) - u i (d i) := fun i =>
      sub_nonneg.2 ((hu i).monotoneOn (hd i) ((hd i).trans (hy i)) (hy i))
    have h2 : ∑ i, ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1) ≤ 0 := by
      have h3 : P * ∑ i, ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1) =
          ∑ j, P / (u j (x j) - u j (d j)) * u j (y j) -
            ∑ j, P / (u j (x j) - u j (d j)) * u j (x j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hG i).ne'
        field_simp
        ring
      by_contra hcon
      have := mul_pos hP (not_le.1 hcon)
      rw [h3] at this
      linarith
    have h4 : ∏ i, ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i))) ≤ 1 := by
      calc _ ≤ ∏ i, Real.exp ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1) :=
            Finset.prod_le_prod₀ (fun i _ => div_nonneg (h0 i) (hG i).le) fun i _ => by
              have := Real.add_one_le_exp
                ((u i (y i) - u i (d i)) / (u i (x i) - u i (d i)) - 1)
              linarith
        _ ≤ 1 := by rw [← Real.exp_sum, Real.exp_le_one_iff]; exact h2
    rw [Finset.prod_div_distrib, div_le_one hP] at h4
    exact h4

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 12.2: Nash bargaining with varying disagreement points

Chambers and Echenique, *Revealed Preference Theory*, §12.2.1, pp. 181-183. A dataset consists of
divisions `x k` and disagreement points `d k`, `x k ≫ d k ≥ 0`. It is Nash bargaining
rationalizable if every `x k` maximizes the Nash product at `d k` for one profile of concave,
strictly increasing utilities.

`proposition_12_2` characterizes these datasets by a finite system of polynomial equations and
inequalities. The proposition is false as printed (`proposition_12_2_printed_false`), and stays
false after the misprinted inequality `z < z'` is turned round
(`proposition_12_2_printed_false_values`): the marginal utilities at `x k i` must be allowed to
depend on the observation `k` and not only on the value `x k i`, since a concave function has
several supergradients at a kink. "Monotonic" has to mean strictly increasing
(`claim_12_2_weakly_monotonic_trivial`, `claim_12_2_weakly_monotonic_printed_false`).
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- A dataset is Nash bargaining rationalizable, p. 182, with strictly increasing utilities. -/
def NashBargainingRationalizable (x d : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) ∧ (∀ i, StrictMonoOn (u i) (Set.Ici 0)) ∧
    ∀ k, MaximizesNashProduct u (d k) (x k)

/-- The same notion with weakly increasing utilities. -/
def WeaklyNashBargainingRationalizable (x d : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) ∧ (∀ i, MonotoneOn (u i) (Set.Ici 0)) ∧
    ∀ k, MaximizesNashProduct u (d k) (x k)

/-- The amounts of money of agent `i` that occur in the data: `x k i` and `d k i`. -/
def bargainingPoint (x d : κ → ι → ℝ) (i : ι) : κ ⊕ κ → ℝ :=
  Sum.elim (fun k => x k i) (fun k => d k i)

omit [Fintype ι] in
/-- The system of Proposition 12.2, corrected: numbers `U i a` and `M i a` for every agent `i` and
every occurrence `a` of an amount in the data (`4 |N| K` unknowns). `Sum.inl k` stands for `x k i`,
`Sum.inr k` for `d k i`. The utility levels depend only on the value of the amount, by the last
inequalities. -/
def BargainingSystem (x d : κ → ι → ℝ) : Prop :=
  ∃ U M : ι → κ ⊕ κ → ℝ,
    (∀ i j k, M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) =
      M j (Sum.inl k) / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
    ∀ i a b, (bargainingPoint x d i b < bargainingPoint x d i a → 0 < U i a - U i b) ∧
      U i a - U i b ≤ M i b * (bargainingPoint x d i a - bargainingPoint x d i b)

omit [Fintype ι] in
/-- The system as printed on p. 182: `U i` and `M i` are functions of the amount, and `U i` is
decreasing. -/
def PrintedBargainingSystem (x d : κ → ι → ℝ) : Prop :=
  ∃ U M : ι → ℝ → ℝ,
    (∀ i j k, M i (x k i) / (U i (x k i) - U i (d k i)) =
      M j (x k j) / (U j (x k j) - U j (d k j))) ∧
    ∀ i, ∀ z ∈ Set.range (bargainingPoint x d i), ∀ z' ∈ Set.range (bargainingPoint x d i),
      (z < z' → 0 < U i z - U i z') ∧ U i z - U i z' ≤ M i z' * (z - z')

omit [Fintype ι] in
/-- The printed system with the inequality `z < z'` turned round, still with marginal utilities that
are functions of the amount. -/
def ValueBargainingSystem (x d : κ → ι → ℝ) : Prop :=
  ∃ U M : ι → ℝ → ℝ,
    (∀ i j k, M i (x k i) / (U i (x k i) - U i (d k i)) =
      M j (x k j) / (U j (x k j) - U j (d k j))) ∧
    ∀ i, ∀ z ∈ Set.range (bargainingPoint x d i), ∀ z' ∈ Set.range (bargainingPoint x d i),
      (z' < z → 0 < U i z - U i z') ∧ U i z - U i z' ≤ M i z' * (z - z')

/-- At finitely many nonnegative points the inequalities of a supergradient can be satisfied also at
the end point `0`, where a concave function may have no supergradient. -/
theorem exists_finite_supergradient {J : Type*} [Finite J] {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) {q : J → ℝ} (hq : ∀ a, 0 ≤ q a) {p : ℝ} (hp : 0 ≤ p) :
    ∃ μ, ∀ a, f (q a) - f p ≤ μ * (q a - p) := by
  have := Fintype.ofFinite J
  rcases hp.eq_or_lt with rfl | hp
  · refine ⟨∑ a, |f (q a) - f 0| / q a, fun a => ?_⟩
    rcases (hq a).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 : |f (q a) - f 0| / q a ≤ ∑ a, |f (q a) - f 0| / q a :=
        Finset.single_le_sum (f := fun a => |f (q a) - f 0| / q a)
          (fun a _ => div_nonneg (abs_nonneg _) (hq a)) (Finset.mem_univ a)
      rw [div_le_iff₀ h] at h1
      rw [sub_zero]
      exact (le_abs_self _).trans h1
  · obtain ⟨μ, hμ⟩ := exists_halfLineSupergradient hf hp
    exact ⟨μ, fun a => by linarith [hμ (q a) (hq a)]⟩

omit [Fintype ι] in
/-- Every amount in the data is nonnegative. -/
theorem bargainingPoint_nonneg {x d : κ → ι → ℝ} (hd : ∀ k i, 0 ≤ d k i)
    (hx : ∀ k i, d k i < x k i) (i : ι) (a : κ ⊕ κ) : 0 ≤ bargainingPoint x d i a := by
  cases a with
  | inl k => exact (hd k i).trans (hx k i).le
  | inr k => exact hd k i

omit [Fintype ι] in
/-- The number `M i a` is positive unless `a` is the largest amount of agent `i`. -/
theorem system_marginal_pos_of_lt {x d : κ → ι → ℝ} {U M : ι → κ ⊕ κ → ℝ}
    (h : ∀ i a b, (bargainingPoint x d i b < bargainingPoint x d i a → 0 < U i a - U i b) ∧
      U i a - U i b ≤ M i b * (bargainingPoint x d i a - bargainingPoint x d i b)) {i : ι}
    {a b : κ ⊕ κ} (hab : bargainingPoint x d i b < bargainingPoint x d i a) : 0 < M i b :=
  pos_of_mul_pos_left (((h i a b).1 hab).trans_le (h i a b).2) (sub_pos.2 hab).le

omit [Fintype ι] in
/-- The system does not say that the numbers `M` are positive, and they need not be: at an
observation that gives every agent the largest amount in the data they may be zero or negative. A
solution can always be replaced by one with positive numbers. -/
theorem BargainingSystem.exists_pos [Finite ι] [Finite κ] {x d : κ → ι → ℝ}
    (hx : ∀ k i, d k i < x k i) (h : BargainingSystem x d) : ∃ U M : ι → κ ⊕ κ → ℝ,
      (∀ i j k, M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) =
        M j (Sum.inl k) / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
      (∀ i a b, (bargainingPoint x d i b < bargainingPoint x d i a → 0 < U i a - U i b) ∧
        U i a - U i b ≤ M i b * (bargainingPoint x d i a - bargainingPoint x d i b)) ∧
      ∀ i a, 0 < M i a := by
  obtain ⟨U, M, heq, hsys⟩ := h
  have hG : ∀ i k, 0 < U i (Sum.inl k) - U i (Sum.inr k) := fun i k =>
    (hsys i (Sum.inl k) (Sum.inr k)).1 (hx k i)
  have hex : ∀ k, ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
      (∀ i j, m i / (U i (Sum.inl k) - U i (Sum.inr k)) =
        m j / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
      ∀ i a, U i a - U i (Sum.inl k) ≤
        m i * (bargainingPoint x d i a - bargainingPoint x d i (Sum.inl k)) := by
    intro k
    by_cases hpos : ∃ i, 0 < M i (Sum.inl k)
    · obtain ⟨i0, hi0⟩ := hpos
      refine ⟨fun i => M i (Sum.inl k), fun i => ?_, fun i j => heq i j k,
        fun i a => (hsys i a (Sum.inl k)).2⟩
      have := div_pos hi0 (hG i0 k)
      rw [heq i0 i k] at this
      exact (div_pos_iff_of_pos_right (hG i k)).1 this
    · push Not at hpos
      have hev : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ q : ι × (κ ⊕ κ),
          bargainingPoint x d q.1 q.2 < bargainingPoint x d q.1 (Sum.inl k) →
          c < (U q.1 (Sum.inl k) - U q.1 q.2) / ((U q.1 (Sum.inl k) - U q.1 (Sum.inr k)) *
            (bargainingPoint x d q.1 (Sum.inl k) - bargainingPoint x d q.1 q.2)) := by
        refine Filter.eventually_all.2 fun q => ?_
        by_cases hq : bargainingPoint x d q.1 q.2 < bargainingPoint x d q.1 (Sum.inl k)
        · have := div_pos ((hsys q.1 _ _).1 hq) (mul_pos (hG q.1 k) (sub_pos.2 hq))
          filter_upwards [Ioo_mem_nhdsGT this] with c hc _
          exact hc.2
        · exact Filter.Eventually.of_forall fun c h => absurd h hq
      obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
      refine ⟨fun i => c * (U i (Sum.inl k) - U i (Sum.inr k)),
        fun i => mul_pos hc0 (hG i k), fun i j => ?_, fun i a => ?_⟩
      · rw [mul_div_cancel_right₀ _ (hG i k).ne', mul_div_cancel_right₀ _ (hG j k).ne']
      · rcases lt_trichotomy (bargainingPoint x d i a) (bargainingPoint x d i (Sum.inl k))
          with hlt | hlt | hlt
        · have h1 := hc (i, a) hlt
          rw [lt_div_iff₀ (mul_pos (hG i k) (sub_pos.2 hlt))] at h1
          simp only at h1
          linarith
        · have h1 := (hsys i a (Sum.inl k)).2
          rw [hlt, sub_self, mul_zero] at h1 ⊢
          exact h1
        · exact absurd (system_marginal_pos_of_lt hsys hlt) (not_lt.2 (hpos i))
  choose m h1 h2 h3 using hex
  refine ⟨U, fun i => Sum.elim (fun k => m k i) (fun k => M i (Sum.inr k)), fun i j k => h2 k i j,
    fun i a b => ⟨(hsys i a b).1, ?_⟩, fun i a => ?_⟩
  · cases b with
    | inl k => exact h3 k i a
    | inr k => exact (hsys i a (Sum.inr k)).2
  · cases a with
    | inl k => exact h1 k i
    | inr k => exact system_marginal_pos_of_lt hsys (a := Sum.inl k) (b := Sum.inr k) (hx k i)

/-- **The utilities constructed from a solution** (p. 183): the lower envelope of finitely many
increasing affine functions is concave and strictly increasing, takes the prescribed values, and
has the prescribed supergradients. -/
theorem exists_envelope {J : Type*} [Finite J] [Nonempty J] {q U M : J → ℝ} (hM : ∀ a, 0 < M a)
    (h : ∀ a b, U a - U b ≤ M b * (q a - q b)) :
    ∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ StrictMono f ∧ (∀ a, f (q a) = U a) ∧
      ∀ a z, f z ≤ U a + M a * (z - q a) := by
  have := Fintype.ofFinite J
  let f : ℝ → ℝ := fun z => Finset.univ.inf' Finset.univ_nonempty fun a => U a + M a * (z - q a)
  have hle : ∀ a z, f z ≤ U a + M a * (z - q a) := fun a z =>
    Finset.inf'_le (fun a => U a + M a * (z - q a)) (Finset.mem_univ a)
  refine ⟨f, ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩, fun y z hyz => ?_, fun a => ?_, hle⟩
  · refine Finset.le_inf' _ _ fun a _ => ?_
    simp only [smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hle a y) hs
    have h2 := mul_le_mul_of_nonneg_left (hle a z) ht
    calc s * f y + t * f z ≤ s * (U a + M a * (y - q a)) + t * (U a + M a * (z - q a)) :=
          add_le_add h1 h2
      _ = (s + t) * U a + M a * (s * y + t * z - (s + t) * q a) := by ring
      _ = _ := by rw [hst]; ring
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun a => U a + M a * (z - q a)
    have h1 : f z = U a + M a * (z - q a) := ha
    rw [h1]
    refine (hle a y).trans_lt ?_
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hyz (q a)) (hM a)
    linarith
  · refine le_antisymm ((hle a (q a)).trans (by simp)) (Finset.le_inf' _ _ fun b _ => ?_)
    linarith [h a b]

/-- **Proposition 12.2** (Chambers-Echenique, p. 182), corrected: a finite dataset with
`x k ≫ d k ≥ 0` is Nash bargaining rationalizable, by concave and strictly increasing utilities, iff
the polynomial system `BargainingSystem` has a solution. -/
theorem proposition_12_2 [Finite κ] {x d : κ → ι → ℝ} (hd : ∀ k i, 0 ≤ d k i)
    (hx : ∀ k i, d k i < x k i) : NashBargainingRationalizable x d ↔ BargainingSystem x d := by
  constructor
  · rintro ⟨u, hcu, hu, hmax⟩
    have hfoc := fun k => (claim_12_2_first_order hcu hu (hd k) (hx k)).1 (hmax k)
    choose μ hμ heq using hfoc
    have hfin : ∀ i k, ∃ m, ∀ a : κ ⊕ κ, u i (bargainingPoint x d i a) - u i (d k i) ≤
        m * (bargainingPoint x d i a - d k i) := fun i k =>
      exists_finite_supergradient (hcu i) (bargainingPoint_nonneg hd hx i) (hd k i)
    choose m hm using hfin
    refine ⟨fun i a => u i (bargainingPoint x d i a),
      fun i => Sum.elim (fun k => μ k i) (fun k => m i k), fun i j k => heq k i j,
        fun i a b => ⟨fun hab => ?_, ?_⟩⟩
    · exact sub_pos.2 (hu i (bargainingPoint_nonneg hd hx i b) (bargainingPoint_nonneg hd hx i a)
        hab)
    · cases b with
      | inl k =>
        have := hμ k i _ (bargainingPoint_nonneg hd hx i a)
        simp only [Sum.elim_inl, bargainingPoint] at this ⊢
        linarith
      | inr k => exact hm i k a
  · intro hsol
    obtain ⟨U, M, heq, h, hpos⟩ := hsol.exists_pos hx
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨fun _ z => z, fun i => concaveOn_id (convex_Ici 0),
        fun i => strictMono_id.strictMonoOn _, fun k => (hκ.false k).elim⟩
    · choose u h1 h2 h3 h4 using fun i => exists_envelope (q := bargainingPoint x d i)
        (hpos i) fun a b => (h i a b).2
      have hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i) := fun i =>
        (h1 i).subset (Set.subset_univ _) (convex_Ici 0)
      have hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0) := fun i => (h2 i).strictMonoOn _
      refine ⟨u, hcu, hu, fun k => (claim_12_2_first_order hcu hu (hd k) (hx k)).2
        ⟨fun i => M i (Sum.inl k), fun i z _ => ?_, fun i j => ?_⟩⟩
      · have e1 : u i (x k i) = U i (Sum.inl k) := h3 i (Sum.inl k)
        rw [e1]
        exact h4 i (Sum.inl k) z
      · have e1 : ∀ i, u i (x k i) = U i (Sum.inl k) := fun i => h3 i (Sum.inl k)
        have e2 : ∀ i, u i (d k i) = U i (Sum.inr k) := fun i => h3 i (Sum.inr k)
        rw [e1, e1, e2, e2]
        exact heq i j k

/-- The utility of the counterexamples: slope `1` up to `1` and slope `1/4` afterwards. -/
noncomputable def kinkedUtility (z : ℝ) : ℝ := min z (3 / 4 + z / 4)

theorem kinkedUtility_concave : ConcaveOn ℝ (Set.Ici 0) kinkedUtility := by
  refine ⟨convex_Ici 0, fun y _ z _ s t hs ht hst => ?_⟩
  simp only [kinkedUtility, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left y (3 / 4 + y / 4)) hs
  have h2 := mul_le_mul_of_nonneg_left (min_le_right y (3 / 4 + y / 4)) hs
  have h3 := mul_le_mul_of_nonneg_left (min_le_left z (3 / 4 + z / 4)) ht
  have h4 := mul_le_mul_of_nonneg_left (min_le_right z (3 / 4 + z / 4)) ht
  refine le_min (by linarith) ?_
  have : (3 : ℝ) / 4 = s * (3 / 4) + t * (3 / 4) := by rw [← add_mul, hst, one_mul]
  linarith

theorem kinkedUtility_strictMono : StrictMono kinkedUtility := by
  intro y z hyz
  exact lt_min ((min_le_left _ _).trans_lt hyz) ((min_le_right _ _).trans_lt (by linarith))

/-- At the kink every number between `1/4` and `1` is a supergradient. -/
theorem kinkedUtility_supergradient {μ : ℝ} (h1 : 1 / 4 ≤ μ) (h2 : μ ≤ 1) :
    IsHalfLineSupergradient kinkedUtility 1 μ := by
  intro z _
  have h0 : kinkedUtility 1 = 1 := by unfold kinkedUtility; norm_num
  rw [h0]
  rcases le_total z 1 with h | h
  · refine (min_le_left _ _).trans ?_
    nlinarith
  · refine (min_le_right _ _).trans ?_
    nlinarith

/-- The divisions of the counterexample: `(1, 1)` twice, and `(2, 2)`. -/
def kinkDivision : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![2, 2]]

/-- The disagreement points of the counterexample: `(0, 0)`, `(0, 1/2)` and `(0, 0)`. -/
noncomputable def kinkDisagreement : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 1 / 2], ![0, 0]]

/-- The data of the counterexample satisfy the assumptions on a dataset. -/
theorem kink_data : (∀ k i, 0 ≤ kinkDisagreement k i) ∧
    ∀ k i, kinkDisagreement k i < kinkDivision k i := by
  constructor <;> intro k i <;> fin_cases k <;> fin_cases i <;>
    norm_num [kinkDisagreement, kinkDivision]

/-- The data of the counterexample are Nash bargaining rationalizable. This is also a concrete
instance of the assumptions of `proposition_12_2`. -/
theorem kink_rationalizable : NashBargainingRationalizable kinkDivision kinkDisagreement := by
  refine ⟨fun _ => kinkedUtility, fun _ => kinkedUtility_concave,
    fun _ => kinkedUtility_strictMono.strictMonoOn _, fun k => ?_⟩
  refine (claim_12_2_first_order (fun _ => kinkedUtility_concave)
    (fun _ => kinkedUtility_strictMono.strictMonoOn _) (kink_data.1 k) (kink_data.2 k)).2 ?_
  have h1 : kinkedUtility 1 = 1 := by unfold kinkedUtility; norm_num
  have h0 : kinkedUtility 0 = 0 := by unfold kinkedUtility; norm_num
  have h2 : kinkedUtility (1 / 2) = 1 / 2 := by unfold kinkedUtility; norm_num
  have h3 : kinkedUtility 2 = 5 / 4 := by unfold kinkedUtility; norm_num
  have h4 : IsHalfLineSupergradient kinkedUtility 2 (1 / 4) := by
    intro z _
    rw [h3]
    refine (min_le_right _ _).trans ?_
    linarith
  fin_cases k
  · refine ⟨![1, 1], fun i => ?_, fun i j => ?_⟩
    · have := kinkedUtility_supergradient (μ := 1) (by norm_num) le_rfl
      fin_cases i <;> exact this
    · fin_cases i <;> fin_cases j <;> simp [kinkDivision, kinkDisagreement]
  · refine ⟨![1, 1 / 2], fun i => ?_, fun i j => ?_⟩
    · have e1 := kinkedUtility_supergradient (μ := 1) (by norm_num) le_rfl
      have e2 := kinkedUtility_supergradient (μ := 1 / 2) (by norm_num) (by norm_num)
      fin_cases i
      · exact e1
      · exact e2
    · have h2' : kinkedUtility 2⁻¹ = 2⁻¹ := by simpa using h2
      fin_cases i <;> fin_cases j <;> simp [kinkDivision, kinkDisagreement, h0, h1, h2'] <;>
        norm_num
  · refine ⟨![1 / 4, 1 / 4], fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> exact h4
    · fin_cases i <;> fin_cases j <;> simp [kinkDivision, kinkDisagreement]

/-- With marginal utilities that are functions of the amount only, the equalities for the first two
observations of the counterexample would give agent 2 the same utility at `0` and at `1/2`. -/
theorem kink_no_value_solution {U M : Fin 2 → ℝ → ℝ}
    (heq : ∀ i j k, M i (kinkDivision k i) /
      (U i (kinkDivision k i) - U i (kinkDisagreement k i)) =
        M j (kinkDivision k j) / (U j (kinkDivision k j) - U j (kinkDisagreement k j)))
    (hM : M 1 1 ≠ 0) (h0 : U 1 1 - U 1 0 ≠ 0) (h1 : U 1 1 - U 1 (1 / 2) ≠ 0) :
    U 1 0 = U 1 (1 / 2) := by
  have e1 := heq 0 1 0
  have e2 := heq 0 1 1
  simp only [kinkDivision, kinkDisagreement, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  have e3 := e1.symm.trans e2
  rw [div_eq_div_iff h0 h1] at e3
  have := mul_left_cancel₀ hM e3
  linarith

/-- The amounts `0`, `1/2`, `1` and `2` occur in the data of agent 2 in the counterexample. -/
theorem kink_points : (0 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) ∧
    (1 / 2 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) ∧
      (1 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) ∧
        (2 : ℝ) ∈ Set.range (bargainingPoint kinkDivision kinkDisagreement 1) :=
  ⟨⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩, ⟨Sum.inl 0, rfl⟩, ⟨Sum.inl 2, rfl⟩⟩

/-- **Proposition 12.2 is false as printed.** -/
theorem proposition_12_2_printed_false :
    ¬ ∀ x d : Fin 3 → Fin 2 → ℝ, (∀ k i, 0 ≤ d k i) → (∀ k i, d k i < x k i) →
      (NashBargainingRationalizable x d ↔ PrintedBargainingSystem x d) := by
  intro h
  obtain ⟨U, M, heq, hsys⟩ := (h _ _ kink_data.1 kink_data.2).1 kink_rationalizable
  obtain ⟨p0, p1, p2, -⟩ := kink_points
  have h1 := (hsys 1 0 p0 1 p2).1 one_pos
  have h2 := (hsys 1 (1 / 2) p1 1 p2).1 (by norm_num)
  have h3 := (hsys 1 0 p0 (1 / 2) p1).1 (by norm_num)
  have h4 := (hsys 1 0 p0 1 p2).2
  have := kink_no_value_solution heq (fun h => by rw [h] at h4; linarith) (by linarith)
    (by linarith)
  linarith

/-- **Proposition 12.2 stays false when only the misprinted inequality is corrected**: the marginal
utilities must depend on the observation. (The third observation makes the marginal utility of agent
2 at `1` positive.) -/
theorem proposition_12_2_printed_false_values :
    ¬ ∀ x d : Fin 3 → Fin 2 → ℝ, (∀ k i, 0 ≤ d k i) → (∀ k i, d k i < x k i) →
      (NashBargainingRationalizable x d ↔ ValueBargainingSystem x d) := by
  intro h
  obtain ⟨U, M, heq, hsys⟩ := (h _ _ kink_data.1 kink_data.2).1 kink_rationalizable
  obtain ⟨p0, p1, p2, p3⟩ := kink_points
  have h1 := (hsys 1 1 p2 0 p0).1 one_pos
  have h2 := (hsys 1 1 p2 (1 / 2) p1).1 (by norm_num)
  have h3 := (hsys 1 (1 / 2) p1 0 p0).1 (by norm_num)
  have h4 := (hsys 1 2 p3 1 p2).2
  have h5 := (hsys 1 2 p3 1 p2).1 (by norm_num)
  have := kink_no_value_solution heq (fun h => by rw [h] at h4; linarith) (by linarith)
    (by linarith)
  linarith

omit [Fintype ι] in
/-- A solution of the system with values is a solution of the corrected system, so that the test
with values is sufficient but not necessary. -/
theorem ValueBargainingSystem.bargainingSystem {x d : κ → ι → ℝ} (h : ValueBargainingSystem x d) :
    BargainingSystem x d := by
  obtain ⟨U, M, h1, h2⟩ := h
  exact ⟨fun i a => U i (bargainingPoint x d i a), fun i a => M i (bargainingPoint x d i a), h1,
    fun i a b => h2 i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩⟩

/-- The numbers `M` in a solution of the system can be negative: one observation, `(1, 1)` with
disagreement point `(0, 0)`. -/
theorem claim_12_2_marginal_can_be_negative : ∃ U M : Fin 2 → Fin 1 ⊕ Fin 1 → ℝ,
    (∀ i j k, M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) =
      M j (Sum.inl k) / (U j (Sum.inl k) - U j (Sum.inr k))) ∧
    (∀ i a b, (bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i b <
        bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i a → 0 < U i a - U i b) ∧
      U i a - U i b ≤ M i b * (bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i a -
        bargainingPoint (fun _ _ => 1) (fun _ _ => 0) i b)) ∧
    ∀ i k, M i (Sum.inl k) < 0 := by
  refine ⟨fun _ => Sum.elim (fun _ => 1) (fun _ => 0), fun _ => Sum.elim (fun _ => -1) (fun _ => 1),
    fun _ _ _ => rfl, ?_, fun _ _ => by simp⟩
  rintro i (a | a) (b | b) <;> norm_num [bargainingPoint]

/-- With weakly increasing utilities every dataset is rationalizable, by constant utilities. -/
theorem claim_12_2_weakly_monotonic_trivial [Nonempty ι] (x d : κ → ι → ℝ) :
    WeaklyNashBargainingRationalizable x d :=
  ⟨fun _ _ => 0, fun _ => concaveOn_const 0 (convex_Ici 0), fun _ => monotoneOn_const,
    fun _ _ _ _ => by simp⟩

/-- Two divisions, `(1, 2)` and `(2, 1)`, with the same disagreement point `0`, are not
rationalizable. -/
theorem claim_12_2_not_rationalizable :
    ¬ BargainingSystem (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) := by
  intro hsol
  have hx : ∀ k i, (0 : ℝ) < (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) k i := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num
  obtain ⟨U, M, heq, hsys, hM⟩ := hsol.exists_pos hx
  have key : ∀ i k l, bargainingPoint (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) (fun _ _ => 0) i
      (Sum.inl k) < bargainingPoint ![![1, 2], ![2, 1]] (fun _ _ => 0) i (Sum.inl l) →
        M i (Sum.inl l) / (U i (Sum.inl l) - U i (Sum.inr l)) <
          M i (Sum.inl k) / (U i (Sum.inl k) - U i (Sum.inr k)) := by
    intro i k l hkl
    have h1 := (hsys i (Sum.inl l) (Sum.inl k)).1 hkl
    have h2 := (hsys i (Sum.inl l) (Sum.inl k)).2
    have h3 := (hsys i (Sum.inl k) (Sum.inl l)).2
    have h4 := (hsys i (Sum.inr k) (Sum.inr l)).2
    have h5 := (hsys i (Sum.inr l) (Sum.inr k)).2
    have h6 : 0 < U i (Sum.inl k) - U i (Sum.inr k) := (hsys i _ _).1 (hx k i)
    have h7 : 0 < U i (Sum.inl l) - U i (Sum.inr l) := (hsys i _ _).1 (hx l i)
    have h0 : ∀ k : Fin 2, bargainingPoint (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
        (fun _ _ => 0) i (Sum.inr k) = 0 := fun _ => rfl
    rw [h0, h0, sub_zero, mul_zero] at h4 h5
    have h8 : M i (Sum.inl l) ≤ M i (Sum.inl k) := by
      refine le_of_mul_le_mul_right ?_ (sub_pos.2 hkl)
      linarith
    exact (div_le_div_of_nonneg_right h8 h7.le).trans_lt
      (div_lt_div_of_pos_left (hM i (Sum.inl k)) h6 (by linarith))
  have k1 := key 0 0 1 (by norm_num [bargainingPoint])
  have k2 := key 1 1 0 (by norm_num [bargainingPoint])
  rw [heq 0 1 0, heq 0 1 1] at k1
  exact lt_asymm k1 k2

/-- Hence even the corrected system does not characterize rationalizability by weakly increasing
utilities: "monotonic" on p. 182 must mean strictly increasing. -/
theorem claim_12_2_weakly_monotonic_printed_false :
    ¬ ∀ x d : Fin 2 → Fin 2 → ℝ, (∀ k i, 0 ≤ d k i) → (∀ k i, d k i < x k i) →
      (WeaklyNashBargainingRationalizable x d ↔ BargainingSystem x d) := by
  intro h
  refine claim_12_2_not_rationalizable ((h _ _ (fun _ _ => le_rfl) fun k i => ?_).1
    (claim_12_2_weakly_monotonic_trivial _ _))
  fin_cases k <;> fin_cases i <;> norm_num

/-- **"Because `f` is strictly convex"** (p. 182) is wrong: the product of two positive numbers is
not even a convex function. -/
theorem claim_12_2_product_not_convex :
    ¬ ConvexOn ℝ {y : Fin 2 → ℝ | ∀ i, 0 < y i} fun y => ∏ i, y i := by
  intro h
  have := h.2 (x := ![1, 3]) (y := ![3, 1]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp [Fin.prod_univ_two] at this
  norm_num at this

/-- What the proof needs: the product of positive numbers is strictly quasiconcave. -/
theorem claim_12_2_product_strictQuasiconcave :
    CE.Foundations.StrictQuasiconcaveOn {y : ι → ℝ | ∀ i, 0 < y i} fun y => ∏ i, y i := by
  have hmix : ∀ {a b t : ℝ}, 0 < a → 0 < b → 0 < t → t < 1 → 0 < t * a + (1 - t) * b := by
    intro a b t ha hb ht ht1
    have := mul_pos ht ha
    have := mul_pos (sub_pos.2 ht1) hb
    linarith
  refine ⟨fun y hy z hz s t hs ht hst i => ?_, fun y hy z hz hne t ht ht1 => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · have : t = 1 := by linarith
      simpa [this] using hz i
    · have h1 := mul_pos hs' (hy i)
      have h2 := mul_nonneg ht (hz i).le
      linarith
  · obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hne
    have hpy : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
    have hpz : 0 < ∏ i, z i := Finset.prod_pos fun i _ => hz i
    have hw : ∀ i, 0 < (t • y + (1 - t) • z) i := fun i => hmix (hy i) (hz i) ht ht1
    have hpw : 0 < ∏ i, (t • y + (1 - t) • z) i := Finset.prod_pos fun i _ => hw i
    have hlog : t * Real.log (∏ i, y i) + (1 - t) * Real.log (∏ i, z i) <
        Real.log (∏ i, (t • y + (1 - t) • z) i) := by
      rw [Real.log_prod (fun i _ => (hy i).ne'), Real.log_prod (fun i _ => (hz i).ne'),
        Real.log_prod (fun i _ => (hw i).ne'), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
      · exact strictConcaveOn_log_Ioi.concaveOn.2 (hy i) (hz i) ht.le (sub_pos.2 ht1).le (by ring)
      · exact strictConcaveOn_log_Ioi.2 (hy i0) (hz i0) hi0 ht (sub_pos.2 ht1) (by ring)
    rw [min_lt_iff]
    by_contra hcon
    push Not at hcon
    have h1 := Real.log_le_log hpw hcon.1
    have h2 := Real.log_le_log hpw hcon.2
    have h3 := mul_le_mul_of_nonneg_left h1 ht.le
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 ht1).le
    linarith

/-- The set of utility gains from divisions of `m`, p. 182, with "the sum of the `x i` equals `m`"
as printed. -/
def UtilityGainsExact (u : ι → ℝ → ℝ) (d : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  {v | ∃ y : ι → ℝ, (∀ i, d i ≤ y i) ∧ ∑ i, y i = m ∧ ∀ i, v i = u i (y i) - u i (d i)}

/-- The set of utility gains from divisions of at most `m`. -/
def UtilityGains (u : ι → ℝ → ℝ) (d : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  {v | ∃ y : ι → ℝ, (∀ i, d i ≤ y i) ∧ ∑ i, y i ≤ m ∧ ∀ i, v i = u i (y i) - u i (d i)}

/-- **"Since `𝒰` is convex"** (p. 182) is wrong for the printed set, in which the whole amount is
distributed: with the utility `kinkedUtility` for both agents and `m = 2` the set contains
`(5/4, 0)` and `(0, 5/4)` but not their midpoint. -/
theorem claim_12_2_gains_not_convex :
    ¬ Convex ℝ (UtilityGainsExact (fun _ : Fin 2 => kinkedUtility) 0 2) := by
  have h0 : kinkedUtility 0 = 0 := by unfold kinkedUtility; norm_num
  have h2 : kinkedUtility 2 = 5 / 4 := by unfold kinkedUtility; norm_num
  intro h
  have := h (x := ![5 / 4, 0]) (y := ![0, 5 / 4])
    ⟨![2, 0], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two],
      fun i => by fin_cases i <;> simp [h0, h2]⟩
    ⟨![0, 2], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two],
      fun i => by fin_cases i <;> simp [h0, h2]⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨y, hy, hs, hv⟩ := this
  rw [Fin.sum_univ_two] at hs
  have h58 : kinkedUtility (5 / 8) = 5 / 8 := by unfold kinkedUtility; norm_num
  have hy' : ∀ i, y i = 5 / 8 := by
    intro i
    refine kinkedUtility_strictMono.injective ?_
    have := hv i
    simp only [Pi.zero_apply, h0, sub_zero] at this
    rw [h58, ← this]
    fin_cases i <;> norm_num
  rw [hy', hy'] at hs
  norm_num at hs

/-- With "at most `m`" and continuous utilities the set of utility gains is convex. -/
theorem claim_12_2_gains_convex {u : ι → ℝ → ℝ} {d : ι → ℝ} {m : ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hcont : ∀ i, ContinuousOn (u i) (Set.Ici 0)) (hd : ∀ i, 0 ≤ d i) :
    Convex ℝ (UtilityGains u d m) := by
  rintro v ⟨y, hy, hys, hyv⟩ w ⟨z, hz, hzs, hzw⟩ s t hs ht hst
  have hy0 : ∀ i, 0 ≤ y i := fun i => (hd i).trans (hy i)
  have hz0 : ∀ i, 0 ≤ z i := fun i => (hd i).trans (hz i)
  have hdm : ∀ i, d i ≤ s * y i + t * z i := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (hy i) hs
    have h2 := mul_le_mul_of_nonneg_left (hz i) ht
    have h3 : s * d i + t * d i = d i := by rw [← add_mul, hst, one_mul]
    linarith
  have hex : ∀ i, ∃ q, d i ≤ q ∧ q ≤ s * y i + t * z i ∧
      u i q = u i (d i) + (s * v i + t * w i) := by
    intro i
    have h1 := (hcu i).2 (hy0 i) (hz0 i) hs ht hst
    simp only [smul_eq_mul] at h1
    have h2 : 0 ≤ s * v i := mul_nonneg hs (by
      rw [hyv]; exact sub_nonneg.2 ((hu i).monotoneOn (hd i) (hy0 i) (hy i)))
    have h3 : 0 ≤ t * w i := mul_nonneg ht (by
      rw [hzw]; exact sub_nonneg.2 ((hu i).monotoneOn (hd i) (hz0 i) (hz i)))
    have h4 : u i (d i) + (s * v i + t * w i) = s * u i (y i) + t * u i (z i) := by
      rw [hyv, hzw]
      have : s * u i (d i) + t * u i (d i) = u i (d i) := by rw [← add_mul, hst, one_mul]
      linarith
    obtain ⟨q, hq, hq'⟩ := intermediate_value_Icc (hdm i)
      ((hcont i).mono fun r hr => (hd i).trans hr.1)
      (show u i (d i) + (s * v i + t * w i) ∈ Set.Icc _ _ from
        ⟨by linarith, by rw [h4]; exact h1⟩)
    exact ⟨q, hq.1, hq.2, hq'⟩
  choose q h1 h2 h3 using hex
  refine ⟨q, h1, (Finset.sum_le_sum fun i _ => h2 i).trans ?_, fun i => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc s * ∑ i, y i + t * ∑ i, z i ≤ s * m + t * m :=
          add_le_add (mul_le_mul_of_nonneg_left hys hs) (mul_le_mul_of_nonneg_left hzs ht)
      _ = m := by rw [← add_mul, hst, one_mul]
  · rw [h3]
    simp

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Division of money among several agents: definitions and necessity of comonotonicity

Chambers and Echenique, *Revealed Preference Theory*, §10.3, pp. 149-151. Finitely many agents
divide an amount of money; the disagreement point is `0` for all agents and all observations.

* `IsBargainingUtility`: strictly increasing, strictly concave utilities with `u 0 = 0` and infinite
  slope at `0`. "Smooth" is read as: continuous on `[0, ∞)` and continuously differentiable on
  `(0, ∞)`, which is what the construction in the book gives.
* `IsBargainingTransform`: the functions `g : [0, ∞) → ℝ ∪ {-∞}` of the book, as functions with
  values in the extended reals; `SmoothTransform` is their smoothness on `(0, ∞)`.
* `Comonotonic`, `GRationalizable`, `MaxminRationalizable`, and for reference
  `UtilitarianRationalizable` and `NashRationalizable`.

Proved here: `g`-rationalizable data (`g` smooth) and maxmin rationalizable data are comonotonic,
which the book derives "from the first-order conditions"; the argument has to treat shares equal to
`0` and the value `g 0 = -∞` separately.
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- The set `B(m, d)` of divisions of at most `m` that give every agent at least the disagreement
outcome, p. 150. -/
def divisionSet (m : ℝ) (d : ι → ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ m ∧ ∀ i, d i ≤ y i}

omit [Fintype ι] in
/-- Comonotonic data, p. 151. -/
def Comonotonic (x : κ → ι → ℝ) : Prop :=
  (∀ i j k l, x k i < x l i → x k j < x l j) ∧ ∀ i j k, x k i = 0 ↔ x k j = 0

/-- The utilities admitted in the definition of `g`-rationalizability, p. 150. -/
structure IsBargainingUtility (u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  strictMono : StrictMonoOn u (Set.Ici 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u
  continuousOn : ContinuousOn u (Set.Ici 0)
  smooth : ContDiffOn ℝ 1 u (Set.Ioi 0)
  inada : Filter.Tendsto (deriv u) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

/-- A strictly increasing concave function `g : [0, ∞) → ℝ ∪ {-∞}`, p. 150. -/
structure IsBargainingTransform (g : ℝ → EReal) : Prop where
  strictMono : StrictMonoOn g (Set.Ici 0)
  ne_top : ∀ z, 0 ≤ z → g z ≠ ⊤
  concave : ∀ y z, 0 ≤ y → 0 ≤ z → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (a : EReal) * g y + (b : EReal) * g z ≤ g (a * y + b * z)

/-- `g` is smooth on `(0, ∞)`, where it is finite. -/
def SmoothTransform (g : ℝ → EReal) : Prop := ContDiffOn ℝ 1 (fun z => (g z).toReal) (Set.Ioi 0)

/-- `g`-rationalizable data, p. 150. -/
def GRationalizable (g : ℝ → EReal) (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
    ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x k i))

/-- Maxmin rationalizable data, pp. 150-151. -/
def MaxminRationalizable [Nonempty ι] (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, StrictMonoOn (u i) (Set.Ici 0) ∧ StrictConcaveOn ℝ (Set.Ici 0) (u i) ∧
    u i 0 = 0) ∧ ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0,
      Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => u i (x k i)

/-- Data rationalizable by the utilitarian theory: the sum of the utilities is maximal. -/
def UtilitarianRationalizable (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
    ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, u i (y i) ≤ ∑ i, u i (x k i)

/-- Data rationalizable by the Nash bargaining theory: the Nash product is maximal. -/
def NashRationalizable (x : κ → ι → ℝ) : Prop :=
  ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
    ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∏ i, u i (y i) ≤ ∏ i, u i (x k i)

/-- **"Take the disagreement outcome to be zero"**, p. 150: with a fixed disagreement point `d ≥ 0`,
divisions of `m` that respect `d` are the divisions of the surplus `m - ∑ i, d i`, shifted by `d`.
-/
theorem claim_10_3_normalization {m : ℝ} {d y : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    y ∈ divisionSet m d ↔ (fun i => y i - d i) ∈ divisionSet (m - ∑ i, d i) 0 := by
  simp only [divisionSet, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Pi.zero_apply]
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨fun i => sub_nonneg.2 (h3 i), by linarith, fun i => sub_nonneg.2 (h3 i)⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨fun i => (hd i).trans (sub_nonneg.1 (h1 i)), by linarith, fun i => sub_nonneg.1 (h1 i)⟩

omit [Fintype ι] in
/-- A finite sum of real numbers, computed in the extended reals. -/
theorem ereal_coe_sum (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Moving `e` from agent `j` to agent `i`. -/
theorem exists_transfer {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {i j : ι} (hij : i ≠ j) {e : ℝ}
    (hi : 0 ≤ x i + e) (hj : 0 ≤ x j - e) : ∃ y ∈ divisionSet (∑ i, x i) 0, y i = x i + e ∧
      y j = x j - e ∧ ∀ k, k ≠ i → k ≠ j → y k = x k := by
  classical
  let y : ι → ℝ := Function.update (Function.update x i (x i + e)) j (x j - e)
  have hyj : y j = x j - e := Function.update_self _ _ _
  have hyi : y i = x i + e := by
    simp only [y]
    rw [Function.update_of_ne hij, Function.update_self]
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k h1 h2 => by
    simp only [y]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have h0 : ∀ k, 0 ≤ y k := fun k => by
    by_cases h1 : k = j
    · rw [h1, hyj]; exact hj
    by_cases h2 : k = i
    · rw [h2, hyi]; exact hi
    rw [hyk k h2 h1]; exact hx k
  refine ⟨y, ⟨h0, le_of_eq ?_, h0⟩, hyi, hyj, hyk⟩
  have hsplit : ∀ f : ι → ℝ,
      ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  rw [hsplit y, hsplit x, hyi, hyj, Finset.sum_congr rfl fun k hk => ?_]
  · ring
  · have h1 := Finset.mem_erase.1 hk
    exact hyk k (Finset.mem_erase.1 h1.2).1 h1.1

/-- If a sum over agents is maximal among all divisions, a transfer between two agents does not
raise the sum of their two terms. -/
theorem transfer_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {S : ι → ℝ → ℝ} {P : ℝ → Prop}
    (hP : ∀ i, P (x i))
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0, (∀ i, P (y i)) → ∑ i, S i (y i) ≤ ∑ i, S i (x i))
    {i j : ι} (hij : i ≠ j) {e : ℝ} (hi : 0 ≤ x i + e) (hj : 0 ≤ x j - e) (hPi : P (x i + e))
    (hPj : P (x j - e)) : S i (x i + e) + S j (x j - e) ≤ S i (x i) + S j (x j) := by
  classical
  obtain ⟨y, hy, hyi, hyj, hyk⟩ := exists_transfer hx hij hi hj
  have h1 := hmax y hy fun k => by
    by_cases h1 : k = j
    · rw [h1, hyj]; exact hPj
    by_cases h2 : k = i
    · rw [h2, hyi]; exact hPi
    rw [hyk k h2 h1]; exact hP k
  have hsplit : ∀ f : ι → ℝ,
      ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  rw [hsplit fun k => S k (y k), hsplit fun k => S k (x k), hyi, hyj,
    Finset.sum_congr rfl fun k hk => by
      rw [hyk k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]] at h1
  linarith

/-- `g` is finite except possibly at `0`. -/
theorem IsBargainingTransform.coe_toReal {g : ℝ → EReal} (hg : IsBargainingTransform g) {z : ℝ}
    (hz : 0 ≤ z) (h : g z ≠ ⊥) : ((g z).toReal : EReal) = g z :=
  EReal.coe_toReal (hg.ne_top z hz) h

theorem IsBargainingTransform.ne_bot {g : ℝ → EReal} (hg : IsBargainingTransform g) {z : ℝ}
    (hz : 0 < z) : g z ≠ ⊥ :=
  (bot_le.trans_lt (hg.strictMono Set.self_mem_Ici (Set.mem_Ici.2 hz.le) hz)).ne'

/-- The real-valued part of `g` is strictly increasing where `g` is finite. -/
theorem IsBargainingTransform.toReal_lt {g : ℝ → EReal} (hg : IsBargainingTransform g) {y z : ℝ}
    (hy : 0 ≤ y) (h : g y ≠ ⊥) (hyz : y < z) : (g y).toReal < (g z).toReal := by
  have h1 := hg.strictMono (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (hy.trans hyz.le)) hyz
  rw [← hg.coe_toReal hy h, ← hg.coe_toReal (hy.trans hyz.le) (hg.ne_bot (hy.trans_lt hyz))] at h1
  exact EReal.coe_lt_coe_iff.1 h1

/-- The real-valued part of `g` is concave on every convex set where `g` is finite. -/
theorem IsBargainingTransform.toReal_concaveOn {g : ℝ → EReal} (hg : IsBargainingTransform g)
    {s : Set ℝ} (hs : Convex ℝ s) (h0 : ∀ z ∈ s, 0 ≤ z) (h : ∀ z ∈ s, g z ≠ ⊥) :
    ConcaveOn ℝ s fun z => (g z).toReal := by
  refine ⟨hs, fun y hy z hz a b ha hb hab => ?_⟩
  have h1 := hg.concave y z (h0 y hy) (h0 z hz) a b ha hb hab
  have hm := hs hy hz ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  rw [← hg.coe_toReal (h0 y hy) (h y hy), ← hg.coe_toReal (h0 z hz) (h z hz),
    ← hg.coe_toReal (h0 _ hm) (h _ hm)] at h1
  exact_mod_cast h1

/-- Utilities are positive at positive amounts. -/
theorem IsBargainingUtility.pos {u : ℝ → ℝ} (hu : IsBargainingUtility u) {z : ℝ} (hz : 0 < z) :
    0 < u z := by
  have := hu.strictMono Set.self_mem_Ici (Set.mem_Ici.2 hz.le) hz
  rwa [hu.zero] at this

theorem IsBargainingUtility.nonneg {u : ℝ → ℝ} (hu : IsBargainingUtility u) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ u z := by
  rcases hz.eq_or_lt with rfl | h
  · exact hu.zero.ge
  · exact (hu.pos h).le

theorem IsBargainingUtility.differentiableAt {u : ℝ → ℝ} (hu : IsBargainingUtility u) {z : ℝ}
    (hz : 0 < z) : DifferentiableAt ℝ u z :=
  (hu.smooth.contDiffAt (Ioi_mem_nhds hz)).differentiableAt one_ne_zero

/-- By the Inada condition the average slope from `0` is arbitrarily large near `0`. -/
theorem IsBargainingUtility.exists_steep {u : ℝ → ℝ} (hu : IsBargainingUtility u) (K : ℝ) :
    ∃ r > 0, ∀ e, 0 < e → e < r → K * e ≤ u e := by
  have h := hu.inada.eventually_ge_atTop K
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨r, hr, fun e he her => ?_⟩
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope u he
    (hu.continuousOn.mono fun z hz => hz.1)
    fun z hz => (hu.differentiableAt hz.1).differentiableWithinAt
  have h1 : K ≤ deriv u c := hr' ⟨hc.1, hc.2.trans her⟩
  rw [hc', hu.zero, sub_zero, sub_zero, le_div_iff₀ he] at h1
  exact h1

/-- **Interior shares**: if a positive amount is divided so as to maximize `∑ i, g (u i (x i))`,
every agent receives a positive share. If `g 0 = -∞` this holds because positive divisions have a
finite sum; if `g 0` is finite, by the Inada conditions. -/
theorem shares_pos {g : ℝ → EReal} (hg : IsBargainingTransform g) {u : ι → ℝ → ℝ}
    (hu : ∀ i, IsBargainingUtility (u i)) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : 0 < ∑ i, x i)
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0, ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x i))) (i : ι) :
    0 < x i := by
  classical
  by_contra hcon
  have hxi : x i = 0 := le_antisymm (not_lt.1 hcon) (hx i)
  by_cases hbot : g 0 = ⊥
  · have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    have hq : 0 < (∑ i, x i) / Fintype.card ι := div_pos hm hn
    have h1 := hmax (fun _ => (∑ i, x i) / Fintype.card ι) ⟨fun _ => hq.le, by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hn.ne'],
        fun _ => hq.le⟩
    rw [← Finset.add_sum_erase _ (fun i => g (u i (x i))) (Finset.mem_univ i), hxi, (hu i).zero,
      hbot, EReal.bot_add, le_bot_iff] at h1
    have h2 : ∑ j, g (u j ((∑ i, x i) / Fintype.card ι)) =
        ((∑ j, (g (u j ((∑ i, x i) / Fintype.card ι))).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (hg.coe_toReal ((hu j).pos hq).le (hg.ne_bot ((hu j).pos hq))).symm
    rw [h2] at h1
    exact EReal.coe_ne_bot _ h1
  · have hfin : ∀ z, 0 ≤ z → g z ≠ ⊥ := fun z hz => by
      rcases hz.eq_or_lt with rfl | h
      · exact hbot
      · exact hg.ne_bot h
    let G : ℝ → ℝ := fun z => (g z).toReal
    have hGc : ConcaveOn ℝ (Set.Ici 0) G :=
      hg.toReal_concaveOn (convex_Ici 0) (fun z hz => hz) fun z hz => hfin z hz
    have hGm : StrictMonoOn G (Set.Ici 0) := fun y hy z _ hyz => hg.toReal_lt hy (hfin y hy) hyz
    obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
      by_contra hall
      push Not at hall
      exact absurd (Finset.sum_nonpos fun j _ => hall j) (not_le.2 hm)
    have hij : i ≠ j := fun h => by rw [← h, hxi] at hj; exact lt_irrefl _ hj
    have hmaxG : ∀ y ∈ divisionSet (∑ i, x i) 0, (∀ i, 0 ≤ y i) →
        ∑ i, G (u i (y i)) ≤ ∑ i, G (u i (x i)) := by
      intro y hy _
      have h1 := hmax y hy
      have h2 : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, g (u i (y i)) =
          ((∑ i, G (u i (y i)) : ℝ) : EReal) := fun y hy => by
        rw [ereal_coe_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (hg.coe_toReal ((hu i).nonneg (hy i)) (hfin _ ((hu i).nonneg (hy i)))).symm
      rw [h2 y hy.1, h2 x hx] at h1
      exact EReal.coe_le_coe_iff.1 h1
    have hφc : ConcaveOn ℝ (Set.Ici 0) fun z => G (u j z) := by
      refine ⟨convex_Ici 0, fun y hy z hz a b ha hb hab => ?_⟩
      have hy' := (hu j).nonneg hy
      have hz' := (hu j).nonneg hz
      refine (hGc.2 hy' hz' ha hb hab).trans (hGm.monotoneOn (convex_Ici 0 hy' hz' ha hb hab)
        ((hu j).nonneg (convex_Ici 0 hy hz ha hb hab)) ((hu j).strictConcave.concaveOn.2 hy hz ha
          hb hab))
    have hs : 0 < G 1 - G 0 :=
      sub_pos.2 (hGm Set.self_mem_Ici (Set.mem_Ici.2 zero_le_one) one_pos)
    set s := G 1 - G 0 with hsdef
    set L := (G (u j (x j / 2)) - G (u j 0)) / (x j / 2 - 0) with hL
    obtain ⟨r, hr, hsteep⟩ := (hu i).exists_steep ((L + 1) / s)
    have hcont : ∃ r' > 0, ∀ e, 0 < e → e < r' → u i e ≤ 1 := by
      have h1 := (hu i).continuousOn 0 Set.self_mem_Ici
      have h2 : ∀ᶠ z in nhdsWithin 0 (Set.Ici 0), u i z < 1 :=
        h1.eventually_lt_const (by rw [(hu i).zero]; exact one_pos)
      obtain ⟨r', hr', h3⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
      exact ⟨r', hr', fun e he her => (h3 ⟨he.le, her⟩).le⟩
    obtain ⟨r', hr', hle1⟩ := hcont
    obtain ⟨e, he0, he⟩ := exists_between (lt_min (lt_min hr hr') (half_pos hj))
    have he1 := he.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have he2 := he.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have he3 := he.trans_le (min_le_right _ _)
    have h1 := transfer_le hx (S := fun i z => G (u i z)) (P := fun z => 0 ≤ z) hx hmaxG hij
      (e := e) (by linarith [hx i]) (by linarith) (by linarith [hx i]) (by linarith)
    simp only [hxi, zero_add, (hu i).zero] at h1
    have h2 : G 0 + u i e * s ≤ G (u i e) := by
      have := hGc.2 (Set.self_mem_Ici (a := (0 : ℝ))) (Set.mem_Ici.2 (zero_le_one' ℝ))
        (sub_nonneg.2 (hle1 e he0 he2)) ((hu i).nonneg he0.le) (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
      rw [hsdef]
      linarith
    have h3 : (L + 1) * e ≤ u i e * s := by
      have := mul_le_mul_of_nonneg_right (hsteep e he0 he1) hs.le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne'] at this
    have h4 : G (u j (x j)) - G (u j (x j - e)) ≤ L * e := by
      have e1 := hφc.slope_anti_adjacent (x := 0) (y := x j / 2) (z := x j) Set.self_mem_Ici hj.le
        (half_pos hj) (half_lt_self hj)
      have e2 := hφc.slope_anti_adjacent (x := x j / 2) (y := x j - e) (z := x j)
        (half_pos hj).le hj.le (by linarith) (by linarith)
      have e3 : (G (u j (x j)) - G (u j (x j - e))) / (x j - (x j - e)) ≤ L := by
        refine le_trans ?_ e1
        have := hφc.slope_anti_adjacent (x := x j / 2) (y := x j - e) (z := x j)
          (half_pos hj).le hj.le (by linarith) (by linarith)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
        linarith
      rw [div_le_iff₀ (by linarith)] at e3
      linarith
    linarith

/-- **First-order conditions**: at a maximizer with positive shares the derivatives of
`z ↦ g (u i z)` coincide. -/
theorem foc_eq {g : ℝ → EReal} (hg : IsBargainingTransform g) (hs : SmoothTransform g)
    {u : ι → ℝ → ℝ} (hu : ∀ i, IsBargainingUtility (u i)) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0, ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x i))) (i j : ι) :
    deriv (fun z => (g (u i z)).toReal) (x i) = deriv (fun z => (g (u j z)).toReal) (x j) := by
  classical
  by_cases hij : i = j
  · rw [hij]
  have hd : ∀ i, DifferentiableAt ℝ (fun z => (g (u i z)).toReal) (x i) := fun i => by
    have h1 : DifferentiableAt ℝ (fun z => (g z).toReal) (u i (x i)) :=
      (hs.contDiffAt (Ioi_mem_nhds ((hu i).pos (hx i)))).differentiableAt one_ne_zero
    exact h1.comp (x i) ((hu i).differentiableAt (hx i))
  have hmaxG : ∀ y ∈ divisionSet (∑ i, x i) 0, (∀ i, 0 < y i) →
      ∑ i, (g (u i (y i))).toReal ≤ ∑ i, (g (u i (x i))).toReal := by
    intro y hy hy0
    have h1 := hmax y hy
    have h2 : ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∑ i, g (u i (y i)) =
        ((∑ i, (g (u i (y i))).toReal : ℝ) : EReal) := fun y hy => by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (hg.coe_toReal ((hu i).pos (hy i)).le (hg.ne_bot ((hu i).pos (hy i)))).symm
    rw [h2 y hy0, h2 x hx] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hloc : IsLocalMax (fun e => (g (u i (x i + e))).toReal + (g (u j (x j - e))).toReal) 0 := by
    have hm : Set.Ioo (-(x i)) (x j) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [hx i]) (hx j)
    filter_upwards [hm] with e he
    have := transfer_le (fun i => (hx i).le) (S := fun i z => (g (u i z)).toReal)
      (P := fun z => 0 < z) hx hmaxG hij (e := e) (by linarith [he.1]) (by linarith [he.2])
      (by linarith [he.1]) (by linarith [he.2])
    simpa using this
  have h1 : HasDerivAt (fun e => (g (u i (x i + e))).toReal)
      (deriv (fun z => (g (u i z)).toReal) (x i)) 0 := by
    have h := (hd i).hasDerivAt
    rw [← add_zero (x i)] at h
    simpa using h.comp_const_add (x i) 0
  have h2 : HasDerivAt (fun e => (g (u j (x j - e))).toReal)
      (-deriv (fun z => (g (u j z)).toReal) (x j)) 0 := by
    have h := (hd j).hasDerivAt
    rw [← sub_zero (x j)] at h
    simpa using h.comp_const_sub (x j) 0
  have := hloc.hasDerivAt_eq_zero (h1.add h2)
  linarith

/-- **Theorem 10.8, (II) implies (I)** (p. 151): `g`-rationalizable data are comonotonic, for a
smooth `g`. -/
theorem GRationalizable.comonotonic {g : ℝ → EReal} (hg : IsBargainingTransform g)
    (hs : SmoothTransform g) {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) (h : GRationalizable g x) :
    Comonotonic x := by
  obtain ⟨u, hu, hmax⟩ := h
  have hzero : ∀ i j k, x k i = 0 → x k j = 0 := by
    intro i j k hi
    by_contra hj
    have hm : 0 < ∑ i, x k i :=
      Finset.sum_pos' (fun i _ => hx k i)
        ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hx k j) (Ne.symm hj)⟩
    exact (shares_pos hg hu (hx k) hm (hmax k) i).ne' hi
  refine ⟨fun i j k l hkl => ?_, fun i j k => ⟨hzero i j k, hzero j i k⟩⟩
  have hl : ∀ j, 0 < x l j := fun j => lt_of_le_of_ne (hx l j) fun h =>
    ((hx k i).trans_lt hkl).ne' (hzero j i l h.symm)
  by_cases hk : x k i = 0
  · rw [hzero i j k hk]
    exact hl j
  have hk' : ∀ j, 0 < x k j := fun j => lt_of_le_of_ne (hx k j) fun h => hk (hzero j i k h.symm)
  have hanti : ∀ i, StrictAntiOn (deriv fun z => (g (u i z)).toReal) (Set.Ioi 0) := by
    intro i
    have hG := hg.toReal_concaveOn (convex_Ioi 0) (fun z hz => le_of_lt hz)
      fun z hz => hg.ne_bot hz
    refine StrictConcaveOn.strictAntiOn_deriv ⟨convex_Ioi 0, fun y hy z hz hyz a b ha hb hab => ?_⟩
      fun z hz => ?_
    · have hy' := (hu i).pos hy
      have hz' := (hu i).pos hz
      have h1 := hG.2 hy' hz' ha.le hb.le hab
      have h2 := (hu i).strictConcave.2 (Set.mem_Ici.2 (le_of_lt hy)) (Set.mem_Ici.2 (le_of_lt hz))
        hyz ha hb hab
      have h3 : 0 < a • u i y + b • u i z := by
        simp only [smul_eq_mul]
        exact add_pos (mul_pos ha hy') (mul_pos hb hz')
      exact h1.trans_lt (hg.toReal_lt h3.le (hg.ne_bot h3) h2)
    · have h1 : DifferentiableAt ℝ (fun z => (g z).toReal) (u i z) :=
        (hs.contDiffAt (Ioi_mem_nhds ((hu i).pos hz))).differentiableAt one_ne_zero
      exact h1.comp z ((hu i).differentiableAt hz)
  have h1 := hanti i (hk' i) (hl i) hkl
  rw [foc_eq hg hs hu hl (hmax l) i j, foc_eq hg hs hu hk' (hmax k) i j] at h1
  exact ((hanti j).lt_iff_gt (hl j) (hk' j)).1 h1

/-- **"Since each `u i` is strictly increasing, `u i (x i) = u j (x j)`"** (p. 151): a division that
maximizes the smallest utility gives all agents the same utility. Continuity at `0` is not
needed. -/
theorem claim_10_3_maxmin_equal [Nonempty ι] {u : ι → ℝ → ℝ}
    (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0)) (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i))
    (h0 : ∀ i, u i 0 = 0) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hmax : ∀ y ∈ divisionSet (∑ i, x i) 0,
      Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => u i (x i)) (i j : ι) :
    u i (x i) = u j (x j) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsum0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  rcases hsum0.eq_or_lt with hm | hm
  · have : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hm.symm i (Finset.mem_univ i)
    rw [this i, this j, h0, h0]
  set v := Finset.univ.inf' Finset.univ_nonempty fun i => u i (x i) with hv
  have hvle : ∀ i, v ≤ u i (x i) := fun i =>
    Finset.inf'_le (fun i => u i (x i)) (Finset.mem_univ i)
  have hvpos : 0 < v := by
    have hq : 0 < (∑ i, x i) / Fintype.card ι := div_pos hm hn
    have h1 := hmax (fun _ => (∑ i, x i) / Fintype.card ι) ⟨fun _ => hq.le, by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hn.ne'],
        fun _ => hq.le⟩
    refine lt_of_lt_of_le ((Finset.lt_inf'_iff _).2 fun i _ => ?_) h1
    have := hu i Set.self_mem_Ici (Set.mem_Ici.2 hq.le) hq
    rwa [h0] at this
  have key : ∀ j, u j (x j) = v := by
    intro j
    by_contra hne
    have hlt : v < u j (x j) := lt_of_le_of_ne (hvle j) (Ne.symm hne)
    have hxj : 0 < x j := by
      refine lt_of_le_of_ne (hx j) fun h => ?_
      rw [← h, h0] at hlt
      exact lt_asymm hvpos hlt
    have huj : 0 < u j (x j) := hvpos.trans hlt
    set t := (u j (x j) - v) / (2 * u j (x j)) with ht
    have ht0 : 0 < t := div_pos (sub_pos.2 hlt) (by linarith)
    have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    set e := t * x j with he
    have he0 : 0 < e := mul_pos ht0 hxj
    let y : ι → ℝ := fun k => if k = j then x j - e else x k + e / Fintype.card ι
    have hej : e < x j := by rw [he]; exact mul_lt_of_lt_one_left hxj ht1
    have hen : 0 < e / Fintype.card ι := div_pos he0 hn
    have hy0 : ∀ k, 0 ≤ y k := fun k => by
      simp only [y]
      split_ifs
      · linarith
      · linarith [hx k]
    have hys : ∑ k, y k ≤ ∑ k, x k := by
      have h1 : ∀ k, y k ≤ x k + e / Fintype.card ι - if k = j then e else 0 := by
        intro k
        simp only [y]
        split_ifs with hk
        · rw [hk]; linarith
        · linarith
      refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, mul_div_cancel₀ _ hn.ne', Finset.sum_ite_eq' _ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    have h1 := hmax y ⟨hy0, hys, hy0⟩
    refine absurd h1 (not_le.2 ((Finset.lt_inf'_iff _).2 fun k _ => ?_))
    simp only [y]
    split_ifs with hk
    · rw [hk]
      have h2 := (hcu j).2 (Set.self_mem_Ici (a := (0 : ℝ))) (Set.mem_Ici.2 hxj.le) ht0.le
        (sub_pos.2 ht1).le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, h0] at h2
      rw [show x j - e = (1 - t) * x j by rw [he]; ring]
      refine lt_of_lt_of_le ?_ h2
      have h3 : t * u j (x j) = (u j (x j) - v) / 2 := by rw [ht]; field_simp
      linarith
    · exact (hvle k).trans_lt (hu k (hx k) (Set.mem_Ici.2 (by linarith [hx k])) (by linarith))
  rw [key i, key j]

omit [Fintype ι] in
/-- Data for which strictly increasing utilities with value `0` at `0` give all agents the same
utility in every observation are comonotonic. -/
theorem comonotonic_of_equal {u : ι → ℝ → ℝ} (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (h0 : ∀ i, u i 0 = 0) {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (h : ∀ k i j, u i (x k i) = u j (x k j)) : Comonotonic x := by
  refine ⟨fun i j k l hkl => ?_, fun i j k => ?_⟩
  · rw [← (hu j).lt_iff_lt (hx k j) (hx l j), ← h k i j, ← h l i j]
    exact hu i (hx k i) (hx l i) hkl
  · have key : ∀ i, x k i = 0 ↔ u i (x k i) = 0 := fun i => by
      have := ((hu i).eq_iff_eq (hx k i) Set.self_mem_Ici).symm
      rwa [h0 i] at this
    rw [key i, key j, h k i j]

/-- **Theorem 10.8, (III) implies (I)** (p. 151): maxmin rationalizable data are comonotonic. -/
theorem MaxminRationalizable.comonotonic [Nonempty ι] {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (h : MaxminRationalizable x) : Comonotonic x := by
  obtain ⟨u, hu, hmax⟩ := h
  exact comonotonic_of_equal (fun i => (hu i).1) (fun i => (hu i).2.2) hx fun k =>
    claim_10_3_maxmin_equal (fun i => (hu i).1) (fun i => (hu i).2.1.concaveOn)
      (fun i => (hu i).2.2) (hx k) (hmax k)

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 10.8: construction of the common utilities

Chambers and Echenique, *Revealed Preference Theory*, §10.3, pp. 151-153. For comonotonic data there
is one profile of utilities such that in every observation all agents have the same utility and the
same marginal utility, so that every observation maximizes both the sum and the minimum of the
utilities.

As in the book, a utility is the integral of a strictly decreasing positive function `f i`, built
from the largest observation downwards (`exists_marginals`). On the new interval `[p, q]` the book
picks "any" decreasing function with prescribed end values and a prescribed integral; here it is a
constant plus a multiple of `((q - t) / (q - p)) ^ s`, where the power `s > 0` adjusts the integral
(`exists_marginal_step`). Below the smallest positive observation a multiple of
`max (1 / √t - 1 / √q) 0` is added, which makes the marginal utility at `0` infinite and the
utility finite.
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- A marginal utility: continuous, strictly decreasing and positive on the whole line. -/
def IsMarginal (f : ℝ → ℝ) : Prop := Continuous f ∧ StrictAnti f ∧ ∀ z, 0 < f z

/-- The new piece of the marginal utility below `q`. -/
noncomputable def marginalPiece (q T Z s : ℝ) (t : ℝ) : ℝ := Z * (max (q - t) 0 / T) ^ s

theorem marginalPiece_of_ge {q T Z s t : ℝ} (hs : 0 < s) (ht : q ≤ t) :
    marginalPiece q T Z s t = 0 := by
  rw [marginalPiece, max_eq_right (sub_nonpos.2 ht), zero_div, Real.zero_rpow hs.ne', mul_zero]

theorem marginalPiece_integral {p q Z s : ℝ} (hpq : p < q) (hs : 0 < s) :
    ∫ t in p..q, marginalPiece q (q - p) Z s t = Z * ((q - p) / (s + 1)) := by
  have hT : 0 < q - p := sub_pos.2 hpq
  have h1 : ∫ t in p..q, marginalPiece q (q - p) Z s t =
      ∫ t in p..q, Z * (q / (q - p) - t / (q - p)) ^ s := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hpq.le] at ht
    simp only [marginalPiece]
    rw [max_eq_left (sub_nonneg.2 ht.2), sub_div]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_div (fun z => z ^ s) hT.ne', sub_self, ← sub_div,
    div_self hT.ne', integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith), sub_zero, smul_eq_mul, mul_one_div]

/-- Adding a piece below `q` to a marginal utility gives a marginal utility. -/
theorem isMarginal_add_piece {f : ℝ → ℝ} (hf : IsMarginal f) {q T Z s : ℝ} (hT : 0 < T)
    (hZ : 0 < Z) (hs : 0 < s) : IsMarginal fun t => f (max t q) + marginalPiece q T Z s t := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hp0 : ∀ t, 0 ≤ marginalPiece q T Z s t := fun t =>
    mul_nonneg hZ.le (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hT.le) _)
  refine ⟨?_, fun x y hxy => ?_, fun t => add_pos_of_pos_of_nonneg (h3 _) (hp0 t)⟩
  · refine (h1.comp (continuous_id.max continuous_const)).add (continuous_const.mul ?_)
    exact (((continuous_const.sub continuous_id).max continuous_const).div_const T).rpow_const
      fun _ => Or.inr hs.le
  · simp only
    rcases lt_or_ge x q with hx | hx
    · refine add_lt_add_of_le_of_lt (h2.antitone (max_le_max hxy.le le_rfl)) ?_
      refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_nonneg (le_max_right _ _) hT.le) ?_ hs)
        hZ
      refine div_lt_div_of_pos_right ?_ hT
      rw [max_eq_left (sub_pos.2 hx).le]
      exact max_lt (by linarith) (sub_pos.2 hx)
    · rw [marginalPiece_of_ge hs hx, marginalPiece_of_ge hs (hx.trans hxy.le), max_eq_left hx,
        max_eq_left (hx.trans hxy.le), add_zero, add_zero]
      exact h2 hxy

omit [Fintype ι] in
/-- **The inductive step of the construction** (pp. 152-153, steps III-V): marginal utilities that
agree at `q` can be changed below `q` so that they agree at a lower point `p` and have the same
integral between `p` and `q`. -/
theorem exists_marginal_step [Finite ι] {f : ι → ℝ → ℝ} (hf : ∀ i, IsMarginal (f i)) {p q : ι → ℝ}
    (hpq : ∀ i, p i < q i) (hq : ∀ i j, f i (q i) = f j (q j)) :
    ∃ f' : ι → ℝ → ℝ, (∀ i, IsMarginal (f' i)) ∧ (∀ i t, q i ≤ t → f' i t = f i t) ∧
      (∀ i j, f' i (p i) = f' j (p j)) ∧
        ∀ i j, ∫ t in p i..q i, f' i t = ∫ t in p j..q j, f' j t := by
  have := Fintype.ofFinite ι
  have hT : ∀ i, 0 < q i - p i := fun i => sub_pos.2 (hpq i)
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, f i (q i) = c := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun i => (h.false i).elim⟩
    | inr h => exact ⟨f (Classical.arbitrary ι) (q (Classical.arbitrary ι)), fun i => hq _ _⟩
  have hc0 : ∀ i, 0 < c := fun i => hc i ▸ (hf i).2.2 _
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ i, c * (q i - p i) < Y := by
    refine ⟨∑ i, c * (q i - p i) + 1, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => c * (q i - p i))
      (fun i _ => (mul_pos (hc0 i) (hT i)).le) (Finset.mem_univ i)
    linarith
  have hY0 : ∀ i, 0 < Y := fun i => (mul_pos (hc0 i) (hT i)).trans (hY i)
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ i, Y / (q i - p i) < Z := by
    refine ⟨∑ i, Y / (q i - p i) + 1, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => Y / (q i - p i))
      (fun i _ => (div_pos (hY0 i) (hT i)).le) (Finset.mem_univ i)
    linarith
  have hZ0 : ∀ i, 0 < Z := fun i => (div_pos (hY0 i) (hT i)).trans (hZ i)
  let s : ι → ℝ := fun i => Z * (q i - p i) / (Y - c * (q i - p i)) - 1
  have hs : ∀ i, 0 < s i := by
    intro i
    simp only [s]
    rw [sub_pos, one_lt_div (sub_pos.2 (hY i))]
    have h1 := (div_lt_iff₀ (hT i)).1 (hZ i)
    have h2 := mul_pos (hc0 i) (hT i)
    linarith
  refine ⟨fun i t => f i (max t (q i)) + marginalPiece (q i) (q i - p i) Z (s i) t,
    fun i => isMarginal_add_piece (hf i) (hT i) (hZ0 i) (hs i), fun i t ht => ?_, fun i j => ?_,
      ?_⟩
  · beta_reduce
    rw [marginalPiece_of_ge (hs i) ht, max_eq_left ht, add_zero]
  · have : ∀ i, f i (max (p i) (q i)) + marginalPiece (q i) (q i - p i) Z (s i) (p i) = c + Z := by
      intro i
      rw [max_eq_right (hpq i).le, hc, marginalPiece, max_eq_left (hT i).le, div_self (hT i).ne',
        Real.one_rpow, mul_one]
    beta_reduce
    rw [this, this]
  · have : ∀ i, ∫ t in p i..q i, (f i (max t (q i)) +
        marginalPiece (q i) (q i - p i) Z (s i) t) = Y := by
      intro i
      have h1 : Continuous fun t => f i (max t (q i)) :=
        (hf i).1.comp (continuous_id.max continuous_const)
      have h2 : Continuous (marginalPiece (q i) (q i - p i) Z (s i)) :=
        continuous_const.mul ((((continuous_const.sub continuous_id).max
          continuous_const).div_const _).rpow_const fun _ => Or.inr (hs i).le)
      rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        marginalPiece_integral (hpq i) (hs i)]
      have h3 : ∫ t in p i..q i, f i (max t (q i)) = c * (q i - p i) := by
        rw [intervalIntegral.integral_congr (g := fun _ => c) fun t ht => ?_,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [Set.uIcc_of_le (hpq i).le] at ht
        simp only
        rw [max_eq_right ht.2, hc]
      have h4 := (sub_pos.2 (hY i)).ne'
      have h5 := (hT i).ne'
      have h6 := (hZ0 i).ne'
      rw [h3]
      simp only [s]
      rw [sub_add_cancel]
      field_simp
      ring
    exact fun i j => (this i).trans (this j).symm

omit [Fintype ι] in
/-- **The construction** (p. 152): marginal utilities that agree in every observation and have equal
integrals between any two observations. -/
theorem exists_marginals [Finite ι] {x : κ → ι → ℝ} (hx : ∀ i j k l, x k i < x l i → x k j < x l j)
    (s : Finset κ) : ∃ f : ι → ℝ → ℝ, (∀ i, IsMarginal (f i)) ∧
      (∀ k ∈ s, ∀ i j, f i (x k i) = f j (x k j)) ∧
        ∀ k ∈ s, ∀ l ∈ s, ∀ i j, ∫ t in x k i..x l i, f i t = ∫ t in x k j..x l j, f j t := by
  classical
  have hexp : ∀ q : ℝ, IsMarginal fun z => Real.exp (q - z) := fun q =>
    ⟨Real.continuous_exp.comp (continuous_const.sub continuous_id),
      fun y z hyz => Real.exp_lt_exp.2 (by linarith), fun z => Real.exp_pos _⟩
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun _ z => Real.exp (0 - z), fun _ => hexp 0, fun _ _ i => (h.false i).elim,
      fun _ _ _ _ i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i0⟩ := h
    have hle : ∀ {k l}, x k i0 ≤ x l i0 → ∀ i, x k i ≤ x l i := fun {k l} h i =>
      not_lt.1 fun h' => absurd (hx i i0 l k h') (not_lt.2 h)
    induction s using Finset.induction_on_min_value (fun k => x k i0) with
    | empty => exact ⟨fun _ z => Real.exp (0 - z), fun _ => hexp 0, by simp, by simp⟩
    | insert a s ha hmin ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · refine ⟨fun i z => Real.exp (x a i - z), fun i => hexp _, ?_, ?_⟩
        · intro k hk i j
          obtain rfl : k = a := by simpa using hk
          simp
        · intro k hk l hl i j
          obtain rfl : k = a := by simpa using hk
          obtain rfl : l = k := by simpa using hl
          simp
      · obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image s (fun k => x k i0) hne
        obtain ⟨f, hf, h1, h2⟩ := ih
        rcases (hmin b hb).eq_or_lt with heq | hlt
        · have hab : ∀ i, x a i = x b i := fun i => le_antisymm (hle heq.le i) (hle heq.ge i)
          have hrep : ∀ k ∈ insert a s, ∃ l ∈ s, ∀ i, x k i = x l i := by
            intro k hk
            rcases Finset.mem_insert.1 hk with rfl | hk
            · exact ⟨b, hb, hab⟩
            · exact ⟨k, hk, fun _ => rfl⟩
          refine ⟨f, hf, fun k hk i j => ?_, fun k hk l hl i j => ?_⟩
          · obtain ⟨k', hk', e⟩ := hrep k hk
            rw [e, e]
            exact h1 k' hk' i j
          · obtain ⟨k', hk', e⟩ := hrep k hk
            obtain ⟨l', hl', e'⟩ := hrep l hl
            rw [e, e, e', e']
            exact h2 k' hk' l' hl' i j
        · obtain ⟨f', hf', hge, hp, hint⟩ := exists_marginal_step hf
            (fun i => hx i0 i a b hlt) (h1 b hb)
          have hbk : ∀ k ∈ s, ∀ i, x b i ≤ x k i := fun k hk => hle (hbmin k hk)
          have hint' : ∀ k ∈ s, ∀ i, ∫ t in x b i..x k i, f' i t = ∫ t in x b i..x k i, f i t := by
            intro k hk i
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le (hbk k hk i)] at ht
            exact hge i t ht.1
          have hfrom : ∀ k ∈ insert a s, ∀ i j,
              ∫ t in x a i..x k i, f' i t = ∫ t in x a j..x k j, f' j t := by
            intro k hk i j
            rcases Finset.mem_insert.1 hk with rfl | hk
            · simp
            · have hi : ∀ i, IntervalIntegrable (f' i) MeasureTheory.volume (x a i) (x b i) :=
                fun i => (hf' i).1.intervalIntegrable _ _
              have hi' : ∀ i, IntervalIntegrable (f' i) MeasureTheory.volume (x b i) (x k i) :=
                fun i => (hf' i).1.intervalIntegrable _ _
              rw [← intervalIntegral.integral_add_adjacent_intervals (hi i) (hi' i),
                ← intervalIntegral.integral_add_adjacent_intervals (hi j) (hi' j), hint i j,
                hint' k hk i, hint' k hk j, h2 b hb k hk i j]
          refine ⟨f', hf', fun k hk i j => ?_, fun k hk l hl i j => ?_⟩
          · rcases Finset.mem_insert.1 hk with rfl | hk
            · exact hp i j
            · rw [hge i _ (hbk k hk i), hge j _ (hbk k hk j)]
              exact h1 k hk i j
          · have hsub : ∀ i, ∫ t in x k i..x l i, f' i t =
                (∫ t in x a i..x l i, f' i t) - ∫ t in x a i..x k i, f' i t := fun i =>
              (intervalIntegral.integral_interval_sub_left ((hf' i).1.intervalIntegrable _ _)
                ((hf' i).1.intervalIntegrable _ _)).symm
            rw [hsub i, hsub j, hfrom l hl i j, hfrom k hk i j]

/-- The part of the utility below `q` that creates the infinite slope at `0`. -/
noncomputable def rootPiece (q t : ℝ) : ℝ := √q - (max (√q - √t) 0) ^ 2 / √q

theorem rootPiece_zero {q : ℝ} (hq : 0 < q) : rootPiece q 0 = 0 := by
  have h := Real.sqrt_pos.2 hq
  rw [rootPiece, Real.sqrt_zero, sub_zero, max_eq_left h.le, sq, mul_div_cancel_right₀ _ h.ne',
    sub_self]

theorem rootPiece_of_ge {q t : ℝ} (h : q ≤ t) : rootPiece q t = √q := by
  rw [rootPiece, max_eq_right (sub_nonpos.2 (Real.sqrt_le_sqrt h))]
  simp

theorem continuous_rootPiece (q : ℝ) : Continuous (rootPiece q) :=
  continuous_const.sub ((((continuous_const.sub Real.continuous_sqrt).max
    continuous_const).pow 2).div_const _)

/-- The square of the positive part is differentiable. -/
theorem hasDerivAt_posPart_sq (r : ℝ) :
    HasDerivAt (fun r : ℝ => (max r 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [max_eq_right (le_of_lt hz)]
    norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun z : ℝ => z ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z => ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases le_total z 0 with hz | hz
      · rw [max_eq_right hz, abs_zero]; exact abs_nonneg z
      · rw [max_eq_left hz]
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) one_lt_two
  · rw [max_eq_left h.le]
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    rw [max_eq_left (le_of_lt hz)]

theorem hasDerivAt_rootPiece {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (rootPiece q) (max (1 / √t - 1 / √q) 0) t := by
  have hsq := Real.sqrt_pos.2 hq
  have hst := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t => √q - √t) (-(1 / (2 * √t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_sub _
  have h2 := (((hasDerivAt_posPart_sq (√q - √t)).comp t h1).div_const √q).const_sub √q
  refine h2.congr_deriv ?_
  rcases le_total √t √q with h | h
  · rw [max_eq_left (sub_nonneg.2 h),
      max_eq_left (sub_nonneg.2 (one_div_le_one_div_of_le hst h))]
    field_simp
  · rw [max_eq_right (sub_nonpos.2 h),
      max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le hsq h))]
    simp

/-- The utility with marginal utility `f` above `q`. -/
noncomputable def constructedUtility (f : ℝ → ℝ) (q A : ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, f (max s q)) + A * rootPiece q t

/-- The constructed functions are admissible utilities. -/
theorem isBargainingUtility_constructed {f : ℝ → ℝ} (hf : IsMarginal f) {q A : ℝ} (hq : 0 < q)
    (hA : 0 < A) : IsBargainingUtility (constructedUtility f q A) := by
  have hcf : Continuous fun s => f (max s q) := hf.1.comp (continuous_id.max continuous_const)
  have hd : ∀ t, 0 < t → HasDerivAt (constructedUtility f q A)
      (f (max t q) + A * max (1 / √t - 1 / √q) 0) t := fun t ht =>
    (hcf.integral_hasStrictDerivAt 0 t).hasDerivAt.add ((hasDerivAt_rootPiece hq ht).const_mul A)
  have hcont : Continuous (constructedUtility f q A) :=
    (intervalIntegral.continuous_primitive (fun a b => hcf.intervalIntegrable a b) 0).add
      (continuous_const.mul (continuous_rootPiece q))
  have hpos : ∀ t, 0 < f (max t q) + A * max (1 / √t - 1 / √q) 0 := fun t =>
    add_pos_of_pos_of_nonneg (hf.2.2 _) (mul_nonneg hA.le (le_max_right _ _))
  refine ⟨?_, ?_, ?_, hcont.continuousOn, ?_, ?_⟩
  · rw [constructedUtility, intervalIntegral.integral_same, rootPiece_zero hq, mul_zero, add_zero]
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t ht).deriv]
    exact hpos t
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont.continuousOn ?_
    rw [interior_Ici]
    intro y hy z hz hyz
    rw [(hd y hy).deriv, (hd z hz).deriv]
    have hsy := Real.sqrt_pos.2 hy
    have hlt : √y < √z := Real.sqrt_lt_sqrt (le_of_lt hy) hyz
    have h1 : 1 / √z < 1 / √y := one_div_lt_one_div_of_lt hsy hlt
    have h2 : max (1 / √z - 1 / √q) 0 ≤ max (1 / √y - 1 / √q) 0 :=
      max_le_max (by linarith) le_rfl
    rcases lt_or_ge y q with h | h
    · refine add_lt_add_of_le_of_lt (hf.2.1.antitone (max_le_max hyz.le le_rfl))
        (mul_lt_mul_of_pos_left ?_ hA)
      have h3 : 0 < 1 / √y - 1 / √q :=
        sub_pos.2 (one_div_lt_one_div_of_lt hsy (Real.sqrt_lt_sqrt (le_of_lt hy) h))
      rw [max_eq_left h3.le]
      exact max_lt (by linarith) h3
    · refine add_lt_add_of_lt_of_le (hf.2.1 ?_) (mul_le_mul_of_nonneg_left h2 hA.le)
      rw [max_eq_left h, max_eq_left (h.trans hyz.le)]
      exact hyz
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have h1 : ContinuousOn (fun t => f (max t q) + A * max (1 / √t - 1 / √q) 0) (Set.Ioi 0) := by
      refine hcf.continuousOn.add (continuousOn_const.mul
        ((continuous_id.max continuous_const).comp_continuousOn ?_))
      exact (continuousOn_const.div Real.continuous_sqrt.continuousOn
        fun t ht => (Real.sqrt_pos.2 ht).ne').sub continuousOn_const
    exact h1.congr fun t ht => (hd t ht).deriv
  · have h1 : Filter.Tendsto (fun t : ℝ => A * (1 / √t - 1 / √q)) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop hA (Filter.tendsto_atTop_add_const_right _ _ ?_)
      have h2 : Filter.Tendsto (fun t : ℝ => √t) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := Real.continuous_sqrt.tendsto 0
          rw [Real.sqrt_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Real.sqrt_pos.2 ht
      simp only [one_div]
      exact tendsto_inv_nhdsGT_zero.comp h2
    refine Filter.tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(hd t ht).deriv]
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (1 / √t - 1 / √q) 0) hA.le
    linarith [hf.2.2 (max t q)]

/-- A concave function lies below its tangent at a point of differentiability. -/
theorem le_tangent {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {p : ℝ} (hp : 0 < p)
    (hd : DifferentiableAt ℝ f p) : IsHalfLineSupergradient f p (deriv f p) := by
  obtain ⟨μ, hμ⟩ := exists_halfLineSupergradient hf hp
  have hloc : IsLocalMax (fun z => f z - μ * z) p := by
    filter_upwards [Ioi_mem_nhds hp] with z hz
    have := hμ z (le_of_lt hz)
    linarith
  have h1 := hloc.hasDerivAt_eq_zero (hd.hasDerivAt.sub ((hasDerivAt_id p).const_mul μ))
  have h2 : deriv f p = μ := by linarith
  exact h2 ▸ hμ

/-- **The utilities of the proof of Theorem 10.8** (p. 151): for comonotonic data there are
admissible utilities for which, in every observation, all agents have the same utility and the sum
of the utilities is maximal among all divisions of the same amount. -/
theorem exists_common_utilities [Finite κ] {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (hc : Comonotonic x) : ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
      (∀ k i j, u i (x k i) = u j (x k j)) ∧
        ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, u i (y i) ≤ ∑ i, u i (x k i) := by
  classical
  have := Fintype.ofFinite κ
  let s : Finset κ := Finset.univ.filter fun k => ∀ i, 0 < x k i
  obtain ⟨f, hf, h1, h2⟩ := exists_marginals hc.1 s
  obtain ⟨q, f, hf, hq0, hqq, hqk⟩ : ∃ (q : ι → ℝ) (f : ι → ℝ → ℝ), (∀ i, IsMarginal (f i)) ∧
      (∀ i, 0 < q i) ∧ (∀ i j, f i (q i) = f j (q j)) ∧ ∀ k ∈ s, (∀ i, q i ≤ x k i) ∧
        (∀ i j, f i (x k i) = f j (x k j)) ∧
          ∀ i j, ∫ t in q i..x k i, f i t = ∫ t in q j..x k j, f j t := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨fun _ => 1, fun _ z => Real.exp (0 - z), fun _ => ⟨Real.continuous_exp.comp
        (continuous_const.sub continuous_id), fun y z hyz => Real.exp_lt_exp.2 (by linarith),
          fun z => Real.exp_pos _⟩, fun _ => one_pos, fun _ _ => rfl, fun k hk => ?_⟩
      rw [hs] at hk
      exact absurd hk (Finset.notMem_empty k)
    · cases isEmpty_or_nonempty ι with
      | inl h => exact ⟨fun _ => 1, f, hf, fun _ => one_pos, fun i => (h.false i).elim,
          fun k _ => ⟨fun i => (h.false i).elim, fun i => (h.false i).elim,
            fun i => (h.false i).elim⟩⟩
      | inr h =>
        obtain ⟨i0⟩ := h
        obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image s (fun k => x k i0) hs
        exact ⟨x b, f, hf, (Finset.mem_filter.1 hb).2, h1 b hb, fun k hk =>
          ⟨fun i => not_lt.1 fun h' => absurd (hc.1 i i0 k b h') (not_lt.2 (hbmin k hk)),
            h1 k hk, h2 b hb k hk⟩⟩
  obtain ⟨c, hcq⟩ : ∃ c, ∀ i, f i (q i) = c := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun i => (h.false i).elim⟩
    | inr h => exact ⟨f (Classical.arbitrary ι) (q (Classical.arbitrary ι)), fun i => hqq _ _⟩
  have hc0 : ∀ i, 0 < c := fun i => hcq i ▸ (hf i).2.2 _
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ i, c * q i < Y := by
    refine ⟨∑ i, c * q i + 1, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => c * q i)
      (fun i _ => (mul_pos (hc0 i) (hq0 i)).le) (Finset.mem_univ i)
    linarith
  let A : ι → ℝ := fun i => (Y - c * q i) / √(q i)
  have hA : ∀ i, 0 < A i := fun i => div_pos (sub_pos.2 (hY i)) (Real.sqrt_pos.2 (hq0 i))
  let u : ι → ℝ → ℝ := fun i => constructedUtility (f i) (q i) (A i)
  have hu : ∀ i, IsBargainingUtility (u i) := fun i =>
    isBargainingUtility_constructed (hf i) (hq0 i) (hA i)
  have hval : ∀ i t, q i ≤ t → u i t = Y + ∫ r in q i..t, f i r := by
    intro i t ht
    have hcf : Continuous fun s => f i (max s (q i)) :=
      (hf i).1.comp (continuous_id.max continuous_const)
    have e1 : ∫ r in (0 : ℝ)..q i, f i (max r (q i)) = c * q i := by
      rw [intervalIntegral.integral_congr (g := fun _ => c) fun r hr => ?_,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      rw [Set.uIcc_of_le (hq0 i).le] at hr
      rw [max_eq_right hr.2, hcq]
    have e2 : ∫ r in q i..t, f i (max r (q i)) = ∫ r in q i..t, f i r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le ht] at hr
      rw [max_eq_left hr.1]
    have e3 : A i * √(q i) = Y - c * q i := div_mul_cancel₀ _ (Real.sqrt_pos.2 (hq0 i)).ne'
    simp only [u, constructedUtility]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 (q i))
      (hcf.intervalIntegrable (q i) t), e1, e2, rootPiece_of_ge ht, e3]
    ring
  have hderiv : ∀ i t, q i ≤ t → deriv (u i) t = f i t := by
    intro i t ht
    have ht0 := (hq0 i).trans_le ht
    have hcf : Continuous fun s => f i (max s (q i)) :=
      (hf i).1.comp (continuous_id.max continuous_const)
    have := ((hcf.integral_hasStrictDerivAt 0 t).hasDerivAt.add
      ((hasDerivAt_rootPiece (hq0 i) ht0).const_mul (A i))).deriv
    rw [max_eq_left ht, max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le
      (Real.sqrt_pos.2 (hq0 i)) (Real.sqrt_le_sqrt ht))), mul_zero, add_zero] at this
    exact this
  have hdich : ∀ k, k ∈ s ∨ ∀ i, x k i = 0 := by
    intro k
    by_cases h : ∀ i, 0 < x k i
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr fun j => (hc.2 i j k).1 (le_antisymm hi (hx k i))
  refine ⟨u, hu, fun k i j => ?_, fun k y hy => ?_⟩
  · rcases hdich k with hk | hk
    · rw [hval i _ ((hqk k hk).1 i), hval j _ ((hqk k hk).1 j), (hqk k hk).2.2 i j]
    · rw [hk i, hk j, (hu i).zero, (hu j).zero]
  · rcases hdich k with hk | hk
    · obtain ⟨z, hz⟩ : ∃ z, ∀ i, f i (x k i) = z := by
        cases isEmpty_or_nonempty ι with
        | inl h => exact ⟨0, fun i => (h.false i).elim⟩
        | inr h => exact ⟨f (Classical.arbitrary ι) (x k (Classical.arbitrary ι)),
            fun i => (hqk k hk).2.1 _ _⟩
      have hterm : ∀ i, u i (y i) ≤ u i (x k i) + z * (y i - x k i) := by
        intro i
        have hxi := (hq0 i).trans_le ((hqk k hk).1 i)
        have := le_tangent (hu i).strictConcave.concaveOn hxi ((hu i).differentiableAt hxi) (y i)
          (hy.1 i)
        rwa [hderiv i _ ((hqk k hk).1 i), hz i] at this
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hz0 : 0 ≤ z ∨ IsEmpty ι := by
        cases isEmpty_or_nonempty ι with
        | inl h => exact Or.inr h
        | inr h => exact Or.inl (hz (Classical.arbitrary ι) ▸ ((hf _).2.2 _).le)
      rcases hz0 with hz0 | h
      · have := mul_nonpos_of_nonneg_of_nonpos hz0 (sub_nonpos.2 hy.2.1)
        linarith
      · simp
    · have hs0 : ∑ i, y i ≤ 0 := hy.2.1.trans (le_of_eq (Finset.sum_eq_zero fun i _ => hk i))
      have hy0 : ∀ i, y i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy.1 i).1
          (le_antisymm hs0 (Finset.sum_nonneg fun i _ => hy.1 i)) i (Finset.mem_univ i)
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [hy0 i, hk i]

end CE.Games

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 10.8: bargaining theories on data with a fixed disagreement point

Chambers and Echenique, *Revealed Preference Theory*, §10.3, pp. 150-153, and p. 157 of the chapter
references.

* `theorem_10_8`: comonotonicity, `g`-rationalizability and maxmin rationalizability are equivalent,
  for every strictly increasing, concave and smooth `g : [0, ∞) → ℝ ∪ {-∞}`.
* `theorem_10_8_common_utilities`: the stronger statement of the proof, one profile of utilities
  that works for every increasing, symmetric and quasiconcave aggregator.
* `claim_10_3_observational_equivalence`: the utilitarian, Nash and egalitarian theories have the
  same empirical content; `claim_10_3_nash_is_log`: Nash bargaining is the case `g = log`.
* `theorem_10_8_smoothness_needed`: "smooth" is part of the definition of `g` on p. 150 but is not
  repeated in the theorem; without it the theorem is false.
* `claim_10_5_unobserved_disagreement`: with unobservable disagreement points the theories are not
  testable.
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- **The averaging argument** (pp. 151-152): an increasing, symmetric and quasiconcave function of
nonnegative utilities is not larger at `v` than at a constant vector `w` with a sum that is at least
as large. -/
theorem claim_10_3_aggregator [Nonempty ι] {β : Type*} [LinearOrder β] {ϕ : (ι → ℝ) → β}
    (hinc : ∀ v w : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i < w i) → ϕ v < ϕ w)
    (hsym : ∀ (σ : Equiv.Perm ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) → ϕ (fun i => v (σ i)) = ϕ v)
    (hq : QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} ϕ) {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i j, w i = w j) (hle : ∑ i, v i ≤ ∑ i, w i) : ϕ v ≤ ϕ w := by
  classical
  by_contra hcon
  have hcon := not_le.1 hcon
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.2 Fintype.card_pos
  let C : ι → ℝ := fun i => ∑ σ : Equiv.Perm ι, v (σ i)
  have hC : ∀ i j, C i = C j := by
    intro i j
    simp only [C]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun σ : Equiv.Perm ι => v (σ i)]
    simp
  have hCsum : ∑ i, C i = Fintype.card (Equiv.Perm ι) * ∑ i, v i := by
    simp only [C]
    rw [Finset.sum_comm]
    simp only [fun σ : Equiv.Perm ι => Equiv.sum_comp σ v]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hCval : ∀ i, C i / Fintype.card (Equiv.Perm ι) = (∑ i, v i) / Fintype.card ι := by
    intro i
    have h1 : ∑ j, C j = Fintype.card ι * C i := by
      rw [Finset.sum_congr rfl fun j _ => hC j i, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [div_eq_div_iff hN.ne' hn.ne', mul_comm (C i), ← h1, hCsum, mul_comm]
  have hmem : (fun _ : ι => (∑ i, v i) / Fintype.card ι) ∈
      {u ∈ {v : ι → ℝ | ∀ i, 0 ≤ v i} | ϕ v ≤ ϕ u} := by
    have h1 := (hq (ϕ v)).sum_mem (t := Finset.univ)
      (w := fun _ : Equiv.Perm ι => 1 / (Fintype.card (Equiv.Perm ι) : ℝ))
      (z := fun σ i => v (σ i)) (fun _ _ => (one_div_pos.2 hN).le) (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one_div_cancel hN.ne'])
      fun σ _ => ⟨fun i => hv _, (hsym σ v hv).ge⟩
    convert h1 using 1
    ext i
    rw [Finset.sum_apply, ← hCval i]
    simp only [C, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hwc : w = fun _ => w i0 := funext fun i => hw i i0
  have hws : ∑ i, w i = Fintype.card ι * w i0 := by
    rw [Finset.sum_congr rfl fun j _ => hw j i0, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hab : (∑ i, v i) / Fintype.card ι ≤ w i0 := by
    rw [div_le_iff₀ hn, mul_comm, ← hws]
    exact hle
  rcases hab.eq_or_lt with h | h
  · rw [h, ← hwc] at hmem
    exact absurd hmem.2 (not_le.2 hcon)
  · have h1 := hinc _ w hmem.1 fun i => by rw [hw i i0]; exact h
    exact absurd (hmem.2.trans h1.le) (not_le.2 hcon)

/-- If some utility has the value `-∞` under `g`, so has the sum. -/
theorem sum_eq_bot {f : ι → EReal} {i : ι} (h : f i = ⊥) : ∑ i, f i = ⊥ := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), h, EReal.bot_add]

/-- A sum of finite values of `g` is the sum of real numbers. -/
theorem IsBargainingTransform.sum_eq_coe {g : ℝ → EReal} (hg : IsBargainingTransform g) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, g (v i) ≠ ⊥) :
    ∑ i, g (v i) = ((∑ i, (g (v i)).toReal : ℝ) : EReal) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl fun i _ => (hg.coe_toReal (hv i) (h i)).symm

/-- **"As a special case, `ϕ(z) = ∑ g(z i)`"** (p. 151): the sum is increasing. -/
theorem IsBargainingTransform.sum_lt [Nonempty ι] {g : ℝ → EReal} (hg : IsBargainingTransform g)
    {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hvw : ∀ i, v i < w i) : ∑ i, g (v i) < ∑ i, g (w i) := by
  have hw : ∀ i, 0 < w i := fun i => (hv i).trans_lt (hvw i)
  rw [hg.sum_eq_coe (fun i => (hw i).le) fun i => hg.ne_bot (hw i)]
  by_cases h : ∃ i, g (v i) = ⊥
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_bot (f := fun i => g (v i)) hi]
    exact EReal.bot_lt_coe _
  · push Not at h
    rw [hg.sum_eq_coe hv h, EReal.coe_lt_coe_iff]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      hg.toReal_lt (hv i) (h i) (hvw i)

/-- The sum `∑ g(z i)` is quasiconcave. -/
theorem IsBargainingTransform.sum_quasiconcave {g : ℝ → EReal} (hg : IsBargainingTransform g) :
    QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} fun v => ∑ i, g (v i) := by
  rintro r v ⟨hv, hrv⟩ w ⟨hw, hrw⟩ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i)), ?_⟩
  change r ≤ ∑ i, g (v i) at hrv
  change r ≤ ∑ i, g (w i) at hrw
  by_cases h1 : ∃ i, g (v i) = ⊥
  · obtain ⟨i, hi⟩ := h1
    rw [sum_eq_bot (f := fun i => g (v i)) hi, le_bot_iff] at hrv
    rw [hrv]
    exact bot_le
  by_cases h2 : ∃ i, g (w i) = ⊥
  · obtain ⟨i, hi⟩ := h2
    rw [sum_eq_bot (f := fun i => g (w i)) hi, le_bot_iff] at hrw
    rw [hrw]
    exact bot_le
  push Not at h1 h2
  rw [hg.sum_eq_coe hv h1] at hrv
  rw [hg.sum_eq_coe hw h2] at hrw
  set S := ∑ i, (g (v i)).toReal
  set T := ∑ i, (g (w i)).toReal
  have h3 : r ≤ ((a * S + b * T : ℝ) : EReal) := by
    have h4 : min S T ≤ a * S + b * T := by
      have e1 := mul_le_mul_of_nonneg_left (min_le_left S T) ha
      have e2 := mul_le_mul_of_nonneg_left (min_le_right S T) hb
      calc min S T = a * min S T + b * min S T := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add e1 e2
    refine le_trans ?_ (EReal.coe_le_coe_iff.2 h4)
    rcases min_choice S T with h | h <;> rw [h] <;> assumption
  refine h3.trans ?_
  have h5 : a * S + b * T = ∑ i, (a * (g (v i)).toReal + b * (g (w i)).toReal) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [h5, ereal_coe_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h6 := hg.concave (v i) (w i) (hv i) (hw i) a b ha hb hab
  rw [← hg.coe_toReal (hv i) (h1 i), ← hg.coe_toReal (hw i) (h2 i)] at h6
  push_cast
  exact h6

/-- The minimum is increasing, symmetric and quasiconcave. -/
theorem min_aggregator [Nonempty ι] :
    (∀ v w : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i < w i) →
      Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.inf' Finset.univ_nonempty w) ∧
    (∀ (σ : Equiv.Perm ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) →
      Finset.univ.inf' Finset.univ_nonempty (fun i => v (σ i)) =
        Finset.univ.inf' Finset.univ_nonempty v) ∧
    QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i}
      fun v => Finset.univ.inf' Finset.univ_nonempty v := by
  refine ⟨fun v w _ h => ?_, fun σ v _ => ?_, ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun i hi => (Finset.inf'_le v hi).trans_lt (h i)
  · refine le_antisymm (Finset.le_inf' _ _ fun i _ => ?_) (Finset.le_inf' _ _ fun i _ =>
      Finset.inf'_le v (Finset.mem_univ _))
    exact (Finset.inf'_le (fun i => v (σ i)) (Finset.mem_univ (σ.symm i))).trans
      (le_of_eq (by simp))
  · rintro r v ⟨hv, hrv⟩ w ⟨hw, hrw⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i)), ?_⟩
    refine Finset.le_inf' _ _ fun i hi => ?_
    have h1 := mul_le_mul_of_nonneg_left (hrv.trans (Finset.inf'_le v hi)) ha
    have h2 := mul_le_mul_of_nonneg_left (hrw.trans (Finset.inf'_le w hi)) hb
    calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add h1 h2

/-- **The stronger statement in the proof of Theorem 10.8** (p. 151): for comonotonic data there is
one profile of utilities, strictly concave, continuous and strictly increasing, such that every
increasing, symmetric and quasiconcave aggregator `ϕ` of the utilities is maximal at the observed
divisions. The profile does not depend on `ϕ`; the values of `ϕ` may lie in any linear order, such
as `ℝ ∪ {-∞}`. -/
theorem theorem_10_8_common_utilities [Finite κ] [Nonempty ι] {x : κ → ι → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hc : Comonotonic x) :
    ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
      ∀ {β : Type*} [LinearOrder β] (ϕ : (ι → ℝ) → β),
        (∀ v w : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i < w i) → ϕ v < ϕ w) →
        (∀ (σ : Equiv.Perm ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) → ϕ (fun i => v (σ i)) = ϕ v) →
        QuasiconcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} ϕ →
          ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0,
            ϕ (fun i => u i (y i)) ≤ ϕ fun i => u i (x k i) := by
  obtain ⟨u, hu, heq, hmax⟩ := exists_common_utilities hx hc
  exact ⟨u, hu, fun ϕ h1 h2 h3 k y hy => claim_10_3_aggregator h1 h2 h3
    (fun i => (hu i).nonneg (hy.1 i)) (heq k) (hmax k y hy)⟩

/-- **One profile for all theories** (p. 151): for comonotonic data the same utilities rationalize
the data as `g`-rationalizable for every `g`, and as maxmin rationalizable. -/
theorem claim_10_3_same_utilities [Finite κ] [Nonempty ι] {x : κ → ι → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hc : Comonotonic x) :
    ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧ ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0,
      (∀ g, IsBargainingTransform g → ∑ i, g (u i (y i)) ≤ ∑ i, g (u i (x k i))) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
          Finset.univ.inf' Finset.univ_nonempty fun i => u i (x k i) := by
  obtain ⟨u, hu, heq, hmax⟩ := exists_common_utilities hx hc
  refine ⟨u, hu, fun k y hy => ⟨fun g hg => ?_, ?_⟩⟩
  · exact claim_10_3_aggregator (ϕ := fun v : ι → ℝ => ∑ i, g (v i))
      (fun v w hv hvw => hg.sum_lt hv hvw) (fun σ v _ => Equiv.sum_comp σ fun i => g (v i))
      hg.sum_quasiconcave (fun i => (hu i).nonneg (hy.1 i)) (heq k) (hmax k y hy)
  · exact claim_10_3_aggregator (ϕ := fun v : ι → ℝ => Finset.univ.inf' Finset.univ_nonempty v)
      min_aggregator.1 min_aggregator.2.1 min_aggregator.2.2
      (fun i => (hu i).nonneg (hy.1 i)) (heq k) (hmax k y hy)

/-- **Theorem 10.8** (Chambers-Echenique, p. 151). For finitely many observed divisions among
finitely many agents and a strictly increasing, concave and smooth `g : [0, ∞) → ℝ ∪ {-∞}`, the
following are equivalent: (I) the data are comonotonic; (II) the data are `g`-rationalizable; (III)
the data are maxmin rationalizable. -/
theorem theorem_10_8 [Finite κ] [Nonempty ι] {g : ℝ → EReal} (hg : IsBargainingTransform g)
    (hs : SmoothTransform g) {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) :
    [Comonotonic x, GRationalizable g x, MaxminRationalizable x].TFAE := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨u, hu, hmax⟩ := claim_10_3_same_utilities hx h
    exact ⟨u, hu, fun k y hy => (hmax k y hy).1 g hg⟩
  tfae_have 1 → 3 := fun h => by
    obtain ⟨u, hu, hmax⟩ := claim_10_3_same_utilities hx h
    exact ⟨u, fun i => ⟨(hu i).strictMono, (hu i).strictConcave, (hu i).zero⟩,
      fun k y hy => (hmax k y hy).2⟩
  tfae_have 2 → 1 := fun h => h.comonotonic hg hs hx
  tfae_have 3 → 1 := fun h => h.comonotonic hx
  tfae_finish

/-- The transform `g(z) = z` of the utilitarian theory. -/
theorem isBargainingTransform_coe : IsBargainingTransform (fun z => (z : EReal)) :=
  ⟨fun _ _ _ _ h => EReal.coe_lt_coe_iff.2 h, fun z _ => EReal.coe_ne_top z,
    fun y z _ _ a b _ _ _ => by push_cast; exact le_rfl⟩

theorem smoothTransform_coe : SmoothTransform (fun z => (z : EReal)) := by
  unfold SmoothTransform
  simp only [EReal.toReal_coe]
  exact contDiffOn_id

/-- The transform `g = log` with `log 0 = -∞`. -/
noncomputable def logTransform (z : ℝ) : EReal := if z = 0 then ⊥ else (Real.log z : EReal)

theorem logTransform_zero : logTransform 0 = ⊥ := by simp [logTransform]

theorem logTransform_of_pos {z : ℝ} (hz : 0 < z) : logTransform z = (Real.log z : EReal) := by
  simp [logTransform, hz.ne']

/-- `log` satisfies the assumptions on `g`: a concrete instance with an infinite value at `0`. -/
theorem isBargainingTransform_log : IsBargainingTransform logTransform := by
  refine ⟨fun y hy z _ hyz => ?_, fun z hz => ?_, fun y z hy hz a b ha hb hab => ?_⟩
  · have hz0 : 0 < z := lt_of_le_of_lt hy hyz
    rw [logTransform_of_pos hz0]
    rcases (Set.mem_Ici.1 hy).eq_or_lt with rfl | hy0
    · rw [logTransform_zero]
      exact EReal.bot_lt_coe _
    · rw [logTransform_of_pos hy0]
      exact EReal.coe_lt_coe_iff.2 (Real.log_lt_log hy0 hyz)
  · unfold logTransform
    split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top _
  · rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simp
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simp
    rcases hy.eq_or_lt with rfl | hy'
    · rw [logTransform_zero, EReal.coe_mul_bot_of_pos ha', EReal.bot_add]
      exact bot_le
    rcases hz.eq_or_lt with rfl | hz'
    · rw [logTransform_zero, EReal.coe_mul_bot_of_pos hb', EReal.add_bot]
      exact bot_le
    have hm : 0 < a * y + b * z := add_pos (mul_pos ha' hy') (mul_pos hb' hz')
    rw [logTransform_of_pos hy', logTransform_of_pos hz', logTransform_of_pos hm]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hy') (Set.mem_Ioi.2 hz') ha hb hab
    simp only [smul_eq_mul] at this
    exact_mod_cast this

theorem smoothTransform_log : SmoothTransform logTransform := by
  have h : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) := fun z hz =>
    (Real.contDiffAt_log.2 (ne_of_gt hz)).contDiffWithinAt
  refine h.congr fun z hz => ?_
  rw [logTransform_of_pos hz, EReal.toReal_coe]

/-- The sum of the logarithms is the logarithm of the product, also when some factor is `0`. -/
theorem sum_logTransform {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∑ i, logTransform (v i) = logTransform (∏ i, v i) := by
  by_cases h : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, logTransform_zero]
    exact sum_eq_bot (i := i) (by rw [hi, logTransform_zero])
  · push Not at h
    have hpos : ∀ i, 0 < v i := fun i => lt_of_le_of_ne (hv i) (h i).symm
    rw [logTransform_of_pos (Finset.prod_pos fun i _ => hpos i),
      Real.log_prod (fun i _ => h i), ereal_coe_sum]
    exact Finset.sum_congr rfl fun i _ => logTransform_of_pos (hpos i)

/-- **"The Nash bargaining theory is a special case, letting `g = log`"** (p. 150): a sum of
logarithms, with `log 0 = -∞`, orders nonnegative utility gains as the Nash product does. -/
theorem claim_10_3_nash_is_log {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, logTransform (v i) ≤ ∑ i, logTransform (w i) ↔ ∏ i, v i ≤ ∏ i, w i := by
  rw [sum_logTransform hv, sum_logTransform hw]
  exact isBargainingTransform_log.strictMono.le_iff_le
    (Set.mem_Ici.2 (Finset.prod_nonneg fun i _ => hv i))
    (Set.mem_Ici.2 (Finset.prod_nonneg fun i _ => hw i))

/-- Nash rationalizability is `g`-rationalizability for `g = log`, p. 150. -/
theorem claim_10_3_nash_rationalizable_iff {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) :
    NashRationalizable x ↔ GRationalizable logTransform x := by
  refine exists_congr fun u => and_congr_right fun hu => forall_congr' fun k =>
    forall₂_congr fun y hy => (claim_10_3_nash_is_log (fun i => (hu i).nonneg (hy.1 i))
      fun i => (hu i).nonneg (hx k i)).symm

/-- Utilitarian rationalizability is `g`-rationalizability for `g(z) = z`, p. 150. -/
theorem claim_10_3_utilitarian_rationalizable_iff {x : κ → ι → ℝ} :
    UtilitarianRationalizable x ↔ GRationalizable (fun z => (z : EReal)) x := by
  refine exists_congr fun u => and_congr_right fun hu => forall_congr' fun k =>
    forall₂_congr fun y hy => ?_
  rw [← ereal_coe_sum, ← ereal_coe_sum, EReal.coe_le_coe_iff]

/-- **Observational equivalence of the bargaining theories** (pp. 149-151): with the disagreement
point fixed at `0`, the utilitarian, the Nash and the egalitarian theory rationalize the same data,
the comonotonic ones. -/
theorem claim_10_3_observational_equivalence [Finite κ] [Nonempty ι] {x : κ → ι → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) :
    [Comonotonic x, UtilitarianRationalizable x, NashRationalizable x,
      MaxminRationalizable x].TFAE := by
  have h1 := theorem_10_8 isBargainingTransform_coe smoothTransform_coe hx
  have h2 := theorem_10_8 isBargainingTransform_log smoothTransform_log hx
  tfae_have 1 ↔ 2 := (h1.out 1 2).trans claim_10_3_utilitarian_rationalizable_iff.symm
  tfae_have 1 ↔ 3 := (h2.out 1 2).trans (claim_10_3_nash_rationalizable_iff hx).symm
  tfae_have 1 ↔ 4 := h1.out 1 3
  tfae_finish

/-- **"We can choose the unobservables so that they work for all rationalizations"** (p. 149): for
comonotonic data one profile of utilities rationalizes the data by all three theories. -/
theorem claim_10_3_one_profile [Finite κ] [Nonempty ι] {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (hc : Comonotonic x) : ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
      ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, u i (y i) ≤ ∑ i, u i (x k i) ∧
        ∏ i, u i (y i) ≤ ∏ i, u i (x k i) ∧
          Finset.univ.inf' Finset.univ_nonempty (fun i => u i (y i)) ≤
            Finset.univ.inf' Finset.univ_nonempty fun i => u i (x k i) := by
  obtain ⟨u, hu, hmax⟩ := claim_10_3_same_utilities hx hc
  refine ⟨u, hu, fun k y hy => ⟨?_, ?_, (hmax k y hy).2⟩⟩
  · have := (hmax k y hy).1 _ isBargainingTransform_coe
    rwa [← ereal_coe_sum, ← ereal_coe_sum, EReal.coe_le_coe_iff] at this
  · exact (claim_10_3_nash_is_log (fun i => (hu i).nonneg (hy.1 i))
      fun i => (hu i).nonneg (hx k i)).1 ((hmax k y hy).1 _ isBargainingTransform_log)

/-- Multiples of the square root are admissible utilities: a concrete instance of
`IsBargainingUtility`. -/
theorem isBargainingUtility_sqrt {c : ℝ} (hc : 0 < c) : IsBargainingUtility fun z => c * √z := by
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt (fun z => c * √z) (c * (1 / (2 * √z))) z := fun z hz =>
    (Real.hasDerivAt_sqrt hz.ne').const_mul c
  have hcont : Continuous fun z => c * √z := continuous_const.mul Real.continuous_sqrt
  refine ⟨by simp, fun y hy z _ h => mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hy h) hc, ?_,
    hcont.continuousOn, ?_, ?_⟩
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont.continuousOn ?_
    rw [interior_Ici]
    intro y hy z hz hyz
    rw [(hd y hy).deriv, (hd z hz).deriv]
    refine mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt ?_ ?_) hc
    · exact mul_pos two_pos (Real.sqrt_pos.2 hy)
    · exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (le_of_lt hy) hyz) two_pos
  · exact fun z hz => (contDiffAt_const.mul (Real.contDiffAt_sqrt (ne_of_gt hz))).contDiffWithinAt
  · have h2 : Filter.Tendsto (fun t : ℝ => √t) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Real.continuous_sqrt.tendsto 0
        rw [Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.2 ht
    have h3 : Filter.Tendsto (fun t : ℝ => c / 2 * (√t)⁻¹) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (half_pos hc)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(hd t ht).deriv]
    ring

/-- The transform with a kink used below. -/
noncomputable def kinkTransform (z : ℝ) : EReal := ((min (2 * z) (z + 1) : ℝ) : EReal)

theorem isBargainingTransform_kink : IsBargainingTransform kinkTransform := by
  refine ⟨fun y _ z _ h => EReal.coe_lt_coe_iff.2 ?_, fun z _ => EReal.coe_ne_top _,
    fun y z _ _ a b ha hb hab => ?_⟩
  · exact lt_min ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))
  · have : a * min (2 * y) (y + 1) + b * min (2 * z) (z + 1) ≤
        min (2 * (a * y + b * z)) (a * y + b * z + 1) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (2 * y) (y + 1)) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (2 * y) (y + 1)) ha
      have h3 := mul_le_mul_of_nonneg_left (min_le_left (2 * z) (z + 1)) hb
      have h4 := mul_le_mul_of_nonneg_left (min_le_right (2 * z) (z + 1)) hb
      exact le_min (by linarith) (by linarith)
    unfold kinkTransform
    exact_mod_cast this

/-- **Smoothness of `g` is needed in Theorem 10.8.** The theorem repeats only "strictly increasing"
and "concave". For `g(z) = min (2 z) (z + 1)` the divisions `(1, 1)` and `(4, 1)` are
`g`-rationalizable, by `2 √z` and `√z`, but they are not comonotonic. -/
theorem theorem_10_8_smoothness_needed :
    ¬ ∀ g, IsBargainingTransform g → ∀ x : Fin 2 → Fin 2 → ℝ, (∀ k i, 0 ≤ x k i) →
      (Comonotonic x ↔ GRationalizable g x) := by
  intro h
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![4, 1]]
  have hx : ∀ k i, 0 ≤ x k i := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num [x]
  have hnot : ¬ Comonotonic x := fun hc => by
    have := hc.1 0 1 0 1 (by norm_num [x])
    norm_num [x] at this
  refine hnot ((h _ isBargainingTransform_kink x hx).2
    ⟨![fun z => 2 * √z, fun z => 1 * √z], fun i => ?_, ?_⟩)
  · fin_cases i
    · exact isBargainingUtility_sqrt two_pos
    · exact isBargainingUtility_sqrt one_pos
  · have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsq : ∀ z : ℝ, 0 ≤ z → √z * √z = z := fun z hz => Real.mul_self_sqrt hz
    intro k y hy
    have hy0 := hy.1 0
    have hy1 := hy.1 1
    have hs := hy.2.1
    have e0 := hsq _ hy0
    have e1 := hsq _ hy1
    simp only [Fin.sum_univ_two, kinkTransform, Matrix.cons_val_zero, Matrix.cons_val_one] at hs ⊢
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    fin_cases k
    · simp only [x, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one] at hs ⊢
      have a1 := min_le_right (2 * (2 * √(y 0))) (2 * √(y 0) + 1)
      have a2 := min_le_left (2 * (1 * √(y 1))) (1 * √(y 1) + 1)
      have b1 := mul_self_nonneg (√(y 0) - 1)
      have b2 := mul_self_nonneg (√(y 1) - 1)
      have r1 : min (2 * (2 * 1)) (2 * 1 + 1) = (3 : ℝ) := by norm_num
      have r2 : min (2 * (1 * 1)) (1 * 1 + 1) = (2 : ℝ) := by norm_num
      rw [r1, r2]
      linarith
    · simp only [x, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, h4]
        at hs ⊢
      have a1 := min_le_right (2 * (2 * √(y 0))) (2 * √(y 0) + 1)
      have a2 := min_le_right (2 * (1 * √(y 1))) (1 * √(y 1) + 1)
      have b1 := mul_self_nonneg (√(y 0) - 2)
      have b2 := mul_self_nonneg (√(y 1) - 1)
      have r1 : min (2 * (2 * 2)) (2 * 2 + 1) = (5 : ℝ) := by norm_num
      have r2 : min (2 * (1 * 1)) (1 * 1 + 1) = (2 : ℝ) := by norm_num
      rw [r1, r2]
      linarith

/-- A concrete dataset that satisfies the equivalent conditions: `(1, 2)`, `(3, 5)` and `(0, 0)`. -/
theorem theorem_10_8_instance : Comonotonic (![![1, 2], ![3, 5], ![0, 0]] : Fin 3 → Fin 2 → ℝ) := by
  constructor
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

/-- Bargaining has empirical content: the divisions `(1, 2)` and `(2, 1)` are not comonotonic. -/
theorem claim_10_3_testable : ¬ Comonotonic (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) := fun h => by
  have := h.1 0 1 0 1 (by norm_num)
  norm_num at this

/-- **"When disagreement points are unobservable the theories become non-testable"** (p. 157): for
every positive dataset there are disagreement points, below the observed divisions, for which the
linear utilities `u i z = z` rationalize the data by the utilitarian, the Nash and the egalitarian
theory. -/
theorem claim_10_5_unobserved_disagreement [Nonempty ι] {x : κ → ι → ℝ} (hx : ∀ k i, 0 < x k i) :
    ∃ d : κ → ι → ℝ, (∀ k i, 0 ≤ d k i ∧ d k i < x k i) ∧
      ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) (d k),
        ∑ i, (y i - d k i) ≤ ∑ i, (x k i - d k i) ∧
        ∏ i, (y i - d k i) ≤ ∏ i, (x k i - d k i) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i => y i - d k i) ≤
          Finset.univ.inf' Finset.univ_nonempty fun i => x k i - d k i := by
  let e : κ → ℝ := fun k => Finset.univ.inf' Finset.univ_nonempty (x k)
  have he0 : ∀ k, 0 < e k := fun k => (Finset.lt_inf'_iff _).2 fun i _ => hx k i
  have hle : ∀ k i, e k ≤ x k i := fun k i => Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨fun k i => x k i - e k, fun k i => ⟨sub_nonneg.2 (hle k i), sub_lt_self _ (he0 k)⟩,
    fun k y hy => ?_⟩
  obtain ⟨-, hs, hd⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ f g : ι → ℝ, ∑ i, f i ≤ ∑ i, g i → ∀ c : ι → ℝ,
        ∑ i, (f i - c i) ≤ ∑ i, (g i - c i) := fun f g h c => by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      exact sub_le_sub_right h _
    exact h0 y (x k) hs _
  · refine (claim_12_2_first_order (u := fun _ z => z) (d := fun i => x k i - e k)
      (fun _ => concaveOn_id (convex_Ici 0)) (fun _ => strictMono_id.strictMonoOn _)
      (fun i => sub_nonneg.2 (hle k i)) (fun i => sub_lt_self _ (he0 k))).2
      ⟨fun _ => 1, fun i z _ => by linarith, fun i j => by simp⟩ y hd hs
  · by_contra hcon
    have h1 : Finset.univ.inf' Finset.univ_nonempty (fun i => x k i - (x k i - e k)) = e k := by
      simp
    rw [h1, not_le] at hcon
    have h2 : ∀ i, e k < y i - (x k i - e k) := fun i =>
      hcon.trans_le (Finset.inf'_le (fun i => y i - (x k i - e k)) (Finset.mem_univ i))
    have h3 : ∑ i, x k i < ∑ i, y i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by linarith [h2 i]
    linarith

/-- With unobservable disagreement points the Nash bargaining theory is not testable even if the
utilities are known: for *every* profile of concave, continuous and strictly increasing utilities
and every positive dataset there are disagreement points that make the observed divisions Nash
solutions. -/
theorem claim_10_5_unobserved_disagreement_nash {u : ι → ℝ → ℝ}
    (hcu : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i)) (hu : ∀ i, StrictMonoOn (u i) (Set.Ici 0))
    (hcont : ∀ i, ContinuousOn (u i) (Set.Ici 0)) {x : κ → ι → ℝ} (hx : ∀ k i, 0 < x k i) :
    ∃ d : κ → ι → ℝ, (∀ k i, 0 ≤ d k i ∧ d k i < x k i) ∧
      ∀ k, MaximizesNashProduct u (d k) (x k) := by
  have key : ∀ k, ∃ d : ι → ℝ, (∀ i, 0 ≤ d i ∧ d i < x k i) ∧ MaximizesNashProduct u d (x k) := by
    intro k
    choose μ hμ using fun i => exists_halfLineSupergradient (hcu i) (hx k i)
    have hμ0 : ∀ i, 0 < μ i := fun i => (hμ i).pos (hu i) (hx k i).le
    have hgain : ∀ i, 0 < u i (x k i) - u i 0 := fun i =>
      sub_pos.2 (hu i Set.self_mem_Ici (Set.mem_Ici.2 (hx k i).le) (hx k i))
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i, t < (u i (x k i) - u i 0) / μ i := by
      refine Filter.eventually_all.2 fun i => ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos (hgain i) (hμ0 i))] with t ht
      exact ht.2
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have hex : ∀ i, ∃ d, 0 ≤ d ∧ d ≤ x k i ∧ u i d = u i (x k i) - t * μ i := by
      intro i
      have h1 := (lt_div_iff₀ (hμ0 i)).1 (ht i)
      have h2 := mul_pos ht0 (hμ0 i)
      obtain ⟨d, hd, hd'⟩ := intermediate_value_Icc (hx k i).le
        ((hcont i).mono fun r hr => hr.1)
        (show u i (x k i) - t * μ i ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
      exact ⟨d, hd.1, hd.2, hd'⟩
    choose d hd0 hdx hdv using hex
    have hlt : ∀ i, d i < x k i := fun i => by
      refine lt_of_le_of_ne (hdx i) fun h => ?_
      have h1 := hdv i
      rw [h] at h1
      linarith [mul_pos ht0 (hμ0 i)]
    refine ⟨d, fun i => ⟨hd0 i, hlt i⟩, (claim_12_2_first_order hcu hu hd0 hlt).2
      ⟨μ, hμ, fun i j => ?_⟩⟩
    have h1 : ∀ i, μ i / (u i (x k i) - u i (d i)) = 1 / t := fun i => by
      rw [hdv, sub_sub_cancel, div_eq_div_iff (mul_pos ht0 (hμ0 i)).ne' ht0.ne']
      ring
    rw [h1, h1]
  choose d hd hmax using key
  exact ⟨d, hd, hmax⟩

end CE.Games

set_option linter.style.longLine false
#print axioms CE.Games.GridStep
#print axioms CE.Games.GridFlat
#print axioms CE.Games.GridOrders
#print axioms CE.Games.GridOrders.mk
#print axioms CE.Games.GridOrders.row
#print axioms CE.Games.GridOrders.col
#print axioms CE.Games.GridOrders.crossing
#print axioms CE.Games.GridOrders.square
#print axioms CE.Games.StrictLoop
#print axioms CE.Games.grid_close_one
#print axioms CE.Games.grid_close_two
#print axioms CE.Games.GridHigh
#print axioms CE.Games.GridLow
#print axioms CE.Games.grid_high_or_low
#print axioms CE.Games.grid_exclusion
#print axioms CE.Games.grid_labels_absurd
#print axioms CE.Games.grid_no_strictLoop
#print axioms CE.Games.grid_exists_preference
#print axioms CE.Games.IsGameForm
#print axioms CE.Games.Deviates
#print axioms CE.Games.IsNash
#print axioms CE.Games.IsJoint
#print axioms CE.Games.ObservesAllForms
#print axioms CE.Games.StronglyNash
#print axioms CE.Games.WeaklyNash
#print axioms CE.Games.IsLine
#print axioms CE.Games.PersistentExpansion
#print axioms CE.Games.LineContraction
#print axioms CE.Games.PersistentContraction
#print axioms CE.Games.Deviates.refl
#print axioms CE.Games.Deviates.symm
#print axioms CE.Games.Deviates.trans
#print axioms CE.Games.Deviates.eq
#print axioms CE.Games.isNash_iff_update
#print axioms CE.Games.IsGameForm.nonempty
#print axioms CE.Games.isGameForm_pi
#print axioms CE.Games.isGameForm_of_deviates
#print axioms CE.Games.isGameForm_pair
#print axioms CE.Games.pair_eq_pi
#print axioms CE.Games.lineThrough
#print axioms CE.Games.lineThrough_eq_pi
#print axioms CE.Games.isGameForm_lineThrough
#print axioms CE.Games.isLine_of_deviates
#print axioms CE.Games.claim_10_1_isLine_iff
#print axioms CE.Games.StronglyNash.weakly
#print axioms CE.Games.claim_10_1_weak_no_content
#print axioms CE.Games.claim_10_1_one_player
#print axioms CE.Games.claim_10_1_join
#print axioms CE.Games.claim_10_1_meet
#print axioms CE.Games.claim_10_1_lattice_printed_false
#print axioms CE.Games.NashRevealed
#print axioms CE.Games.NashStrictlyRevealed
#print axioms CE.Games.LineStrictlyRevealed
#print axioms CE.Games.LineClosed
#print axioms CE.Games.NCongruent
#print axioms CE.Games.ObservesAllForms.lineClosed
#print axioms CE.Games.StronglyNash.of_transGen
#print axioms CE.Games.nCongruent_acyclic
#print axioms CE.Games.theorem_10_5
#print axioms CE.Games.claim_10_1_expansion_necessary
#print axioms CE.Games.claim_10_1_contraction_necessary
#print axioms CE.Games.mem_choice_of_pairs
#print axioms CE.Games.claim_10_1_pair_transitive
#print axioms CE.Games.nCongruent_of_persistent
#print axioms CE.Games.theorem_10_1
#print axioms CE.Games.theorem_10_2
#print axioms CE.Games.exists_two_players
#print axioms CE.Games.Deviates.eq_of_ne
#print axioms CE.Games.IsSquare
#print axioms CE.Games.IsSquare.mk
#print axioms CE.Games.IsSquare.ab
#print axioms CE.Games.IsSquare.bd
#print axioms CE.Games.IsSquare.de
#print axioms CE.Games.IsSquare.ea
#print axioms CE.Games.corners
#print axioms CE.Games.IsSquare.isGameForm
#print axioms CE.Games.IsSquare.isNash_iff
#print axioms CE.Games.twoPlayer_preference
#print axioms CE.Games.zeroSum
#print axioms CE.Games.Interchangeable
#print axioms CE.Games.zeroSum_isPreference
#print axioms CE.Games.claim_10_1_zeroSum_interchangeable
#print axioms CE.Games.theorem_10_6
#print axioms CE.Games.ParetoDominates
#print axioms CE.Games.ParetoRationalizes
#print axioms CE.Games.TeamRationalizable
#print axioms CE.Games.ParetoRationalizable
#print axioms CE.Games.claim_10_1_team_pareto
#print axioms CE.Games.claim_10_1_pareto_relation
#print axioms CE.Games.theorem_10_3_general
#print axioms CE.Games.theorem_10_3
#print axioms CE.Games.theorem_10_4_team
#print axioms CE.Games.theorem_10_4
#print axioms CE.Games.formChoice
#print axioms CE.Games.nashChoice
#print axioms CE.Games.nashChoice_all
#print axioms CE.Games.payoffPref
#print axioms CE.Games.payoffPref_isPreference
#print axioms CE.Games.isGameForm_univ
#print axioms CE.Games.IsGameForm.exists_finset
#print axioms CE.Games.coordPayoff
#print axioms CE.Games.coord_exists
#print axioms CE.Games.coordChoice
#print axioms CE.Games.coordChoice_univ
#print axioms CE.Games.theorem_10_1_instance
#print axioms CE.Games.claim_10_1_choice_not_product
#print axioms CE.Games.theorem_10_6_interchangeable_needed
#print axioms CE.Games.theorem_10_5_printed_pair_not_acyclic
#print axioms CE.Games.best_exists
#print axioms CE.Games.teamPayoff
#print axioms CE.Games.teamChoice
#print axioms CE.Games.claim_10_1_team_contraction
#print axioms CE.Games.teamPayoff_injective
#print axioms CE.Games.claim_10_1_pareto_not_nash
#print axioms CE.Games.theorem_10_2_instance
#print axioms CE.Games.paretoRationalizes_pair
#print axioms CE.Games.not_pareto_of_cycle
#print axioms CE.Games.cubePayoff
#print axioms CE.Games.cube_exists
#print axioms CE.Games.cubeChoice
#print axioms CE.Games.theorem_10_4_three_players_false
#print axioms CE.Games.squarePayoff
#print axioms CE.Games.square_exists
#print axioms CE.Games.squareChoice
#print axioms CE.Games.theorem_10_4_single_valued_needed
#print axioms CE.Games.sumPref
#print axioms CE.Games.sumPref_isPreference
#print axioms CE.Games.sum_exists
#print axioms CE.Games.sumChoice
#print axioms CE.Games.theorem_10_6_instance
#print axioms CE.Games.claim_10_1_footnote_3
#print axioms CE.Games.isGameForm_of_unique
#print axioms CE.Games.claim_10_5_gamma
#print axioms CE.Games.gammaAlphaChoice
#print axioms CE.Games.claim_10_1_line_contraction_independent
#print axioms CE.Games.gammaLineChoice
#print axioms CE.Games.claim_10_1_alpha_independent
#print axioms CE.Games.paretoPayoff
#print axioms CE.Games.paretoChoice
#print axioms CE.Games.theorem_10_3_single_valued_needed
#print axioms CE.Games.openDomainChoice
#print axioms CE.Games.theorem_10_5_line_closed_needed
#print axioms CE.Games.claim_10_5_one_budget
#print axioms CE.Games.OtherTypes
#print axioms CE.Games.joinType
#print axioms CE.Games.BayesianEnv
#print axioms CE.Games.BayesianEnv.mk
#print axioms CE.Games.BayesianEnv.utility
#print axioms CE.Games.BayesianEnv.belief
#print axioms CE.Games.BayesianEnv.belief_nonneg
#print axioms CE.Games.BayesianEnv.belief_sum
#print axioms CE.Games.interim
#print axioms CE.Games.Matters
#print axioms CE.Games.StronglyRationalizesMechanism
#print axioms CE.Games.IsBayesNash
#print axioms CE.Games.uniformEnv
#print axioms CE.Games.uniformEnv_strong
#print axioms CE.Games.theorem_10_7
#print axioms CE.Games.theorem_10_7_common_prior
#print axioms CE.Games.claim_10_2_truthful
#print axioms CE.Games.claim_10_2_not_unique
#print axioms CE.Games.theorem_10_7_empty_types
#print axioms CE.Games.reportCoef
#print axioms CE.Games.claim_10_2_display_10_2
#print axioms CE.Games.joinType_other
#print axioms CE.Games.claim_10_2_display_10_3
#print axioms CE.Games.claim_10_2_display_10_4
#print axioms CE.Games.IsAggregateMatching
#print axioms CE.Games.IsMatchingProfile
#print axioms CE.Games.BlockingPair
#print axioms CE.Games.IsStableMatching
#print axioms CE.Games.StableRationalizable
#print axioms CE.Games.MatchVertex
#print axioms CE.Games.matchGraph
#print axioms CE.Games.isAggregateMatching_self
#print axioms CE.Games.IsGraphPath
#print axioms CE.Games.MinimalPath
#print axioms CE.Games.IsClosedPath
#print axioms CE.Games.cycleArc
#print axioms CE.Games.PrintedMinimalCycle
#print axioms CE.Games.PrintedMinimalCycleUnoriented
#print axioms CE.Games.MinimalCycle
#print axioms CE.Games.SameCycle
#print axioms CE.Games.CyclesConnected
#print axioms CE.Games.reachable_iff_path
#print axioms CE.Games.zmod_cast_ne_zero
#print axioms CE.Games.zmod_exists_add
#print axioms CE.Games.claim_10_4_printed_minimal_cycle
#print axioms CE.Games.claim_10_4_printed_minimal_cycle_of_adj
#print axioms CE.Games.claim_10_4_printed_minimal_cycle_unoriented
#print axioms CE.Games.minimalCycle_iff_chordless
#print axioms CE.Games.sameCycle_iff_range
#print axioms CE.Games.IsEnd
#print axioms CE.Games.IsOrientation
#print axioms CE.Games.IsEnd.eq_or_eq
#print axioms CE.Games.IsEnd.eq_of_two
#print axioms CE.Games.IsEnd.isLeft_ne
#print axioms CE.Games.matchGraph_adj_iff
#print axioms CE.Games.isStrictPreference_of_injective
#print axioms CE.Games.strictPart_of_not
#print axioms CE.Games.IsStableMatching.worst
#print axioms CE.Games.StableRationalizable.exists_orientation
#print axioms CE.Games.rowRank
#print axioms CE.Games.colRank
#print axioms CE.Games.rankPref
#print axioms CE.Games.rankPref_isStrictPreference
#print axioms CE.Games.rankPref_strict
#print axioms CE.Games.rankPref_of_lt
#print axioms CE.Games.IsOrientation.isStable
#print axioms CE.Games.stableRationalizable_iff_orientation
#print axioms CE.Games.MinimalCycle.exists_nodes
#print axioms CE.Games.claim_10_4_flow_ends
#print axioms CE.Games.MinimalCycle.exists_flow
#print axioms CE.Games.FlowStep
#print axioms CE.Games.FlowReached
#print axioms CE.Games.flowReached_closed
#print axioms CE.Games.exists_common_end
#print axioms CE.Games.range_subset_of_common_end
#print axioms CE.Games.IsOrientation.range_eq
#print axioms CE.Games.endSet
#print axioms CE.Games.mem_endSet
#print axioms CE.Games.endsOf
#print axioms CE.Games.mem_endsOf
#print axioms CE.Games.exists_minimalCycle_of_walk
#print axioms CE.Games.exists_minimalCycle_of_noLeaf
#print axioms CE.Games.exists_minimalCycle_of_card
#print axioms CE.Games.HasTwoConnectedCycles
#print axioms CE.Games.hasTwoConnectedCycles_of_card
#print axioms CE.Games.theorem_10_9
#print axioms CE.Games.exampleMatching
#print axioms CE.Games.not_stableRationalizable_of_card
#print axioms CE.Games.claim_10_4_example_not_rationalizable
#print axioms CE.Games.claim_10_4_example_two_cycles
#print axioms CE.Games.exampleCycle
#print axioms CE.Games.claim_10_4_example_cycle
#print axioms CE.Games.stableRationalizable_row
#print axioms CE.Games.theorem_10_9_printed_false
#print axioms CE.Games.theorem_10_9_printed_false_unoriented
#print axioms CE.Games.PointsTo
#print axioms CE.Games.pointsTo_total
#print axioms CE.Games.PointsTo.asymm
#print axioms CE.Games.claim_10_4_right_angle
#print axioms CE.Games.claim_10_4_path_points_away
#print axioms CE.Games.claim_10_4_flow
#print axioms CE.Games.claim_10_4_leaving_edge
#print axioms CE.Games.claim_10_4_example_step
#print axioms CE.Games.claim_10_4_example_leaving
#print axioms CE.Games.cornerMatching
#print axioms CE.Games.cornerCycle
#print axioms CE.Games.claim_10_4_leaving_printed_false
#print axioms CE.Games.SameMargins
#print axioms CE.Games.TransferRationalizable
#print axioms CE.Games.MenOptimalRationalizable
#print axioms CE.Games.WomenOptimalRationalizable
#print axioms CE.Games.NoMinimalCycle
#print axioms CE.Games.exists_lt_of_sum_eq
#print axioms CE.Games.exists_ne_of_sum_eq
#print axioms CE.Games.exists_alternating
#print axioms CE.Games.exists_shifted
#print axioms CE.Games.TransferRationalizable.noMinimalCycle
#print axioms CE.Games.NoMinimalCycle.transferRationalizable
#print axioms CE.Games.IsStableMatching.of_support
#print axioms CE.Games.MenOptimalRationalizable.noMinimalCycle
#print axioms CE.Games.rowRank_eq
#print axioms CE.Games.rowRank_eq_zero
#print axioms CE.Games.colRank_eq_zero
#print axioms CE.Games.le_of_noMinimalCycle
#print axioms CE.Games.NoMinimalCycle.menOptimalRationalizable
#print axioms CE.Games.transferRationalizable_swap
#print axioms CE.Games.womenOptimalRationalizable_iff_swap
#print axioms CE.Games.claim_10_5_transfers
#print axioms CE.Games.squareMatching
#print axioms CE.Games.squareCycle
#print axioms CE.Games.claim_10_5_transfers_strict
#print axioms CE.Games.claim_10_5_transfers_instance
#print axioms CE.Games.IsHalfLineSupergradient
#print axioms CE.Games.MaximizesNashProduct
#print axioms CE.Games.exists_separating
#print axioms CE.Games.exists_halfLineSupergradient
#print axioms CE.Games.IsHalfLineSupergradient.pos
#print axioms CE.Games.chord_le
#print axioms CE.Games.nashProduct_lt
#print axioms CE.Games.MaximizesNashProduct.slope_le
#print axioms CE.Games.claim_12_2_first_order
#print axioms CE.Games.claim_12_2_unique_maximizer
#print axioms CE.Games.claim_12_2_weighted_sum
#print axioms CE.Games.NashBargainingRationalizable
#print axioms CE.Games.WeaklyNashBargainingRationalizable
#print axioms CE.Games.bargainingPoint
#print axioms CE.Games.BargainingSystem
#print axioms CE.Games.PrintedBargainingSystem
#print axioms CE.Games.ValueBargainingSystem
#print axioms CE.Games.exists_finite_supergradient
#print axioms CE.Games.bargainingPoint_nonneg
#print axioms CE.Games.system_marginal_pos_of_lt
#print axioms CE.Games.BargainingSystem.exists_pos
#print axioms CE.Games.exists_envelope
#print axioms CE.Games.proposition_12_2
#print axioms CE.Games.kinkedUtility
#print axioms CE.Games.kinkedUtility_concave
#print axioms CE.Games.kinkedUtility_strictMono
#print axioms CE.Games.kinkedUtility_supergradient
#print axioms CE.Games.kinkDivision
#print axioms CE.Games.kinkDisagreement
#print axioms CE.Games.kink_data
#print axioms CE.Games.kink_rationalizable
#print axioms CE.Games.kink_no_value_solution
#print axioms CE.Games.kink_points
#print axioms CE.Games.proposition_12_2_printed_false
#print axioms CE.Games.proposition_12_2_printed_false_values
#print axioms CE.Games.ValueBargainingSystem.bargainingSystem
#print axioms CE.Games.claim_12_2_marginal_can_be_negative
#print axioms CE.Games.claim_12_2_weakly_monotonic_trivial
#print axioms CE.Games.claim_12_2_not_rationalizable
#print axioms CE.Games.claim_12_2_weakly_monotonic_printed_false
#print axioms CE.Games.claim_12_2_product_not_convex
#print axioms CE.Games.claim_12_2_product_strictQuasiconcave
#print axioms CE.Games.UtilityGainsExact
#print axioms CE.Games.UtilityGains
#print axioms CE.Games.claim_12_2_gains_not_convex
#print axioms CE.Games.claim_12_2_gains_convex
#print axioms CE.Games.divisionSet
#print axioms CE.Games.Comonotonic
#print axioms CE.Games.IsBargainingUtility
#print axioms CE.Games.IsBargainingUtility.mk
#print axioms CE.Games.IsBargainingUtility.zero
#print axioms CE.Games.IsBargainingUtility.strictMono
#print axioms CE.Games.IsBargainingUtility.strictConcave
#print axioms CE.Games.IsBargainingUtility.continuousOn
#print axioms CE.Games.IsBargainingUtility.smooth
#print axioms CE.Games.IsBargainingUtility.inada
#print axioms CE.Games.IsBargainingTransform
#print axioms CE.Games.IsBargainingTransform.mk
#print axioms CE.Games.IsBargainingTransform.strictMono
#print axioms CE.Games.IsBargainingTransform.ne_top
#print axioms CE.Games.IsBargainingTransform.concave
#print axioms CE.Games.SmoothTransform
#print axioms CE.Games.GRationalizable
#print axioms CE.Games.MaxminRationalizable
#print axioms CE.Games.UtilitarianRationalizable
#print axioms CE.Games.NashRationalizable
#print axioms CE.Games.claim_10_3_normalization
#print axioms CE.Games.ereal_coe_sum
#print axioms CE.Games.exists_transfer
#print axioms CE.Games.transfer_le
#print axioms CE.Games.IsBargainingTransform.coe_toReal
#print axioms CE.Games.IsBargainingTransform.ne_bot
#print axioms CE.Games.IsBargainingTransform.toReal_lt
#print axioms CE.Games.IsBargainingTransform.toReal_concaveOn
#print axioms CE.Games.IsBargainingUtility.pos
#print axioms CE.Games.IsBargainingUtility.nonneg
#print axioms CE.Games.IsBargainingUtility.differentiableAt
#print axioms CE.Games.IsBargainingUtility.exists_steep
#print axioms CE.Games.shares_pos
#print axioms CE.Games.foc_eq
#print axioms CE.Games.GRationalizable.comonotonic
#print axioms CE.Games.claim_10_3_maxmin_equal
#print axioms CE.Games.comonotonic_of_equal
#print axioms CE.Games.MaxminRationalizable.comonotonic
#print axioms CE.Games.IsMarginal
#print axioms CE.Games.marginalPiece
#print axioms CE.Games.marginalPiece_of_ge
#print axioms CE.Games.marginalPiece_integral
#print axioms CE.Games.isMarginal_add_piece
#print axioms CE.Games.exists_marginal_step
#print axioms CE.Games.exists_marginals
#print axioms CE.Games.rootPiece
#print axioms CE.Games.rootPiece_zero
#print axioms CE.Games.rootPiece_of_ge
#print axioms CE.Games.continuous_rootPiece
#print axioms CE.Games.hasDerivAt_posPart_sq
#print axioms CE.Games.hasDerivAt_rootPiece
#print axioms CE.Games.constructedUtility
#print axioms CE.Games.isBargainingUtility_constructed
#print axioms CE.Games.le_tangent
#print axioms CE.Games.exists_common_utilities
#print axioms CE.Games.claim_10_3_aggregator
#print axioms CE.Games.sum_eq_bot
#print axioms CE.Games.IsBargainingTransform.sum_eq_coe
#print axioms CE.Games.IsBargainingTransform.sum_lt
#print axioms CE.Games.IsBargainingTransform.sum_quasiconcave
#print axioms CE.Games.min_aggregator
#print axioms CE.Games.theorem_10_8_common_utilities
#print axioms CE.Games.claim_10_3_same_utilities
#print axioms CE.Games.theorem_10_8
#print axioms CE.Games.isBargainingTransform_coe
#print axioms CE.Games.smoothTransform_coe
#print axioms CE.Games.logTransform
#print axioms CE.Games.logTransform_zero
#print axioms CE.Games.logTransform_of_pos
#print axioms CE.Games.isBargainingTransform_log
#print axioms CE.Games.smoothTransform_log
#print axioms CE.Games.sum_logTransform
#print axioms CE.Games.claim_10_3_nash_is_log
#print axioms CE.Games.claim_10_3_nash_rationalizable_iff
#print axioms CE.Games.claim_10_3_utilitarian_rationalizable_iff
#print axioms CE.Games.claim_10_3_observational_equivalence
#print axioms CE.Games.claim_10_3_one_profile
#print axioms CE.Games.isBargainingUtility_sqrt
#print axioms CE.Games.kinkTransform
#print axioms CE.Games.isBargainingTransform_kink
#print axioms CE.Games.theorem_10_8_smoothness_needed
#print axioms CE.Games.theorem_10_8_instance
#print axioms CE.Games.claim_10_3_testable
#print axioms CE.Games.claim_10_5_unobserved_disagreement
#print axioms CE.Games.claim_10_5_unobserved_disagreement_nash
