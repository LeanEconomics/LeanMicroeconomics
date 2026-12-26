/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import Mathlib.Data.Nat.ModEq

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
