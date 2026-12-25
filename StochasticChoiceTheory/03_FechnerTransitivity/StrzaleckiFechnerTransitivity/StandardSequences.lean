/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiFechnerTransitivity.Fechnerian

/-!
# Standard sequences

Tools for Theorem 3.21 (Strzalecki, *Stochastic Choice Theory*, p. 38; Debreu 1958), which the book
only cites. The proof here is our own.

Fix `ρ` with the Quadruple condition and Richness. For a level `t > 1/2` the statement
`Steps ρ t n x y` says that one can go up from `y` to `x` in `n` steps, each of which is chosen over
the preceding one with probability at least `t`.

* The number of steps from `y` to `x` depends only on `ρ(x, y)` (`Steps.congr`).
* It is additive up to one step (`Steps.trans`, `Steps.split`).
* It is finite (`exists_not_steps`): this is the Archimedean property, and it is where Richness and
  the boundedness of `ρ` are used.
* The numbers of steps for two pairs are comparable, uniformly in `t` (`steps_le_mul`), and they
  are unbounded as `t` decreases to `1/2` (`exists_level`).
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility

variable {X : Type*} {ρ : SCF X}

/-! ### Consequences of the Quadruple condition -/

/-- `ρ(x, y) ≥ 1/2` iff `ρ(x, w) ≥ ρ(y, w)`. -/
theorem QuadrupleCondition.half_le_iff (hQ : QuadrupleCondition ρ) (x y w : X) :
    1 / 2 ≤ ρ.binary x y ↔ ρ.binary y w ≤ ρ.binary x w := by
  rw [← ρ.binary_self w]
  exact hQ x y w w

/-- `ρ(x, y) ≥ 1/2` iff `ρ(w, x) ≤ ρ(w, y)`. -/
theorem QuadrupleCondition.half_le_iff_right (hQ : QuadrupleCondition ρ) (x y w : X) :
    1 / 2 ≤ ρ.binary x y ↔ ρ.binary w x ≤ ρ.binary w y := by
  rw [hQ.half_le_iff x y w, binary_swap ρ x w, binary_swap ρ y w]
  constructor <;> intro h <;> linarith

theorem QuadrupleCondition.half_le_trans (hQ : QuadrupleCondition ρ) {x y z : X}
    (h1 : 1 / 2 ≤ ρ.binary x y) (h2 : 1 / 2 ≤ ρ.binary y z) : 1 / 2 ≤ ρ.binary x z :=
  h2.trans ((hQ.half_le_iff x y z).1 h1)

/-- Equal probabilities can be exchanged: `ρ(x, y) = ρ(x', y')` iff `ρ(x, x') = ρ(y, y')`. -/
theorem QuadrupleCondition.eq_iff (hQ : QuadrupleCondition ρ) (x y x' y' : X) :
    ρ.binary x y = ρ.binary x' y' ↔ ρ.binary x x' = ρ.binary y y' := by
  have h1 := hQ x y y' x'
  have h2 := hQ x' y' y x
  rw [binary_swap ρ y y', binary_swap ρ x x'] at h2
  constructor <;> intro h
  · exact le_antisymm (by linarith [h2.1 h.le]) (h1.1 h.ge)
  · exact le_antisymm (h2.2 (by linarith)) (h1.2 h.ge)

theorem half_le_total (ρ : SCF X) (x y : X) :
    1 / 2 ≤ ρ.binary x y ∨ 1 / 2 ≤ ρ.binary y x := by
  by_contra! h
  linarith [ρ.binary_add x y]

/-- Richness in the second argument. -/
theorem Richness.right (hR : Richness ρ) (x y z : X) (α : ℝ) (h1 : ρ.binary y x ≤ α)
    (h2 : α ≤ ρ.binary y z) : ∃ w, ρ.binary y w = α := by
  rw [binary_swap ρ x y] at h1
  rw [binary_swap ρ z y] at h2
  obtain ⟨w, hw⟩ := hR z y x (1 - α) (by linarith) (by linarith)
  exact ⟨w, by rw [binary_swap ρ w y, hw]; ring⟩

/-! ### Counting steps -/

/-- `Steps ρ t n x y`: there are points `y = q_0, q_1, …, q_n` with `ρ(q_{i+1}, q_i) ≥ t` for all
`i < n` and `ρ(x, q_n) ≥ 1/2`. -/
def Steps (ρ : SCF X) (t : ℝ) : ℕ → X → X → Prop
  | 0, x, y => 1 / 2 ≤ ρ.binary x y
  | n + 1, x, y => ∃ z, t ≤ ρ.binary z y ∧ Steps ρ t n x z

theorem steps_zero {t : ℝ} {x y : X} : Steps ρ t 0 x y ↔ 1 / 2 ≤ ρ.binary x y := Iff.rfl

theorem steps_succ {t : ℝ} {n : ℕ} {x y : X} :
    Steps ρ t (n + 1) x y ↔ ∃ z, t ≤ ρ.binary z y ∧ Steps ρ t n x z := Iff.rfl

theorem Steps.half_le (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ} :
    ∀ {x y : X}, Steps ρ t n x y → 1 / 2 ≤ ρ.binary x y := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    rintro x y ⟨z, h1, h2⟩
    exact hQ.half_le_trans (ih h2) (ht.trans h1)

/-- Fewer steps are possible if more are. -/
theorem Steps.of_succ (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ} :
    ∀ {x y : X}, Steps ρ t (n + 1) x y → Steps ρ t n x y := by
  induction n with
  | zero => exact fun h => h.half_le hQ ht
  | succ n ih =>
    rintro x y ⟨z, h1, h2⟩
    exact ⟨z, h1, ih h2⟩

theorem Steps.of_le (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (h : Steps ρ t n x y) : Steps ρ t m x y := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (h.of_succ hQ ht)

/-- The starting point can be lowered. -/
theorem Steps.lower (hQ : QuadrupleCondition ρ) {t : ℝ} {n : ℕ} {x y z : X}
    (h : Steps ρ t n x y) (hyz : 1 / 2 ≤ ρ.binary y z) : Steps ρ t n x z := by
  cases n with
  | zero => exact hQ.half_le_trans h hyz
  | succ n =>
    obtain ⟨w, h1, h2⟩ := h
    exact ⟨w, h1.trans ((hQ.half_le_iff_right y z w).1 hyz), h2⟩

/-- The end point can be raised. -/
theorem Steps.raise (hQ : QuadrupleCondition ρ) {t : ℝ} {n : ℕ} {x x' : X}
    (hx : 1 / 2 ≤ ρ.binary x' x) : ∀ {y : X}, Steps ρ t n x y → Steps ρ t n x' y := by
  induction n with
  | zero => exact fun h => hQ.half_le_trans hx h
  | succ n ih =>
    rintro y ⟨z, h1, h2⟩
    exact ⟨z, h1, ih h2⟩

/-- Sequences of steps can be put together. -/
theorem Steps.trans (hQ : QuadrupleCondition ρ) {t : ℝ} {m n : ℕ} {x y : X}
    (h : Steps ρ t n x y) : ∀ {z : X}, Steps ρ t m y z → Steps ρ t (n + m) x z := by
  induction m with
  | zero => exact fun h' => h.lower hQ h'
  | succ m ih =>
    rintro z ⟨w, h1, h2⟩
    exact ⟨w, h1, ih h2⟩

/-- A sequence of steps is cut into two at any point, and at most one step is lost. -/
theorem Steps.split (hQ : QuadrupleCondition ρ) {t : ℝ} {n : ℕ} {x y : X}
    (hxy : 1 / 2 ≤ ρ.binary x y) : ∀ {z : X}, Steps ρ t n x z → 1 / 2 ≤ ρ.binary y z →
      ∃ m k, Steps ρ t m y z ∧ Steps ρ t k x y ∧ n ≤ m + k + 1 := by
  induction n with
  | zero => exact fun _ h2 => ⟨0, 0, h2, hxy, Nat.zero_le _⟩
  | succ n ih =>
    rintro z ⟨w, h1, h2⟩ hyz
    rcases half_le_total ρ y w with h3 | h3
    · obtain ⟨m, k, hm, hk, hn⟩ := ih h2 h3
      exact ⟨m + 1, k, ⟨w, h1, hm⟩, hk, by omega⟩
    · exact ⟨0, n, hyz, h2.lower hQ h3, by omega⟩

/-- **The number of steps depends only on the probability.** -/
theorem Steps.congr (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ}
    {x x' : X} : ∀ {y y' : X}, ρ.binary x y = ρ.binary x' y' → Steps ρ t n x y →
      Steps ρ t n x' y' := by
  induction n with
  | zero => exact fun h h' => (steps_zero.1 h').trans h.le
  | succ n ih =>
    rintro y y' h ⟨z, h1, h2⟩
    have h3 : ρ.binary z y ≤ ρ.binary x y := (hQ.half_le_iff x z y).1 (h2.half_le hQ ht)
    obtain ⟨z', hz'⟩ := hR y' y' x' (ρ.binary z y) (by rw [ρ.binary_self]; exact ht.trans h1)
      (h3.trans h.le)
    refine ⟨z', h1.trans hz'.ge, ih ?_ h2⟩
    rw [hQ.eq_iff] at h ⊢
    exact h.trans ((hQ.eq_iff z y z' y').1 hz'.symm).symm

/-! ### The Archimedean property -/

/-- If no `n` steps lead from `y` to `w` and `z` is less than a step above `w`, then no `n + 1`
steps lead from `y` to `z`. -/
theorem not_steps_of_near (hQ : QuadrupleCondition ρ) {t : ℝ} (ht : 1 / 2 ≤ t) {n : ℕ} {w y z : X}
    (hw : ¬ Steps ρ t n w y) (hwy : 1 / 2 ≤ ρ.binary w y) (hz : 1 / 2 ≤ ρ.binary z w)
    (hzt : ρ.binary z w < t) : ¬ Steps ρ t (n + 1) z y := fun h => by
  obtain ⟨m, k, hm, hk, hn⟩ := h.split hQ hz hwy
  cases k with
  | zero => exact hw (hm.of_le hQ ht (by omega))
  | succ k =>
    obtain ⟨u, h1, h2⟩ := hk
    exact absurd (h1.trans ((hQ.half_le_iff z u w).1 (h2.half_le hQ ht))) (not_le.2 hzt)

/-- **The Archimedean property**: for a level `t > 1/2` only finitely many steps lead from `y` to
`x`. -/
theorem exists_not_steps (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 < t)
    (x y : X) : ∃ n, ¬ Steps ρ t n x y := by
  by_cases hxy : 1 / 2 ≤ ρ.binary x y
  swap
  · exact ⟨0, hxy⟩
  let S : Set ℝ := {r | ∃ z, 1 / 2 ≤ ρ.binary z y ∧ 1 / 2 ≤ ρ.binary x z ∧
    (∃ n, ¬ Steps ρ t n z y) ∧ ρ.binary z y = r}
  have hyS : (1 / 2 : ℝ) ∈ S := by
    refine ⟨y, (ρ.binary_self y).ge, hxy, ⟨1, ?_⟩, ρ.binary_self y⟩
    rintro ⟨z, h1, h2 : 1 / 2 ≤ ρ.binary y z⟩
    linarith [ρ.binary_add y z]
  have hSle : ∀ r ∈ S, r ≤ ρ.binary x y := by
    rintro r ⟨z, -, h2, -, rfl⟩
    exact (hQ.half_le_iff x z y).1 h2
  have hbdd : BddAbove S := ⟨_, hSle⟩
  have hs1 := le_csSup hbdd hyS
  obtain ⟨z, hz⟩ := hR y y x (sSup S) (by rwa [ρ.binary_self]) (csSup_le ⟨_, hyS⟩ hSle)
  have hzy : 1 / 2 ≤ ρ.binary z y := by rwa [hz]
  have hxz : 1 / 2 ≤ ρ.binary x z :=
    (hQ.half_le_iff x z y).2 (by rw [hz]; exact csSup_le ⟨_, hyS⟩ hSle)
  -- a point `w` with finitely many steps, less than a step below `z`
  obtain ⟨w, hwy, hzw, hzwt, n, hn⟩ : ∃ w, 1 / 2 ≤ ρ.binary w y ∧ 1 / 2 ≤ ρ.binary z w ∧
      ρ.binary z w < t ∧ ∃ n, ¬ Steps ρ t n w y := by
    rcases hzy.eq_or_lt with h | h
    · obtain ⟨u, h1, -, h2, -⟩ := hyS
      exact ⟨y, (ρ.binary_self y).ge, hzy, h ▸ ht, 1, by
        rintro ⟨u, h1, h2 : 1 / 2 ≤ ρ.binary y u⟩
        linarith [ρ.binary_add y u]⟩
    · obtain ⟨a, ha1, ha2⟩ := exists_between (lt_min h ht)
      obtain ⟨w, hw⟩ := hR.right z z y a (by rw [ρ.binary_self]; exact ha1.le)
        (ha2.le.trans (min_le_left _ _))
      have hwy : ρ.binary w y < sSup S := by
        rw [← hz]
        by_contra! h3
        have h4 := (hQ.half_le_iff w z y).2 h3
        linarith [ρ.binary_add w z]
      have hyw : 1 / 2 ≤ ρ.binary w y :=
        (hQ.half_le_iff_right w y z).2 (by rw [hw]; exact ha2.le.trans (min_le_left _ _))
      obtain ⟨r, ⟨u, -, -, ⟨n, hn⟩, rfl⟩, hru⟩ := exists_lt_of_lt_csSup ⟨_, hyS⟩ hwy
      refine ⟨w, hyw, by rw [hw]; exact ha1.le, by rw [hw]; exact ha2.trans_le (min_le_right _ _),
        n, fun h5 => hn (h5.raise hQ ((hQ.half_le_iff u w y).2 hru.le))⟩
  -- `x` is less than a step above `w`, or `z` was not the supremum
  rcases lt_or_ge (ρ.binary x w) t with h | h
  · exact ⟨n + 1, not_steps_of_near hQ ht.le hn hwy (hQ.half_le_trans hxz hzw) h⟩
  · exfalso
    obtain ⟨a, ha1, ha2⟩ := exists_between hzwt
    obtain ⟨u, hu⟩ := hR z w x a ha1.le (ha2.le.trans h)
    have huw : 1 / 2 ≤ ρ.binary u w := by rw [hu]; exact hzw.trans ha1.le
    have huz : ρ.binary z y < ρ.binary u y := by
      by_contra! h3
      have h4 := (hQ.half_le_iff z u w).1 ((hQ.half_le_iff z u y).2 h3)
      linarith
    have hxu : 1 / 2 ≤ ρ.binary x u := (hQ.half_le_iff x u w).2 (by rw [hu]; exact ha2.le.trans h)
    have := le_csSup hbdd ⟨u, hQ.half_le_trans huw hwy, hxu,
      ⟨n + 1, not_steps_of_near hQ ht.le hn hwy huw (hu ▸ ha2)⟩, rfl⟩
    linarith

/-! ### Comparison of two pairs -/

/-- For a level below `1/2` any number of steps is possible. -/
theorem steps_of_low {s : ℝ} (hs : s ≤ 1 / 2) {x y : X} (h : 1 / 2 ≤ ρ.binary x y) :
    ∀ n, Steps ρ s n x y
  | 0 => h
  | n + 1 => ⟨y, by rwa [ρ.binary_self], steps_of_low hs h n⟩

/-- If at most `N` steps lead from `y` to `x`, and less than `n` large steps of size `ρ(x, y)` lead
from `y'` to `x'`, then at most `n (N + 1)` steps lead from `y'` to `x'`. -/
theorem steps_le_mul (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 ≤ t)
    {x y x' : X} {N : ℕ} (hN : ∀ j, Steps ρ t j x y → j ≤ N) {n : ℕ} :
    ∀ {y' : X}, ¬ Steps ρ (ρ.binary x y) n x' y' → ∀ k, Steps ρ t k x' y' → k ≤ n * (N + 1) := by
  induction n with
  | zero => exact fun h k hk => absurd (hk.half_le hQ ht) h
  | succ n ih =>
    intro y' h k hk
    have hxy' := hk.half_le hQ ht
    rcases lt_or_ge (ρ.binary x' y') (ρ.binary x y) with h1 | h1
    · obtain ⟨w, hw⟩ := hR y y x (ρ.binary x' y') (by rwa [ρ.binary_self]) h1.le
      have h2 := hN k ((hk.congr hQ hR ht hw.symm).raise hQ ((hQ.half_le_iff x w y).2 (hw ▸ h1.le)))
      nlinarith
    · by_cases h0 : 1 / 2 ≤ ρ.binary x y
      · obtain ⟨z, hz⟩ := hR y' y' x' (ρ.binary x y) (by rwa [ρ.binary_self]) h1
        have hxz : 1 / 2 ≤ ρ.binary x' z := (hQ.half_le_iff x' z y').2 (hz ▸ h1)
        obtain ⟨m, j, hm, hj, hk'⟩ := hk.split hQ hxz (hz ▸ h0)
        have h2 := hN m (hm.congr hQ hR ht hz)
        have h3 := ih (fun h4 => h ⟨z, hz.ge, h4⟩) j hj
        rw [Nat.succ_mul]
        omega
      · exact absurd (steps_of_low (not_le.1 h0).le hxy' (n + 1)) h

/-- **Small steps are many**: if `ρ(x, y) > 1/2`, then for every `k` there are at least `k` steps
from `y` to `x` for all levels `t` close to `1/2`. -/
theorem exists_level (hQ : QuadrupleCondition ρ) (hR : Richness ρ) (k : ℕ) {x : X} :
    ∀ {y : X}, 1 / 2 < ρ.binary x y → ∃ t₀ > 1 / 2, ∀ t ≤ t₀, Steps ρ t k x y := by
  induction k with
  | zero => exact fun h => ⟨1, by norm_num, fun _ _ => h.le⟩
  | succ k ih =>
    intro y h
    obtain ⟨a, ha1, ha2⟩ := exists_between h
    obtain ⟨z, hz⟩ := hR y y x a (by rw [ρ.binary_self]; exact ha1.le) ha2.le
    have hxz : 1 / 2 < ρ.binary x z := by
      by_contra! h1
      have h2 := (hQ.half_le_iff z x y).1 (by linarith [ρ.binary_add x z])
      linarith
    obtain ⟨t₀, h1, h2⟩ := ih hxz
    exact ⟨min t₀ a, lt_min h1 ha1, fun t ht => ⟨z, hz ▸ ht.trans (min_le_right _ _),
      h2 t (ht.trans (min_le_left _ _))⟩⟩

end Strzalecki.FechnerTransitivity
