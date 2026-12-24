/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Nat.ModEq
import TopkisSupermodularGames.AlgorithmChains
import TopkisSupermodularGames.AlgorithmTools

/-!
# Algorithm 4.3.1 (round-robin optimization): definition and general facts

Topkis, *Supermodularity and Complementarity*, pp. 185-188.

`G.roundRobin k i` is the joint strategy `x^{k,i}` of Algorithm 4.3.1, or `none` if the algorithm
has stopped. The players are `Fin n`, so player `i + 1` of the book is `⟨i, _⟩`. The step from
`x^{k,i}` to `x^{k,i+1}` is iteration `k n + i + 1` of step (b).

* `Game.GeneratesRoundRobin G x`: the algorithm does not stop and generates `x`.
* `roundRobinIterate x t`: the joint strategy after `t` iterations of step (b).
* `Game.IsBestReplyRun G x`: like the algorithm, but with any feasible start and any best response.

Several facts hold for each run in which the joint strategies increase, whatever best responses are
chosen; this is used for the remark on p. 195.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {n : ℕ} {X : Fin n → Type*}

namespace Game

/-- **Algorithm 4.3.1** (Topkis, p. 186). Step (a): `x^{0,0}` is the least element of `S`. Step (b):
`x^{k,i+1}` is `x^{k,i}` with the strategy of the next player replaced by the least best response.
Step (c): `x^{k+1,0} = x^{k,n}`. The value is `none` once the algorithm has stopped, and for
`i > n`. -/
noncomputable def roundRobin [∀ i, PartialOrder (X i)] (G : Game (Fin n) X) :
    ℕ → ℕ → Option (∀ i, X i)
  | 0, 0 => leastOf G.S
  | k + 1, 0 => G.roundRobin k n
  | k, i + 1 =>
    if h : i < n then
      (G.roundRobin k i).bind fun x =>
        (leastOf (G.bestResponse ⟨i, h⟩ x)).map (Function.update x ⟨i, h⟩)
    else none
termination_by k i => (k, i)

/-- Algorithm 4.3.1 does not stop and generates the joint strategies `x k i`, `0 ≤ i ≤ n`. -/
def GeneratesRoundRobin [∀ i, PartialOrder (X i)] (G : Game (Fin n) X)
    (x : ℕ → ℕ → ∀ i, X i) : Prop :=
  ∀ k i, i ≤ n → G.roundRobin k i = some (x k i)

/-- A run of round-robin optimization with any feasible start and any best responses. -/
structure IsBestReplyRun (G : Game (Fin n) X) (x : ℕ → ℕ → ∀ i, X i) : Prop where
  start : x 0 0 ∈ G.S
  best : ∀ k i, ∀ h : i < n, x k (i + 1) ⟨i, h⟩ ∈ G.bestResponse ⟨i, h⟩ (x k i)
  same : ∀ k i, i < n → ∀ j : Fin n, (j : ℕ) ≠ i → x k (i + 1) j = x k i j
  turn : ∀ k, x (k + 1) 0 = x k n

end Game

/-- The joint strategy after `t` iterations of step (b) of Algorithm 4.3.1. -/
def roundRobinIterate (x : ℕ → ℕ → ∀ i, X i) (t : ℕ) : ∀ i, X i := x (t / n) (t % n)

/-- Step (b) of Algorithm 4.3.1. -/
theorem roundRobin_succ [∀ i, PartialOrder (X i)] (G : Game (Fin n) X) (k i : ℕ) (h : i < n) :
    G.roundRobin k (i + 1) = (G.roundRobin k i).bind fun x =>
      (leastOf (G.bestResponse ⟨i, h⟩ x)).map (Function.update x ⟨i, h⟩) := by
  cases k <;> simp [Game.roundRobin, h]

/-- The steps of **Algorithm 4.3.1** (Topkis, p. 186) for a sequence that it generates. -/
theorem algorithm_4_3_1 [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} : G.GeneratesRoundRobin x ↔
      IsLeast G.S (x 0 0) ∧
      (∀ k i, ∀ h : i < n, IsLeast (G.bestResponse ⟨i, h⟩ (x k i)) (x k (i + 1) ⟨i, h⟩) ∧
        ∀ j : Fin n, (j : ℕ) ≠ i → x k (i + 1) j = x k i j) ∧
      ∀ k, x (k + 1) 0 = x k n := by
  constructor
  · intro hx
    refine ⟨?_, fun k i h => ?_, fun k => ?_⟩
    · have := hx 0 0 (Nat.zero_le n)
      rw [Game.roundRobin] at this
      exact leastOf_eq_some.1 this
    · have h1 := hx k (i + 1) h
      rw [roundRobin_succ G k i h, hx k i h.le, Option.bind_some, Option.map_eq_some_iff] at h1
      obtain ⟨a, ha, h2⟩ := h1
      rw [← h2]
      refine ⟨by simpa using leastOf_eq_some.1 ha, fun j hj => ?_⟩
      rw [Function.update_of_ne]
      exact fun h' => hj (congrArg Fin.val h')
    · have h1 := hx (k + 1) 0 (Nat.zero_le n)
      rw [Game.roundRobin, hx k n le_rfl] at h1
      exact (Option.some_inj.1 h1).symm
  · rintro ⟨h0, hs, ht⟩ k
    induction k with
    | zero =>
      intro i
      induction i with
      | zero => intro _; rw [Game.roundRobin]; exact leastOf_eq_some.2 h0
      | succ i ih =>
        intro hi
        rw [roundRobin_succ G 0 i hi, ih (Nat.le_of_lt hi), Option.bind_some,
          leastOf_eq_some.2 (hs 0 i hi).1, Option.map_some, Option.some_inj]
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj, (hs 0 i hi).2 j fun h => hj (Fin.ext h)]
    | succ k ihk =>
      intro i
      induction i with
      | zero => intro _; rw [Game.roundRobin, ihk n le_rfl, ht k]
      | succ i ih =>
        intro hi
        rw [roundRobin_succ G (k + 1) i hi, ih (Nat.le_of_lt hi), Option.bind_some,
          leastOf_eq_some.2 (hs (k + 1) i hi).1, Option.map_some, Option.some_inj]
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj, (hs (k + 1) i hi).2 j fun h => hj (Fin.ext h)]

/-- When **Algorithm 4.3.1** stops (Topkis, p. 186): at step (a) if `S` has no least element, and
at step (b) if there is no least best response. -/
theorem algorithm_4_3_1_stops [∀ i, PartialOrder (X i)] {G : Game (Fin n) X} :
    (G.roundRobin 0 0 = none ↔ ¬ ∃ a, IsLeast G.S a) ∧
      ∀ k i, ∀ h : i < n, ∀ x, G.roundRobin k i = some x →
        (G.roundRobin k (i + 1) = none ↔ ¬ ∃ a, IsLeast (G.bestResponse ⟨i, h⟩ x) a) := by
  refine ⟨by rw [Game.roundRobin]; exact leastOf_eq_none, fun k i h x hx => ?_⟩
  rw [roundRobin_succ G k i h, hx, Option.bind_some, Option.map_eq_none_iff, leastOf_eq_none]

/-- A sequence generated by Algorithm 4.3.1 is a run with best responses. -/
theorem Game.GeneratesRoundRobin.run [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) : G.IsBestReplyRun x :=
  let h := algorithm_4_3_1.1 hx
  ⟨h.1.1, fun k i hi => (h.2.1 k i hi).1.1, fun k i hi => (h.2.1 k i hi).2, h.2.2⟩

/-- If there is a least feasible joint strategy and there are least best responses, then
Algorithm 4.3.1 does not stop. -/
theorem roundRobin_exists [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    (h0 : ∃ a, IsLeast G.S a) (hl : ∀ i, ∀ x ∈ G.S, ∃ l, IsLeast (G.bestResponse i x) l) :
    ∃ x, G.GeneratesRoundRobin x := by
  have key : ∀ k i, i ≤ n → ∃ y ∈ G.S, G.roundRobin k i = some y := by
    have hstep : ∀ k i, i < n → (∃ y ∈ G.S, G.roundRobin k i = some y) →
        ∃ y ∈ G.S, G.roundRobin k (i + 1) = some y := by
      rintro k i hi ⟨y, hy, h⟩
      obtain ⟨l, hl'⟩ := hl ⟨i, hi⟩ y hy
      refine ⟨Function.update y ⟨i, hi⟩ l, hl'.1.1, ?_⟩
      rw [roundRobin_succ G k i hi, h, Option.bind_some, leastOf_eq_some.2 hl', Option.map_some]
    intro k
    induction k with
    | zero =>
      intro i
      induction i with
      | zero =>
        obtain ⟨a, ha⟩ := h0
        exact fun _ => ⟨a, ha.1, by rw [Game.roundRobin]; exact leastOf_eq_some.2 ha⟩
      | succ i ih => exact fun hi => hstep 0 i hi (ih (Nat.le_of_lt hi))
    | succ k ihk =>
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨y, hy, h⟩ := ihk n le_rfl
        exact ⟨y, hy, by rw [Game.roundRobin, h]⟩
      | succ i ih => exact fun hi => hstep (k + 1) i hi (ih (Nat.le_of_lt hi))
  choose x _ hx using key
  obtain ⟨a, _⟩ := h0
  refine ⟨fun k i => if h : i ≤ n then x k i h else a, fun k i hi => ?_⟩
  simp only [hi, ↓reduceDIte]
  exact hx k i hi

/-! ### The iterations of step (b) as one sequence -/

/-- `x^{k,i}` is the joint strategy after `k n + i` iterations of step (b). -/
theorem roundRobinIterate_eq [NeZero n] {x : ℕ → ℕ → ∀ i, X i} (ht : ∀ k, x (k + 1) 0 = x k n)
    (k i : ℕ) (hi : i ≤ n) : roundRobinIterate x (k * n + i) = x k i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold roundRobinIterate
  rcases hi.eq_or_lt with rfl | hi
  · have h1 : k * i + i = i * (k + 1) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hn, Nat.mul_mod_right, ht k]
  · have h1 : k * n + i = i + n * k := by ring
    rw [h1, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi, Nat.zero_add]

/-- Iteration `t + 1` of step (b) goes from `x^{k,i}` to `x^{k,i+1}` with `k = t / n`,
`i = t % n`. -/
theorem roundRobinIterate_succ [NeZero n] {x : ℕ → ℕ → ∀ i, X i}
    (ht : ∀ k, x (k + 1) 0 = x k n) (t : ℕ) :
    roundRobinIterate x (t + 1) = x (t / n) (t % n + 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : t + 1 = t / n * n + (t % n + 1) := by
    have := Nat.div_add_mod t n
    rw [mul_comm] at this
    omega
  conv_lhs => rw [h1]
  exact roundRobinIterate_eq ht _ _ (Nat.mod_lt t hn)

/-- The iterations of step (b) in a run with best responses: iteration `t + 1` is for the player
with index `t % n`. -/
theorem roundRobinIterate_step [NeZero n] {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.IsBestReplyRun x) (t : ℕ) (i : Fin n) :
    ((i : ℕ) = t % n → roundRobinIterate x (t + 1) i ∈
        G.bestResponse i (roundRobinIterate x t)) ∧
      ((i : ℕ) ≠ t % n → roundRobinIterate x (t + 1) i = roundRobinIterate x t i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [roundRobinIterate_succ hx.turn]
  refine ⟨fun h => ?_, fun h => hx.same _ _ (Nat.mod_lt t hn) i h⟩
  obtain rfl : i = ⟨t % n, Nat.mod_lt t hn⟩ := Fin.ext h
  exact hx.best _ _ _

/-- The iterations of step (b) of Algorithm 4.3.1 choose the least best response. -/
theorem roundRobinIterate_least [NeZero n] [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.GeneratesRoundRobin x) (t : ℕ) (i : Fin n)
    (hi : (i : ℕ) = t % n) :
    IsLeast (G.bestResponse i (roundRobinIterate x t)) (roundRobinIterate x (t + 1) i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [roundRobinIterate_succ hx.run.turn]
  obtain rfl : i = ⟨t % n, Nat.mod_lt t hn⟩ := Fin.ext hi
  exact ((algorithm_4_3_1.1 hx).2.1 _ _ (Nat.mod_lt t hn)).1

/-- All joint strategies in a run are feasible. -/
theorem roundRobinIterate_mem [NeZero n] {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.IsBestReplyRun x) (t : ℕ) : roundRobinIterate x t ∈ G.S := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction t with
  | zero =>
    have : roundRobinIterate x 0 = x 0 0 := by simp [roundRobinIterate]
    rw [this]; exact hx.start
  | succ t _ =>
    have h1 := (roundRobinIterate_step hx t ⟨t % n, Nat.mod_lt t hn⟩).1 rfl
    have h2 : roundRobinIterate x (t + 1) = Function.update (roundRobinIterate x t)
        ⟨t % n, Nat.mod_lt t hn⟩ (roundRobinIterate x (t + 1) ⟨t % n, Nat.mod_lt t hn⟩) := by
      funext j
      by_cases hj : j = ⟨t % n, Nat.mod_lt t hn⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        exact (roundRobinIterate_step hx t j).2 fun h => hj (Fin.ext h)
    rw [h2]
    exact h1.1

/-- Between two turns of a player the strategy of this player does not change. -/
theorem roundRobin_unmodified {y : ℕ → ∀ i, X i} {T : ℕ}
    (hsame : ∀ t < T, ∀ j : Fin n, (j : ℕ) ≠ t % n → y (t + 1) j = y t j) {i : Fin n}
    (hi : (i : ℕ) = T % n) (d : ℕ) (hd : d < n) (hT : d ≤ T) : y (T - d) i = y T i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih (by omega) (by omega)]
    have h1 : T - d = T - (d + 1) + 1 := by omega
    rw [h1]
    refine (hsame _ (by omega) i fun h => ?_).symm
    have h2 : T - (d + 1) ≡ T [MOD n] := by
      unfold Nat.ModEq
      rw [← h, hi]
    have h3 := (Nat.modEq_iff_dvd' (Nat.sub_le T (d + 1))).1 h2
    have h4 := Nat.le_of_dvd (by omega) h3
    omega

/-- A set of `n` successive iterations has one iteration for each player. -/
theorem roundRobin_exists_turn (a : ℕ) (i : Fin n) : ∃ t, a ≤ t ∧ t < a + n ∧ (i : ℕ) = t % n := by
  have hn : 0 < n := i.pos
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.mod_lt a hn
  have h3 := i.2
  by_cases h : a % n ≤ i
  · refine ⟨n * (a / n) + i, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  · refine ⟨n * (a / n + 1) + i, ?_, ?_, ?_⟩
    · rw [mul_add]; omega
    · rw [mul_add]; omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3]

/-! ### Facts for each run with best responses -/

/-- **Theorem 4.3.1(b)** for any run with best responses: a joint strategy that is generated in `n`
successive iterations of step (b) is an equilibrium point. No condition on the game is needed. -/
theorem theorem_4_3_1_b_run [NeZero n] {G : Game (Fin n) X} {x : ℕ → ℕ → ∀ i, X i}
    (hx : G.IsBestReplyRun x) {s : ℕ} (hs : 1 ≤ s) {z : ∀ i, X i}
    (h : ∀ m < n, roundRobinIterate x (s + m) = z) : G.IsEquilibrium z := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine claim_4_1_equilibrium_iff.2 ⟨?_, fun i => ?_⟩
  · rw [← h 0 hn]; exact roundRobinIterate_mem hx _
  · obtain ⟨t, h1, h2, h3⟩ := roundRobin_exists_turn (s - 1) i
    have h4 : roundRobinIterate x (t + 1) = z := by
      have := h (t + 1 - s) (by omega)
      rwa [show s + (t + 1 - s) = t + 1 by omega] at this
    have h5 := (roundRobinIterate_step hx t i).1 h3
    rw [Game.bestResponse_congr G (z := z) fun j hj => ?_] at h5
    · rwa [h4] at h5
    · rw [← h4]
      exact ((roundRobinIterate_step hx t j).2 fun hj' => hj (Fin.ext (hj'.trans h3.symm))).symm

/-- The iteration bound of **Theorem 4.3.1(d)** for any increasing run with best responses: an
equilibrium point is generated in at most `(n - 1) ∑ᵢ (qᵢ - 1) + 1` iterations of step (b). -/
theorem theorem_4_3_1_d_run [NeZero n] [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x) (hmono : Monotone (roundRobinIterate x))
    {q : Fin n → ℕ} (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℤ) ≤ roundRobinBound n q ∧ G.IsEquilibrium (roundRobinIterate x t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq1 : ∀ i, 1 ≤ q i := fun i => (hq i).pos ⟨_, _, hx.start, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, ∑ i, (q i - 1) = D := ⟨_, rfl⟩
  have hB : roundRobinBound n q = (((n - 1) * D + 1 : ℕ) : ℤ) := by
    rw [claim_4_3_1_bound_forms, ← hD]
    push_cast [Nat.cast_sub (show 1 ≤ n from hn)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_sub (hq1 i), Nat.cast_one]
  by_contra hcon
  push Not at hcon
  rw [hB] at hcon
  have hlt : ∀ j ≤ D, roundRobinIterate x (1 + j * (n - 1)) <
      roundRobinIterate x (1 + (j + 1) * (n - 1)) := by
    intro j hj
    have h1 : 1 + (j + 1) * (n - 1) = 1 + j * (n - 1) + (n - 1) := by ring
    rw [h1]
    refine lt_of_le_of_ne (hmono (Nat.le_add_right _ _)) fun h2 => ?_
    refine hcon (1 + j * (n - 1)) (Nat.le_add_right _ _) ?_
      (theorem_4_3_1_b_run hx (s := 1 + j * (n - 1)) (Nat.le_add_right _ _) fun m hm => ?_)
    · have := Nat.mul_le_mul_right (n - 1) hj
      have h3 : (n - 1) * D = D * (n - 1) := mul_comm _ _
      exact_mod_cast (by omega : 1 + j * (n - 1) ≤ (n - 1) * D + 1)
    · refine le_antisymm ?_ (hmono (Nat.le_add_right _ _))
      rw [h2]
      exact hmono (by omega)
  have hlt' : ∀ a b, a < b → b ≤ D + 1 → roundRobinIterate x (1 + a * (n - 1)) <
      roundRobinIterate x (1 + b * (n - 1)) := by
    intro a b hab hb
    refine lt_of_lt_of_le (hlt a (by omega)) (hmono ?_)
    have := Nat.mul_le_mul_right (n - 1) (show a + 1 ≤ b from hab)
    omega
  have hinj : Set.InjOn (fun j => roundRobinIterate x (1 + j * (n - 1)))
      (Finset.range (D + 2) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt' a b h (by omega)).ne
    · exact h
    · exact absurd hab (hlt' b a h (by omega)).ne'
  have h1 := claim_4_3_product_chainBound hq
    ((fun j => roundRobinIterate x (1 + j * (n - 1))) '' (Finset.range (D + 2) : Set ℕ)) (by
      rintro _ ⟨j, _, rfl⟩ i _
      exact ⟨_, roundRobinIterate_mem hx _, rfl⟩) (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
      rcases le_total (1 + a * (n - 1)) (1 + b * (n - 1)) with h | h
      · exact Or.inl (hmono h)
      · exact Or.inr (hmono h))
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range, hD] at h1
  have h2 : D + 2 ≤ D + 1 := by exact_mod_cast h1
  omega

/-- The number of distinct joint strategies in an increasing run is at most `∑ᵢ (qᵢ - 1) + 1`
(Topkis, p. 187, proof of Theorem 4.3.1(d)). -/
theorem claim_4_3_1_distinct [NeZero n] [∀ i, PartialOrder (X i)] {G : Game (Fin n) X}
    {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x) (hmono : Monotone (roundRobinIterate x))
    {q : Fin n → ℕ} (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    (Set.range (roundRobinIterate x)).encard ≤ (∑ i, (q i - 1) + 1 : ℕ) := by
  refine claim_4_3_product_chainBound hq _ ?_ ?_
  · rintro _ ⟨t, rfl⟩ i _
    exact ⟨_, roundRobinIterate_mem hx t, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    rcases le_total a b with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono h)

/-- An increasing run in a compact set `S` converges, and the limit is an equilibrium point if each
`Sᵢ(x₋ᵢ)` is lower semicontinuous and the payoff functions are continuous on `S`. The best responses
in the run are arbitrary, and the game need not be supermodular. -/
theorem theorem_4_3_2_run [NeZero n] [∀ i, TopologicalSpace (X i)]
    {G : Game (Fin n) X} (hlsc : ∀ i, IsLscCorrOn (G.feasible i) (G.others i))
    (hf : ∀ i, ContinuousOn (G.f i) G.S) {x : ℕ → ℕ → ∀ i, X i} (hx : G.IsBestReplyRun x)
    {z : ∀ i, X i} (hz : z ∈ G.S)
    (hlim : Filter.Tendsto (roundRobinIterate x) Filter.atTop (nhds z)) : G.IsEquilibrium z := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨hz, fun i w hw => ?_⟩
  have h1 : Filter.Tendsto (fun k => k * n + (i : ℕ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => le_trans (Nat.le_mul_of_pos_right k hn)
      (Nat.le_add_right _ _)) Filter.tendsto_id
  have hu := hlim.comp h1
  have hmem := roundRobinIterate_mem hx
  obtain ⟨v, hv, hvw⟩ := hlsc i _ (fun k => Game.mem_others (hmem (k * n + i)) i) z
    (Game.mem_others hz i) hu w hw
  have h2 : Filter.Tendsto (fun k => G.f i (Function.update (roundRobinIterate x (k * n + i)) i
      (v k))) Filter.atTop (nhds (G.f i (Function.update z i w))) :=
    (hf i _ hw).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hu.update i hvw, Filter.Eventually.of_forall hv⟩)
  have h3 : Filter.Tendsto (fun k => G.f i (roundRobinIterate x (k * n + i + 1))) Filter.atTop
      (nhds (G.f i z)) :=
    (hf i _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.comp ((Filter.tendsto_add_atTop_nat 1).comp h1),
        Filter.Eventually.of_forall fun k => hmem _⟩)
  refine le_of_tendsto_of_tendsto' h2 h3 fun k => ?_
  have hi : (i : ℕ) = (k * n + i) % n := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have h4 := ((roundRobinIterate_step hx (k * n + i) i).1 hi).2 (v k) (hv k)
  have h5 : Function.update (roundRobinIterate x (k * n + i)) i
      (roundRobinIterate x (k * n + i + 1) i) = roundRobinIterate x (k * n + i + 1) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      exact ((roundRobinIterate_step hx (k * n + i) j).2
        fun h => hj (Fin.ext (h.trans hi.symm))).symm
  simp only [h5] at h4
  exact h4

end Topkis.SupermodularGames
