/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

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
