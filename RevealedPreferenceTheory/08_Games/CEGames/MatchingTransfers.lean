/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.MatchingIntuition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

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
