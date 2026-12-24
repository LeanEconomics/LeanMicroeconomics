/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.CoreBasics
import TopkisSupermodularFunctions.Preservation

/-!
# Games that are not activity optimization games with complementarity

Topkis, *Supermodularity and Complementarity*, Section 5.6, introduction (p. 258).

The book says that the games of Section 5.6 do not satisfy the formal conditions of an activity
optimization game with complementarity. In such a game (p. 245) the characteristic function is
`f(S) = sup {g(x, S) : x ∈ X(S)}`, where the pairs `(x, S)` with `x ∈ X(S)` are a sublattice and
`g` is supermodular on it. This module needs no further property of that class of games:

* `design_convex_of_supremum`: each function of this form with `f ∅ = 0` is a convex game.
* `claim_5_6_no_activity_form`: a function that is not supermodular has no such form, for any
  lattice of activity vectors. The two examples of the section use it.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ConvexGames

variable {ι : Type*}

variable {α : Type*} [Lattice α] [DecidableEq ι] (f : Finset ι → ℝ) (g : α × Finset ι → ℝ)
  (D : Set (α × Finset ι)) in
/-- `f` is the optimal value of a problem **with complementarity** over activity vectors in the
lattice `α`: the set `D` of the feasible pairs `(x, S)` is a sublattice, `g` is supermodular on `D`,
each coalition has a feasible vector, and `f S` is the supremum of `g (x, S)`. The activity
optimization games with complementarity of Topkis, p. 245, have this form. -/
structure HasComplementaryForm : Prop where
  sublattice : IsSublattice D
  supermodular : SupermodularOn g D
  feasible : ∀ S, ∃ x, (x, S) ∈ D
  value : ∀ S, IsLUB ((fun x => g (x, S)) '' sectionAt D S) (f S)

/-- A game whose coalitions solve a problem with complementarity is a convex game (the argument of
Theorem 5.4.1, Topkis, p. 246). -/
theorem design_convex_of_supremum {α : Type*} [Lattice α] [DecidableEq ι] {f : Finset ι → ℝ}
    {g : α × Finset ι → ℝ} {D : Set (α × Finset ι)} (h : HasComplementaryForm f g D)
    (h0 : f ∅ = 0) : IsConvexGame f where
  empty := h0
  supermodular := by
    have h1 := theorem_2_7_6_isLUB h.sublattice h.supermodular fun t _ => h.value t
    refine h1.mono fun S _ => ?_
    obtain ⟨x, hx⟩ := h.feasible S
    exact ⟨(x, S), hx, rfl⟩

/-- **Topkis, p. 258**: a game that is not convex is not an activity optimization game with
complementarity, whatever the lattice of activity vectors, the feasible sets and the return
function. -/
theorem claim_5_6_no_activity_form {α : Type*} [Lattice α] [DecidableEq ι] {f : Finset ι → ℝ}
    (h0 : f ∅ = 0) (hf : ¬ SupermodularOn f Set.univ) (g : α × Finset ι → ℝ)
    (D : Set (α × Finset ι)) : ¬ HasComplementaryForm f g D :=
  fun h => hf (design_convex_of_supremum h h0).supermodular

/-- An instance of `HasComplementaryForm`: each of two players has one activity with levels in
`[0, 1]`, and the return is the product of the two levels. The value is `1` for both players
together and `0` otherwise. -/
theorem hasComplementaryForm_instance :
    HasComplementaryForm (ι := Fin 2) (fun S => if S = Finset.univ then 1 else 0)
      (fun p : (Fin 2 → ℝ) × Finset (Fin 2) => p.1 0 * p.1 1)
      {p | ∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ 1 ∧ (i ∉ p.2 → p.1 i = 0)} where
  sublattice := by
    constructor
    · intro p hp q hq i
      refine ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2.1 (hq i).2.1, fun hi => ?_⟩
      have h1 : i ∉ p.2 ∪ q.2 := hi
      rw [Finset.mem_union, not_or] at h1
      change p.1 i ⊔ q.1 i = 0
      rw [(hp i).2.2 h1.1, (hq i).2.2 h1.2, sup_idem]
    · intro p hp q hq i
      refine ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2.1, fun hi => ?_⟩
      have h1 : i ∉ p.2 ∩ q.2 := hi
      rw [Finset.mem_inter, not_and_or] at h1
      change p.1 i ⊓ q.1 i = 0
      rcases h1 with h1 | h1
      · rw [(hp i).2.2 h1, inf_eq_left.2 (hq i).1]
      · rw [(hq i).2.2 h1, inf_eq_right.2 (hp i).1]
  supermodular := by
    intro p hp q hq
    change p.1 0 * p.1 1 + q.1 0 * q.1 1 ≤
      (p.1 0 ⊔ q.1 0) * (p.1 1 ⊔ q.1 1) + (p.1 0 ⊓ q.1 0) * (p.1 1 ⊓ q.1 1)
    rcases le_total (p.1 0) (q.1 0) with h1 | h1 <;>
      rcases le_total (p.1 1) (q.1 1) with h2 | h2 <;>
      simp only [h1, h2, sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  feasible S := ⟨0, fun i => ⟨le_rfl, zero_le_one, fun _ => rfl⟩⟩
  value S := by
    by_cases hS : S = Finset.univ
    · simp only [hS, ↓reduceIte]
      refine IsGreatest.isLUB ⟨⟨1, fun i => ⟨zero_le_one, le_rfl, fun hi => ?_⟩, by simp⟩, ?_⟩
      · exact absurd (Finset.mem_univ i) hi
      · rintro _ ⟨x, hx, rfl⟩
        change x 0 * x 1 ≤ 1
        nlinarith [(hx 0).1, (hx 0).2.1, (hx 1).1, (hx 1).2.1]
    · simp only [hS, ↓reduceIte]
      refine IsGreatest.isLUB ⟨⟨0, fun i => ⟨le_rfl, zero_le_one, fun _ => rfl⟩, by simp⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ∃ i, i ∉ S := by
        by_contra h
        push Not at h
        exact hS (Finset.eq_univ_iff_forall.2 h)
      obtain ⟨i, hi⟩ := h1
      have h2 := (hx i).2.2 hi
      change x 0 * x 1 ≤ 0
      fin_cases i
      · simp_all
      · simp_all

end Topkis.ActivityGames
