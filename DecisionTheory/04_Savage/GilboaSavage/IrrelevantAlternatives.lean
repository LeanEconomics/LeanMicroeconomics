/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Independence of irrelevant alternatives

Gilboa, Section 13.1.1, pp. 176-178: a small example on what counts as a violation of an axiom.

* `claim_13_1_second_best`: the choice of the second best alternative violates the independence of
  irrelevant alternatives (IIA).
* `claim_13_1_utility_IIA`: the maximisation of a utility satisfies IIA.
* `claim_13_1_richer`: every choice function is the maximisation of a utility, hence satisfies IIA,
  on a richer set of alternatives that records also the set from which the alternative is chosen.
-/

namespace Gilboa.Savage

variable {X : Type*}

/-- A choice function on nonempty finite sets (Gilboa, p. 176): nonempty subsets of them. -/
def IsChoice (C : Set X → Set X) : Prop :=
  ∀ A : Set X, A.Finite → A.Nonempty → C A ⊆ A ∧ (C A).Nonempty

/-- **IIA** (Gilboa, p. 176): if `x, y ∈ A ∩ B`, `y ∈ C(A)` and `x ∈ C(B)`, then `y ∈ C(B)`. -/
def AxiomIIA (C : Set X → Set X) : Prop :=
  ∀ (A B : Set X) (x y : X), x ∈ A ∩ B → y ∈ A ∩ B → y ∈ C A → x ∈ C B → y ∈ C B

/-- The alternatives in `A` with the highest utility. -/
def maximisers (u : X → ℝ) (A : Set X) : Set X := {x ∈ A | ∀ y ∈ A, u y ≤ u x}

/-- The second best alternatives: those with exactly one better one, or the only one. -/
def secondBest [LinearOrder X] (A : Set X) : Set X :=
  {x ∈ A | (∃ y ∈ A, x < y ∧ ∀ z ∈ A, x < z → z = y) ∨ A = {x}}

theorem secondBest_isChoice [LinearOrder X] : IsChoice (secondBest : Set X → Set X) := by
  intro A hA hne
  refine ⟨fun x hx => hx.1, ?_⟩
  obtain ⟨M, hM⟩ := hA.exists_maximal hne
  have hle : ∀ z ∈ A, z ≤ M := fun z hz => (le_total z M).elim id fun h => hM.2 hz h
  by_cases h : (A \ {M}).Nonempty
  · obtain ⟨N, hN⟩ := (hA.subset Set.sdiff_subset).exists_maximal h
    refine ⟨N, hN.1.1, Or.inl ⟨M, hM.1, (hle N hN.1.1).lt_of_ne hN.1.2, fun z hz hlt => ?_⟩⟩
    by_contra hzM
    exact absurd (hN.2 ⟨hz, hzM⟩ hlt.le) (not_le.2 hlt)
  · refine ⟨M, hM.1, Or.inr (Set.eq_singleton_iff_unique_mem.2 ⟨hM.1, fun z hz => ?_⟩)⟩
    by_contra hzM
    exact h ⟨z, hz, hzM⟩

/-- **Taking the second best violates IIA** (Gilboa, p. 177): if `c < b < a`, then `b` is chosen
from `{a, b, c}` and `c` from `{b, c}`. -/
theorem claim_13_1_second_best [LinearOrder X] {a b c : X} (hba : b < a) (hcb : c < b) :
    secondBest {a, b, c} = {b} ∧ secondBest {b, c} = {c} ∧
      ¬ AxiomIIA (secondBest : Set X → Set X) := by
  have hca := hcb.trans hba
  have h1 : secondBest {a, b, c} = {b} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      rcases hx with rfl | rfl | rfl
      · rcases h with ⟨y, hy, hlt, -⟩ | h
        · rcases hy with rfl | rfl | rfl
          exacts [(lt_irrefl _ hlt).elim, (hlt.asymm hba).elim, (hlt.asymm hca).elim]
        · have : b ∈ ({x} : Set X) := h ▸ Or.inr (Or.inl rfl)
          exact (hba.ne this).elim
      · rfl
      · rcases h with ⟨y, -, -, hy⟩ | h
        · exact (hba.ne ((hy b (Or.inr (Or.inl rfl)) hcb).trans
            (hy a (Or.inl rfl) hca).symm)).elim
        · have : b ∈ ({x} : Set X) := h ▸ Or.inr (Or.inl rfl)
          exact (hcb.ne' this).elim
    · rintro rfl
      refine ⟨Or.inr (Or.inl rfl), Or.inl ⟨a, Or.inl rfl, hba, ?_⟩⟩
      rintro z (rfl | rfl | rfl) hz
      exacts [rfl, (lt_irrefl _ hz).elim, (hz.asymm hcb).elim]
  have h2 : secondBest {b, c} = {c} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      rcases hx with rfl | rfl
      · rcases h with ⟨y, hy, hlt, -⟩ | h
        · rcases hy with rfl | rfl
          exacts [(lt_irrefl _ hlt).elim, (hlt.asymm hcb).elim]
        · have : c ∈ ({x} : Set X) := h ▸ Or.inr rfl
          exact (hcb.ne this).elim
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, Or.inl ⟨b, Or.inl rfl, hcb, ?_⟩⟩
      rintro z (rfl | rfl) hz
      exacts [rfl, (lt_irrefl _ hz).elim]
  refine ⟨h1, h2, fun h => ?_⟩
  have := h {a, b, c} {b, c} c b ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
    ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩ (by rw [h1]; rfl) (by rw [h2]; rfl)
  rw [h2] at this
  exact hcb.ne' this

/-- **Utility maximisation satisfies IIA** (Gilboa, p. 178). -/
theorem claim_13_1_utility_IIA (u : X → ℝ) : AxiomIIA (maximisers u) :=
  fun _ _ x _ hx hy hyA hxB => ⟨hy.2, fun z hz => (hxB.2 z hz).trans (hyA.2 x hx.1)⟩

theorem maximisers_isChoice (u : X → ℝ) : IsChoice (maximisers u) := by
  intro A hA hne
  refine ⟨fun x hx => hx.1, ?_⟩
  obtain ⟨M, hM⟩ := (hA.image u).exists_maximal (hne.image u)
  obtain ⟨x, hx, rfl⟩ := hM.1
  exact ⟨x, hx, fun y hy => (le_total (u y) (u x)).elim id fun h => hM.2 ⟨y, hy, rfl⟩ h⟩

/-- **A richer set of alternatives restores IIA** (Gilboa, pp. 177-178): for every choice function
there is a utility on pairs, of an alternative and the set from which it is taken, such that the
chosen alternatives are those that maximise the utility. The choice between pairs satisfies IIA. -/
theorem claim_13_1_richer {C : Set X → Set X} (hC : IsChoice C) : ∃ u : X × Set X → ℝ,
    (∀ A : Set X, A.Finite → A.Nonempty →
      ∀ x, x ∈ C A ↔ (x, A) ∈ maximisers u ((fun y => (y, A)) '' A)) ∧ AxiomIIA (maximisers u) := by
  classical
  refine ⟨fun p => if p.1 ∈ C p.2 then 1 else 0, fun A hA hne x => ⟨fun hx => ?_, ?_⟩,
    claim_13_1_utility_IIA _⟩
  · refine ⟨⟨x, (hC A hA hne).1 hx, rfl⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    simp only [hx, ↓reduceIte]
    split_ifs <;> norm_num
  · rintro ⟨-, h⟩
    obtain ⟨y, hy⟩ := (hC A hA hne).2
    have := h (y, A) ⟨y, (hC A hA hne).1 hy, rfl⟩
    by_contra hx
    simp only [hy, hx, ↓reduceIte] at this
    exact absurd this (not_le.2 one_pos)

end Gilboa.Savage
