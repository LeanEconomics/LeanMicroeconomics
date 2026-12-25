/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.OrderIsoNat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Capacities (non-additive probabilities)

Gilboa, *Theory of Decision under Uncertainty*, Section 16.1 (pp. 208-209).

The state space `S` is finite and every subset is an event, so a set function is
`v : Finset S → ℝ`. `IsCapacity v` collects the three properties of p. 208, and `IsAdditiveOn`
is additivity over disjoint events. A probability vector `p : S → ℝ` gives the additive set
function `probSet p`; these are exactly the additive capacities (`additive_capacity_iff`).
-/

namespace Gilboa.ChoquetUtility

variable {S : Type*}

/-- A **capacity**, or non-additive probability (Gilboa, p. 208): (i) `v ∅ = 0`; (ii) `A ⊆ B`
implies `v A ≤ v B`; (iii) `v S = 1`. -/
structure IsCapacity [Fintype S] (v : Finset S → ℝ) : Prop where
  empty : v ∅ = 0
  mono : ∀ A B : Finset S, A ⊆ B → v A ≤ v B
  univ : v Finset.univ = 1

/-- A set function is **additive** if `v (A ∪ B) = v A + v B` for all disjoint `A` and `B`
(Gilboa, p. 208). -/
def IsAdditiveSet [DecidableEq S] (v : Finset S → ℝ) : Prop :=
  ∀ A B : Finset S, Disjoint A B → v (A ∪ B) = v A + v B

/-- A **probability vector** on the finite state space: nonnegative weights with sum one. -/
structure IsProbVector [Fintype S] (p : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  total : ∑ s, p s = 1

/-- The additive set function of a vector of weights. -/
def probSet (p : S → ℝ) (A : Finset S) : ℝ := ∑ s ∈ A, p s

/-- The values of a capacity lie in `[0, 1]`. -/
theorem IsCapacity.mem_Icc [Fintype S] {v : Finset S → ℝ} (h : IsCapacity v) (A : Finset S) :
    v A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.empty ▸ h.mono ∅ A (Finset.empty_subset A), h.univ ▸ h.mono A _ (Finset.subset_univ A)⟩

/-- A state space that carries a capacity is not empty. -/
theorem IsCapacity.nonempty [Fintype S] {v : Finset S → ℝ} (h : IsCapacity v) : Nonempty S := by
  by_contra hn
  have he : (Finset.univ : Finset S) = ∅ := Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 hn)
  have := h.univ
  rw [he, h.empty] at this
  exact zero_ne_one this

/-- The set function of a vector of weights is additive. -/
theorem probSet_additive [DecidableEq S] (p : S → ℝ) : IsAdditiveSet (probSet p) :=
  fun _ _ h => Finset.sum_union h

/-- The set function of a probability vector is a capacity. -/
theorem IsProbVector.isCapacity [Fintype S] {p : S → ℝ} (h : IsProbVector p) :
    IsCapacity (probSet p) :=
  ⟨rfl, fun _ _ hAB => Finset.sum_le_sum_of_subset_of_nonneg hAB fun s _ _ => h.nonneg s, h.total⟩

/-- An additive set function is the sum of its values at the single states. -/
theorem IsAdditiveSet.eq_probSet [DecidableEq S] {v : Finset S → ℝ} (h : IsAdditiveSet v) :
    v = probSet fun s => v {s} := by
  have h0 : v ∅ = 0 := by
    have := h ∅ ∅ (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at this
    linarith
  funext A
  induction A using Finset.induction_on with
  | empty => simpa [probSet] using h0
  | insert a A ha ih =>
    rw [Finset.insert_eq, h _ _ (Finset.disjoint_singleton_left.2 ha), ih, probSet, probSet,
      ← Finset.insert_eq, Finset.sum_insert ha]

/-- **The additive capacities are the probability measures** on the finite set `S`
(Gilboa, p. 208). -/
theorem additive_capacity_iff [Fintype S] [DecidableEq S] {v : Finset S → ℝ} :
    IsCapacity v ∧ IsAdditiveSet v ↔ ∃ p : S → ℝ, IsProbVector p ∧ v = probSet p := by
  constructor
  · rintro ⟨h, ha⟩
    have he := ha.eq_probSet
    exact ⟨_, ⟨fun s => (h.mem_Icc {s}).1, (congrFun he _).symm.trans h.univ⟩, he⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.isCapacity, probSet_additive p⟩

/-- The set function of a vector determines the vector. -/
theorem probSet_injective : Function.Injective (probSet (S := S)) := fun p q h =>
  funext fun s => by simpa [probSet] using congrFun h {s}

/-! ### The unknown coin -/

/-- The capacity of the unknown coin (Gilboa, p. 208): each side has `.4`, both together `1`. -/
noncomputable def coinCapacity (A : Finset (Fin 2)) : ℝ :=
  if A.card = 0 then 0 else if A.card = 1 then 2 / 5 else 1

/-- **The unknown coin** (Gilboa, p. 208): `v(H) = v(T) = .4` and `v(H ∪ T) = 1` define a
capacity that is not additive. -/
theorem claim_16_1_unknown_coin : IsCapacity coinCapacity ∧ coinCapacity {0} = 2 / 5 ∧
    coinCapacity {1} = 2 / 5 ∧ coinCapacity ({0} ∪ {1}) = 1 ∧ ¬ IsAdditiveSet coinCapacity := by
  have h0 : coinCapacity {0} = 2 / 5 := by simp [coinCapacity]
  have h1 : coinCapacity {1} = 2 / 5 := by simp [coinCapacity]
  have h2 : coinCapacity ({0} ∪ {1}) = 1 := by
    simp [coinCapacity]
  refine ⟨⟨by simp [coinCapacity], fun A B hAB => ?_, by simp [coinCapacity]⟩, h0, h1, h2,
    fun h => ?_⟩
  · have := Finset.card_le_card hAB
    unfold coinCapacity
    split_ifs <;> first | omega | norm_num
  · have := h {0} {1} (by decide)
    rw [h0, h1, h2] at this
    norm_num at this

/-- **Footnote 111** (Gilboa, p. 208): Choquet's continuity requirements hold trivially when `S`
is finite, because a monotone sequence of events is eventually constant. -/
theorem footnote_111 [Finite S] (v : Finset S → ℝ) (A : ℕ → Finset S)
    (hA : Monotone A ∨ Antitone A) : ∃ B : Finset S, ∃ N, ∀ n ≥ N, A n = B ∧ v (A n) = v B := by
  have := Fintype.ofFinite S
  have key : ∃ N, ∀ n ≥ N, A n = A N := by
    rcases hA with h | h
    · obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨A, h⟩
      exact ⟨N, fun n hn => (hN n hn).symm⟩
    · classical
      obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
        ⟨fun n => (A n)ᶜ, fun i j hij => Finset.compl_subset_compl.2 (h hij)⟩
      exact ⟨N, fun n hn => compl_injective (hN n hn).symm⟩
  obtain ⟨N, hN⟩ := key
  exact ⟨A N, N, fun n hn => ⟨hN n hn, by rw [hN n hn]⟩⟩

end Gilboa.ChoquetUtility
