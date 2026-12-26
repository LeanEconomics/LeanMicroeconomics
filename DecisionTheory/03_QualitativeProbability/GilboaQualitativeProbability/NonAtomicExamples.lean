/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.UltrafilterDensity
import Mathlib.NumberTheory.Real.Irrational

/-!
# The three definitions of a non-atomic probability differ

Gilboa, Section 11.4.2, p. 154, states that the three definitions coincide for σ-additive
probabilities but not for finitely additive ones. The two examples show where they part.

* The second does not imply the third on an algebra of events that is not a σ-algebra: the density
  of periodic sets of natural numbers can be halved, but takes only rational values
  (`claim_11_4_thirds_not_nonAtomic`). By `claim_11_4_thirds_iff_nonAtomic` this cannot happen on a
  σ-algebra.
* The first does not imply the second even if all subsets are events
  (`claim_11_4_noAtoms_not_thirds`): mix a non-atomic probability with a zero-one probability that
  gives probability one only to events that the first one does not neglect.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory

/-! ### Periodic sets -/

/-- The periodic sets of natural numbers. -/
def periodicEvents : Set (Set ℕ) := {A | ∃ m > 0, ∀ k, k ∈ A ↔ k % m ∈ A}

/-- The periodic sets form an algebra. -/
theorem periodicEvents_isSetAlgebra : IsSetAlgebra periodicEvents := by
  refine ⟨⟨1, one_pos, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · rintro A ⟨m, hm, hA⟩
    exact ⟨m, hm, fun k => not_congr (hA k)⟩
  · rintro A B ⟨m, hm, hA⟩ ⟨n, hn, hB⟩
    refine ⟨m * n, Nat.mul_pos hm hn, fun k => ?_⟩
    simp only [Set.mem_union]
    rw [hA k, hB k, hA (k % (m * n)), hB (k % (m * n)), Nat.mod_mul_right_mod,
      Nat.mod_mul_left_mod]

theorem density_periodic_isFiniteProb : IsFiniteProb periodicEvents density :=
  density_isFiniteProb.restrict (Set.subset_univ _)

/-- Every periodic set has a periodic part of half its density. -/
theorem density_periodic_half {A : Set ℕ} (hA : A ∈ periodicEvents) :
    ∃ B ∈ periodicEvents, B ⊆ A ∧ density B = 1 / 2 * density A := by
  classical
  obtain ⟨m, hm, hA⟩ := hA
  have h2 : 0 < 2 * m := by omega
  have hB : ∀ k, k ∈ {k | k ∈ A ∧ k % (2 * m) < m} ↔
      k % (2 * m) ∈ {k | k ∈ A ∧ k % (2 * m) < m} := by
    intro k
    simp only [Set.mem_ofPred_eq, Nat.mod_mod]
    rw [hA k, hA (k % (2 * m)), Nat.mod_mul_left_mod]
  refine ⟨_, ⟨2 * m, h2, hB⟩, fun k hk => hk.1, ?_⟩
  rw [density_periodic h2 hB, density_periodic hm hA]
  have hc : countBelow {k | k ∈ A ∧ k % (2 * m) < m} (2 * m) = countBelow A m := by
    unfold countBelow
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h3, h4⟩
      rw [Nat.mod_eq_of_lt h1] at h4
      exact ⟨h4, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨by omega, h3, ?_⟩
      rwa [Nat.mod_eq_of_lt (by omega)]
  rw [hc]
  push_cast
  field_simp

/-- **The second definition does not imply the third on an algebra** (Gilboa, p. 154): on the
periodic sets of natural numbers, density has middle thirds but is not non-atomic. -/
theorem claim_11_4_thirds_not_nonAtomic :
    IsSetAlgebra periodicEvents ∧ IsFiniteProb periodicEvents density ∧
      HasMiddleThirds periodicEvents density ∧ ¬ IsNonAtomic periodicEvents density := by
  refine ⟨periodicEvents_isSetAlgebra, density_periodic_isFiniteProb, fun A hA hp => ?_,
    fun hn => ?_⟩
  · obtain ⟨B, hB, hBA, he⟩ := density_periodic_half hA
    exact ⟨B, hB, hBA, by linarith, by linarith⟩
  · have h2 : (1 : ℝ) ≤ √2 := by
      rw [Real.one_le_sqrt]
      norm_num
    have h3 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    obtain ⟨B, ⟨m, hm, hB⟩, -, he⟩ := hn Set.univ periodicEvents_isSetAlgebra.univ_mem
      (by rw [density_isFiniteProb.univ_eq]; exact zero_lt_one) (√2 - 1)
      ⟨by linarith, by linarith⟩
    rw [density_isFiniteProb.univ_eq, mul_one, density_periodic hm hB] at he
    refine irrational_sqrt_two ⟨countBelow B m / m + 1, ?_⟩
    push_cast
    linarith

/-! ### No atoms, but no middle thirds -/

/-- The events of probability one form a proper filter. -/
theorem exists_ultrafilter_pos {S : Type*} {ν : Set S → ℝ} (h : IsFiniteProb Set.univ ν) :
    ∃ V : Ultrafilter S, ∀ A ∈ V, 0 < ν A := by
  let F : Filter S :=
    { sets := {A | ν A = 1}
      univ_sets := h.univ_eq
      sets_of_superset := fun {A B} hA hs => le_antisymm
        (h.le_one isSetAlgebra_univ (Set.mem_univ B))
        ((show ν A = 1 from hA) ▸ h.mono isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ B) hs)
      inter_sets := fun {A B} hA hB => by
        have h1 := h.union_add_inter isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ B)
        have h2 := h.le_one isSetAlgebra_univ (Set.mem_univ (A ∪ B))
        have h3 := h.le_one isSetAlgebra_univ (Set.mem_univ (A ∩ B))
        change ν A = 1 at hA
        change ν B = 1 at hB
        change ν (A ∩ B) = 1
        linarith }
  have hF : F.NeBot := ⟨fun h0 => by
    have h1 : ∅ ∈ F := h0 ▸ Filter.mem_bot
    have h2 : ν ∅ = 1 := h1
    rw [h.empty isSetAlgebra_univ] at h2
    exact zero_ne_one h2⟩
  refine ⟨Ultrafilter.of F, fun A hA => lt_of_le_of_ne (h.nonneg A (Set.mem_univ _)) fun h0 => ?_⟩
  have h1 : Aᶜ ∈ F := by
    change ν Aᶜ = 1
    rw [h.compl isSetAlgebra_univ (Set.mem_univ A), ← h0, sub_zero]
  exact Ultrafilter.compl_notMem_iff.2 hA (Ultrafilter.of_le F h1)

open Classical in
/-- Nine tenths of a zero-one probability plus one tenth of `ν`. -/
noncomputable def lopsided {S : Type*} (V : Ultrafilter S) (ν : Set S → ℝ) (A : Set S) : ℝ :=
  9 / 10 * (if A ∈ V then 1 else 0) + 1 / 10 * ν A

theorem lopsided_isFiniteProb {S : Type*} (V : Ultrafilter S) {ν : Set S → ℝ}
    (h : IsFiniteProb Set.univ ν) : IsFiniteProb Set.univ (lopsided V ν) := by
  classical
  refine ⟨fun A hA => ?_, fun A hA B hB hd => ?_, ?_⟩
  · have := h.nonneg A hA
    unfold lopsided
    split_ifs <;> linarith
  · have h1 : ¬ (A ∈ V ∧ B ∈ V) := fun hV => by
      have := V.inter_mem hV.1 hV.2
      rw [Set.disjoint_iff_inter_eq_empty.1 hd] at this
      exact V.empty_notMem this
    have h2 : A ∪ B ∈ V ↔ A ∈ V ∨ B ∈ V := Ultrafilter.union_mem_iff
    unfold lopsided
    rw [h.add A hA B hB hd]
    by_cases h3 : A ∈ V <;> by_cases h4 : B ∈ V
    · exact (h1 ⟨h3, h4⟩).elim
    all_goals
      simp only [h2, h3, h4, or_true, or_false, or_self, ite_true, ite_false]
      ring
  · unfold lopsided
    have hu : Set.univ ∈ V := Filter.univ_mem
    simp only [h.univ_eq, hu, ite_true]
    norm_num

/-- **The first definition does not imply the second, even when all subsets are events** (Gilboa,
p. 154). Every infinite set `S` has a finitely additive probability on all its subsets with no atom,
for which no event at all has probability between one third and two thirds. -/
theorem claim_11_4_noAtoms_not_thirds {S : Type*} [Infinite S] :
    ∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ HasNoAtoms Set.univ μ ∧
      ¬ HasMiddleThirds Set.univ μ := by
  classical
  obtain ⟨ν, hν, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨V, hV⟩ := exists_ultrafilter_pos hν
  have hμ := lopsided_isFiniteProb V hν
  have hpos : ∀ A, 0 < ν A → 0 < lopsided V ν A := fun A hA => by
    unfold lopsided
    split_ifs <;> linarith
  refine ⟨lopsided V ν, hμ, ?_, fun hm => ?_⟩
  · rintro A ⟨-, hA, hat⟩
    have hνA : 0 < ν A := by
      by_contra h0
      have h1 : A ∉ V := fun hAV => h0 (hV A hAV)
      unfold lopsided at hA
      simp only [h1, ite_false] at hA
      linarith
    obtain ⟨B, -, hB, he⟩ := hn A (Set.mem_univ _) hνA (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := hpos B (by linarith)
    have h2 := hpos (A \ B) (by
      rw [hν.sdiff isSetAlgebra_univ (Set.mem_univ _) (Set.mem_univ _) hB]
      linarith)
    rw [hμ.sdiff isSetAlgebra_univ (Set.mem_univ _) (Set.mem_univ _) hB] at h2
    rcases hat B (Set.mem_univ _) hB with h3 | h3 <;> linarith
  · obtain ⟨B, -, -, h1, h2⟩ := hm Set.univ (Set.mem_univ _)
      (by rw [hμ.univ_eq]; exact zero_lt_one)
    have h3 := hν.nonneg B (Set.mem_univ _)
    have h4 := hν.le_one isSetAlgebra_univ (Set.mem_univ B)
    rw [hμ.univ_eq] at h1 h2
    unfold lopsided at h1 h2
    split_ifs at h1 h2 <;> linarith

end Gilboa.QualitativeProbability
