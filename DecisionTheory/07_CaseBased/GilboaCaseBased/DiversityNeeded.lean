/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.TheoremTen
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Theorem 10 needs Diversity

Gilboa, p. 243, says that the richness condition A4 is there by mathematical necessity. The module
gives a family of rankings of four alternatives, with two types of observations, that satisfies
Order, Combination and the Archimedean axiom but is not represented by any matrix through (27). Each
pair of alternatives is compared by a threshold for the ratio of the two counts. A matrix would
make the six thresholds satisfy an equation, and the ones chosen here do not.
-/

namespace Gilboa.CaseBased

/-- The signs of the thresholds. -/
def thresholdSign : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; -1, 0, 1, 1; -1, -1, 0, 1; -1, -1, -1, 0]

/-- The thresholds for the ratio of the two counts. -/
def thresholdValue : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 2, 3; -1, 0, 4, 5; -2, -4, 0, 7; -3, -5, -7, 0]

/-- The margin of one alternative over another. -/
def thresholdMargin (I : Database (Fin 2)) (a b : Fin 4) : ℤ :=
  thresholdValue a b * I 1 - thresholdSign a b * I 0

/-- The threshold rankings: a nonnegative margin. -/
def thresholdRanking : RankingFamily (Fin 4) (Fin 2) := fun I a b => 0 ≤ thresholdMargin I a b

/-- The margin changes sign when the pair is reversed. -/
theorem thresholdMargin_symm (I : Database (Fin 2)) (a b : Fin 4) :
    thresholdMargin I b a = -thresholdMargin I a b := by
  have h1 : ∀ a b, thresholdValue b a = -thresholdValue a b := by decide
  have h2 : ∀ a b, thresholdSign b a = -thresholdSign a b := by decide
  rw [thresholdMargin, thresholdMargin, h1 a b, h2 a b]
  ring

/-- The margin is additive over databases. -/
theorem thresholdMargin_add (I J : Database (Fin 2)) (a b : Fin 4) :
    thresholdMargin (I + J) a b = thresholdMargin I a b + thresholdMargin J a b := by
  simp only [thresholdMargin, Finsupp.add_apply]
  push_cast
  ring

/-- The margin of a replicated database. -/
theorem thresholdMargin_nsmul (k : ℕ) (I : Database (Fin 2)) (a b : Fin 4) :
    thresholdMargin (k • I) a b = k * thresholdMargin I a b := by
  simp only [thresholdMargin, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- A strict threshold ranking is a positive margin. -/
theorem thresholdRanking_strict (I : Database (Fin 2)) (a b : Fin 4) :
    StrictAt thresholdRanking I a b ↔ 0 < thresholdMargin I a b := by
  change 0 ≤ thresholdMargin I a b ∧ ¬ 0 ≤ thresholdMargin I b a ↔ _
  rw [thresholdMargin_symm I a b]
  omega

/-- The threshold rankings are complete and transitive. -/
theorem thresholdRanking_order : OrderAxiom thresholdRanking := by
  refine fun I => ⟨fun a b => ?_, fun a b c h1 h2 => ?_⟩
  · change 0 ≤ thresholdMargin I a b ∨ 0 ≤ thresholdMargin I b a
    rw [thresholdMargin_symm I a b]
    omega
  · change 0 ≤ thresholdMargin I a c
    change 0 ≤ thresholdMargin I a b at h1
    change 0 ≤ thresholdMargin I b c at h2
    have h3 : (0 : ℤ) ≤ I 0 := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ I 1 := Int.natCast_nonneg _
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [thresholdMargin, thresholdValue, thresholdSign] at h1 h2 ⊢ <;> omega

/-- The threshold rankings satisfy Combination. -/
theorem thresholdRanking_combination : CombinationAxiom thresholdRanking := by
  refine fun I J a b => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · change 0 ≤ thresholdMargin (I + J) a b
    rw [thresholdMargin_add]
    exact add_nonneg h1 h2
  · rw [thresholdRanking_strict] at *
    rw [thresholdMargin_add]
    exact add_pos_of_pos_of_nonneg h1 h2

/-- The threshold rankings satisfy the Archimedean axiom. -/
theorem thresholdRanking_archimedean : ArchimedeanAxiom thresholdRanking := by
  intro I J a b h
  rw [thresholdRanking_strict] at h
  refine ⟨(thresholdMargin J a b).natAbs + 1, Nat.succ_pos _, ?_⟩
  rw [thresholdRanking_strict, thresholdMargin_add, thresholdMargin_nsmul]
  push_cast
  have h1 := neg_abs_le (thresholdMargin J a b)
  have h2 := abs_nonneg (thresholdMargin J a b)
  nlinarith

/-- **Diversity cannot be dropped** (Gilboa, p. 243). With four alternatives, rankings can satisfy
A1, A2 and A3 without being represented by any matrix, diversified or not. -/
theorem claim_19_1_diversity_needed :
    OrderAxiom thresholdRanking ∧ CombinationAxiom thresholdRanking ∧
      ArchimedeanAxiom thresholdRanking ∧ ¬ ∃ v, RepresentsRankings v thresholdRanking := by
  refine ⟨thresholdRanking_order, thresholdRanking_combination, thresholdRanking_archimedean, ?_⟩
  rintro ⟨v, hv⟩
  let D : ℕ → Database (Fin 2) := fun n => Finsupp.single 0 n + Finsupp.single 1 1
  have h0 : ∀ n, D n 0 = n := fun n => by simp [D]
  have h1 : ∀ n, D n 1 = 1 := fun n => by simp [D]
  have htot : ∀ a n, total (v a) (D n) = n * v a 0 + v a 1 := fun a n => by simp [D]
  have heq : ∀ a b (n : ℕ), thresholdMargin (D n) a b = 0 →
      n * v a 0 + v a 1 = n * v b 0 + v b 1 := by
    intro a b n h
    have h2 := (hv (D n) a b).mp h.ge
    have h3 := (hv (D n) b a).mp (by
      change 0 ≤ thresholdMargin (D n) b a
      rw [thresholdMargin_symm, h, neg_zero])
    rw [htot, htot] at h2 h3
    exact le_antisymm h3 h2
  have e01 := heq 0 1 1 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e02 := heq 0 2 2 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e03 := heq 0 3 3 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e12 := heq 1 2 4 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e13 := heq 1 3 5 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have e23 := heq 2 3 7 (by simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign])
  have hs : StrictAt thresholdRanking (D 0) 0 1 := by
    rw [thresholdRanking_strict]
    simp [thresholdMargin, h0, h1, thresholdValue, thresholdSign]
  rw [strictAt_iff hv, htot, htot] at hs
  push_cast at *
  linarith

end Gilboa.CaseBased
