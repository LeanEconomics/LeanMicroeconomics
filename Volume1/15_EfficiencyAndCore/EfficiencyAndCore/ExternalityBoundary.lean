/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityLindahl

/-!
# Boundary exclusion for the logarithmic Lindahl example

Intermediate algebra for Problem 15.11(c). The multipliers here are the first-order
conditions to be derived from full-plan optimization; this lemma alone is not uniqueness.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- Positive prices, feasibility, exhausted budgets and logarithmic optimality conditions
exclude every consumption boundary in the literal Lindahl economy. -/
theorem lindahl_kkt_interior {a b c d p s L M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hclear0 : a + c = 4) (hclear1 : b + d = 4)
    (hs : 0 < s) (hs1 : s < 1) (hL : 0 < L) (hM : 0 < M)
    (hbudget : (1 - s) * a + p * b = 4)
    (hA0 : 0 < a → L * (1 - s) * (a + 1) = 1)
    (hA1 : 0 < b → L * p * (b + 1) = 1)
    (hB0 : 1 ≤ M * (c + 1)) (hB1 : 1 ≤ M * p * (d + 1))
    (hBA : 1 / 2 ≤ M * s * (a + 1))
    (hB0e : 0 < c → M * (c + 1) = 1)
    (hB1e : 0 < d → M * p * (d + 1) = 1)
    (hBAe : 0 < a → M * s * (a + 1) = 1 / 2) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  have ha' : 0 < a := by
    by_contra hn
    have haz : a = 0 := by linarith
    have hcz : c = 4 := by linarith
    have hh := hB0e (by linarith)
    rw [hcz] at hh
    rw [haz] at hBA
    norm_num at hh hBA
    have hm : M = 1 / 5 := by linarith
    rw [hm] at hBA
    linarith
  have hb' : 0 < b := by
    by_contra hn
    have hbz : b = 0 := by linarith
    rw [hbz] at hbudget
    nlinarith [mul_pos hs ha']
  have hAe0 := hA0 ha'
  have hAe1 := hA1 hb'
  have hAeB := hBAe ha'
  have hc' : 0 < c := by
    by_contra hn
    have hcz : c = 0 := by linarith
    have haz : a = 4 := by linarith
    rw [hcz] at hB0
    rw [haz] at hAe0 hAeB hbudget
    have hMs : M * s = 1 / 10 := by nlinarith only [hAeB]
    have hsbound : s ≤ 1 / 10 := by nlinarith only [hMs, hB0, hs]
    have hpb : p * b = 4 * s := by nlinarith only [hbudget]
    have hd' : 0 < d := by
      by_contra hdn
      have hdz : d = 0 := by linarith
      have hbz : b = 4 := by linarith
      rw [hbz] at hAe1 hpb
      have hps : p = s := by linarith
      have hpone : p = 1 - s := by
        apply (mul_left_cancel₀ hL.ne')
        nlinarith
      linarith
    have hDe := hB1e hd'
    have hMpb : M * p * b = 4 / 10 := by
      nlinarith only [hMs, congrArg (fun z : ℝ => M * z) hpb]
    have hMp : M * p = 7 / 25 := by
      nlinarith only [hDe, hMpb, congrArg (fun z : ℝ => M * p * z) hclear1]
    have hbval : b = 10 / 7 := by nlinarith only [hMp, hMpb]
    have hpbound : p ≤ 7 / 25 := by nlinarith only [hMp, hB0, hM]
    have hLbound : L ≤ 2 / 9 := by nlinarith only [hAe0, hsbound, hL]
    have hLp : L * p = 7 / 17 := by rw [hbval] at hAe1; nlinarith only [hAe1]
    nlinarith only [hLp, hLbound, mul_nonneg hL.le (sub_nonneg.mpr hpbound)]
  have hCe := hB0e hc'
  have hd' : 0 < d := by
    by_contra hn
    have hdz : d = 0 := by linarith
    have hbz : b = 4 := by linarith
    rw [hdz] at hB1
    rw [hbz] at hAe1
    have hpc : c + 1 ≤ p := by nlinarith only [hB1, hCe, hM]
    have hleft : (1 - s) * (a + 1) = 5 * p := by
      apply mul_left_cancel₀ hL.ne'
      nlinarith only [hAe0, hAe1]
    have hright : s * (a + 1) = (c + 1) / 2 := by
      apply mul_left_cancel₀ hM.ne'
      nlinarith only [hCe, hAeB]
    nlinarith only [hleft, hright, hpc, hclear0, hc]
  exact ⟨ha', hb', hc', hd'⟩

/-- Eliminating the positive multipliers leaves one quadratic and three affine identities. -/
theorem lindahl_interior_invariants {a b c d p s L M : ℝ}
    (hclear0 : a + c = 4) (hclear1 : b + d = 4) (hL : 0 < L) (hM : 0 < M)
    (hbudget : (1 - s) * a + p * b = 4)
    (hA0 : L * (1 - s) * (a + 1) = 1) (hA1 : L * p * (b + 1) = 1)
    (hB0 : M * (c + 1) = 1) (hB1 : M * p * (d + 1) = 1)
    (hBA : M * s * (a + 1) = 1 / 2) :
    35 * a ^ 2 - 74 * a - 73 = 0 ∧ 12 * p = a + 7 ∧
      12 * (p * b) = 17 * a - 25 ∧ 2 * s * (a + 1) = 5 - a := by
  have hr0 : (1 - s) * (a + 1) = p * (b + 1) := by
    apply mul_left_cancel₀ hL.ne'
    nlinarith only [hA0, hA1]
  have hr1 : p * (d + 1) = c + 1 := by
    apply mul_left_cancel₀ hM.ne'
    nlinarith only [hB0, hB1]
  have hrs : 2 * s * (a + 1) = c + 1 := by
    apply mul_left_cancel₀ hM.ne'
    nlinarith only [hB0, hBA]
  have hprice : 12 * p = a + 7 := by
    nlinarith only [hr0, hr1, hrs, hclear0,
      congrArg (fun z : ℝ => p * z) hclear1]
  have hspend : 12 * (p * b) = 17 * a - 25 := by
    nlinarith only [hr0, hrs, hclear0, hprice]
  have hsub : 2 * s * (a + 1) = 5 - a := by linarith only [hrs, hclear0]
  refine ⟨?_, hprice, hspend, hsub⟩
  nlinarith only [congrArg (fun z : ℝ => 12 * (a + 1) * z) hbudget,
    congrArg (fun z : ℝ => 6 * a * z) hsub,
    congrArg (fun z : ℝ => (a + 1) * z) hspend]

/-- The quadratic obtained from the equilibrium budgets has at most one positive root. -/
theorem lindahl_positive_root_unique {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (he : 35 * a ^ 2 - 74 * a - 73 = 0)
    (he' : 35 * a' ^ 2 - 74 * a' - 73 = 0) : a = a' := by
  have hh : (a - a') * (35 * (a + a') - 74) = 0 := by nlinarith only [he, he']
  rcases mul_eq_zero.mp hh with h | h
  · linarith
  · nlinarith only [he, h, mul_pos ha ha']

/-- The constructed exact equilibrium satisfies the four eliminated equations. -/
theorem lindahl_exact_invariants :
    35 * plannerA lindahlWeight ^ 2 - 74 * plannerA lindahlWeight - 73 = 0 ∧
      12 * relativePrice lindahlWeight = plannerA lindahlWeight + 7 ∧
      12 * (relativePrice lindahlWeight * plannerB lindahlWeight) =
        17 * plannerA lindahlWeight - 25 ∧
      2 * (-subsidy lindahlWeight) * (plannerA lindahlWeight + 1) =
        5 - plannerA lindahlWeight := by
  obtain ⟨hl, _, he⟩ := lindahlWeight_facts
  have h1 : lindahlWeight + 1 ≠ 0 := by positivity
  have h2 : 2 * lindahlWeight + 1 ≠ 0 := by positivity
  have h3 : 2 * lindahlWeight + 3 ≠ 0 := by positivity
  dsimp [plannerA, plannerB, relativePrice, subsidy]
  constructor
  · field_simp
    nlinarith only [he]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Positive interior first-order conditions and the actual budgets determine all
normalized prices and consumption coordinates uniquely. -/
theorem lindahl_interior_unique {a b c d p s L M : ℝ} (ha : 0 < a)
    (hclear0 : a + c = 4) (hclear1 : b + d = 4) (hL : 0 < L) (hM : 0 < M)
    (hbudget : (1 - s) * a + p * b = 4)
    (hA0 : L * (1 - s) * (a + 1) = 1) (hA1 : L * p * (b + 1) = 1)
    (hB0 : M * (c + 1) = 1) (hB1 : M * p * (d + 1) = 1)
    (hBA : M * s * (a + 1) = 1 / 2) :
    a = plannerA lindahlWeight ∧ b = plannerB lindahlWeight ∧
      c = 4 - plannerA lindahlWeight ∧ d = 4 - plannerB lindahlWeight ∧
      p = relativePrice lindahlWeight ∧ s = -subsidy lindahlWeight := by
  obtain ⟨hpoly, hprice, hspend, hsub⟩ := lindahl_interior_invariants
    hclear0 hclear1 hL hM hbudget hA0 hA1 hB0 hB1 hBA
  obtain ⟨hepoly, heprice, hespend, hesub⟩ := lindahl_exact_invariants
  have hae := lindahl_positive_root_unique ha lindahl_allocation_bounds.1.1 hpoly hepoly
  have hpe : p = relativePrice lindahlWeight := by linarith only [hprice, heprice, hae]
  have hp : 0 < relativePrice lindahlWeight := by
    unfold relativePrice
    have hh := lindahlWeight_facts.1
    positivity
  have hbe : b = plannerB lindahlWeight := by
    rw [hae, hpe] at hspend
    nlinarith only [hspend, hespend, hp]
  have hse : s = -subsidy lindahlWeight := by
    rw [hae] at hsub
    nlinarith only [hsub, hesub, lindahl_allocation_bounds.1.1]
  exact ⟨hae, hbe, by linarith only [hclear0, hae],
    by linarith only [hclear1, hbe], hpe, hse⟩

end Kreps.EfficiencyAndCore.ExternalityExample
