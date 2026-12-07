/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityUniqueness

/-!
# Unrestricted-price uniqueness in the literal Lindahl economy

Kreps I, Problem 15.11(c). The first ordinary price is derived to be positive before
normalizing it. Self-transfers remain irrelevant, as excluded in the book's budgets.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- Every Lindahl equilibrium has a strictly positive first ordinary price because
both consumers strictly value Alice's consumption of the first good. -/
theorem lindahl_first_price_positive {p r x}
    (he : LindahlEquilibrium economy planUtility p Empty.elim r (x, Empty.elim)) : 0 < p 0 := by
  let y : Fin 2 → Fin 2 → ℝ := ![![x 0 0 + 1, x 0 1], x 1]
  have hym : (y, Empty.elim) ∈ AdmissiblePlan economy := by
    refine ⟨?_, fun f => nomatch f⟩
    intro h i
    fin_cases h <;> fin_cases i <;> simp [y] <;> linarith [he.feasible.1.1 0 0,
      he.feasible.1.1 0 1, he.feasible.1.1 1 0, he.feasible.1.1 1 1]
  have hlog := Real.log_lt_log
    (show 0 < x 0 0 + 1 by linarith [he.feasible.1.1 0 0])
    (show x 0 0 + 1 < x 0 0 + 1 + 1 by linarith)
  have hgainA : planUtility 0 (x, Empty.elim) < planUtility 0 (y, Empty.elim) := by
    simpa [planUtility, utility, ownUtility, y] using hlog
  have hgainB : planUtility 1 (x, Empty.elim) < planUtility 1 (y, Empty.elim) := by
    simp only [planUtility, utility, ownUtility, y, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, ite_true]
    linarith only [hlog]
  have hAchange : lindahlBalance economy p Empty.elim r 0 (y, Empty.elim) =
      lindahlBalance economy p Empty.elim r 0 (x, Empty.elim) + (p 0 + r 0 1 0) := by
    simp [lindahlBalance, economy, dotProduct, Fin.sum_univ_two, y]
    ring
  have hBchange : lindahlBalance economy p Empty.elim r 1 (y, Empty.elim) =
      lindahlBalance economy p Empty.elim r 1 (x, Empty.elim) - r 0 1 0 := by
    simp [lindahlBalance, economy, dotProduct, Fin.sum_univ_two, y]
    ring
  have hApos : 0 < p 0 + r 0 1 0 := by
    by_contra hn
    have hb : lindahlBalance economy p Empty.elim r 0 (y, Empty.elim) ≤ 0 := by
      linarith only [hAchange, he.budget 0, le_of_not_gt hn]
    exact (not_lt_of_ge (he.optimal 0 _ hym hb)) hgainA
  have hBpos : 0 < -r 0 1 0 := by
    by_contra hn
    have hb : lindahlBalance economy p Empty.elim r 1 (y, Empty.elim) ≤ 0 := by
      linarith only [hBchange, he.budget 1, le_of_not_gt hn]
    exact (not_lt_of_ge (he.optimal 1 _ hym hb)) hgainB
  linarith only [hApos, hBpos]

/-- Scaling all ordinary and transfer prices scales each printed budget balance. -/
theorem lindahl_balance_scale (c : ℝ) (p r) (h : Fin 2) (v : ActivityPlan (Fin 2) Empty 2) :
    lindahlBalance economy (c • p) Empty.elim (fun h j => c • r h j) h v =
      c * lindahlBalance economy p Empty.elim r h v := by
  fin_cases h <;> simp [lindahlBalance, economy, dotProduct, Fin.sum_univ_two] <;> ring

/-- Common positive rescaling of every relevant price preserves full-plan equilibrium. -/
theorem lindahl_scale {p r x}
    (he : LindahlEquilibrium economy planUtility p Empty.elim r (x, Empty.elim))
    {c : ℝ} (hc : 0 < c) :
    LindahlEquilibrium economy planUtility (c • p) Empty.elim
      (fun h j => c • r h j) (x, Empty.elim) := by
  refine ⟨he.feasible, ?_, ?_, fun f => nomatch f⟩
  · intro h
    rw [lindahl_balance_scale]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (he.budget h)
  · intro h v hv hb
    rw [lindahl_balance_scale] at hb
    exact he.optimal h v hv (by nlinarith only [hb, hc])

/-- **Problem 15.11(c):** global uniqueness up to common positive price scaling and
the irrelevant self-transfers. No boundary or transfer-sign hypothesis is imposed. -/
theorem problem_15_11c_unique {p r x}
    (he : LindahlEquilibrium economy planUtility p Empty.elim r (x, Empty.elim)) :
    ∃ c : ℝ, 0 < c ∧ p = c • ![1, relativePrice lindahlWeight] ∧
      x = splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight) ∧
      r 0 1 0 = c * subsidy lindahlWeight ∧ r 0 1 1 = 0 ∧ r 1 0 0 = 0 ∧ r 1 0 1 = 0 := by
  have hp := lindahl_first_price_positive he
  let r' : Fin 2 → Fin 2 → Fin 2 → ℝ := fun h j i => r h j i / p 0
  have hnorm : LindahlEquilibrium economy planUtility ![1, p 1 / p 0] Empty.elim
      r' (x, Empty.elim) := by
    have hs := lindahl_scale he (inv_pos.mpr hp)
    have hprice : (p 0)⁻¹ • p = ![1, p 1 / p 0] := by
      funext i
      fin_cases i <;> simp [div_eq_mul_inv, mul_comm, hp.ne']
    have htrans : (fun h j => (p 0)⁻¹ • r h j) = r' := by
      funext h j i
      simp [r', div_eq_mul_inv, mul_comm]
    rwa [hprice, htrans] at hs
  obtain ⟨hx, hpr, hr0, hr1, hr2, hr3⟩ := normalized_lindahl_unique hnorm
  change p 1 / p 0 = relativePrice lindahlWeight at hpr
  change r 0 1 0 / p 0 = subsidy lindahlWeight at hr0
  change r 0 1 1 / p 0 = 0 at hr1
  change r 1 0 0 / p 0 = 0 at hr2
  change r 1 0 1 / p 0 = 0 at hr3
  refine ⟨p 0, hp, ?_, hx, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · simp
    · simpa [mul_comm] using (div_eq_iff hp.ne').mp hpr
  · simpa [mul_comm] using (div_eq_iff hp.ne').mp hr0
  · exact (div_eq_zero_iff.mp hr1).resolve_right hp.ne'
  · exact (div_eq_zero_iff.mp hr2).resolve_right hp.ne'
  · exact (div_eq_zero_iff.mp hr3).resolve_right hp.ne'

end Kreps.EfficiencyAndCore.ExternalityExample
