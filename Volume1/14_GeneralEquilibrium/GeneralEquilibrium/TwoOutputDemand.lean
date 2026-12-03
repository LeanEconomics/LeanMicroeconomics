/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.TwoOutputUtility

/-!
# Consumer demands in the three-good production examples

Kreps I, Problems 14.3--14.5, pp. 355--356. At positive wealth and positive prices,
the consumer spends the two utility weights on the output goods and consumes
none of the input good. Positivity, global optimality and uniqueness are derived
on the full nonnegative orthant, with the logarithmic bridge used only inside it.
-/

namespace Kreps.GeneralEquilibrium

/-- Positive wealth admits a strictly positive output bundle even when output prices vanish. -/
theorem twoOutput_affordable_positive {p : Fin 3 → ℝ} {w : ℝ}
    (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) (hw : 0 < w) :
    ∃ y : Fin 3 → ℝ, 0 ≤ y ∧ p ⬝ᵥ y ≤ w ∧ 0 < y 0 ∧ 0 < y 1 := by
  let t := w / (p 0 + p 1 + 1)
  have hd : 0 < p 0 + p 1 + 1 := by linarith
  have ht : 0 < t := div_pos hw hd
  have he : t * (p 0 + p 1 + 1) = w := div_mul_cancel₀ _ hd.ne'
  refine ⟨![t, t, 0], ?_, ?_, ht, ht⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact ht.le
    · exact le_rfl
  · simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, add_zero]
    change p 0 * t + (p 1 * t + p 2 * 0) ≤ w
    rw [mul_zero, add_zero]
    nlinarith

/-- Every optimum at positive wealth consumes strictly positive quantities of both outputs. -/
theorem twoOutput_optimizer_positive {a w : ℝ} {p x : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) (hw : 0 < w)
    (hx : 0 ≤ x)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → twoOutputUtility a y ≤ twoOutputUtility a x) :
    0 < x 0 ∧ 0 < x 1 := by
  obtain ⟨y, hy, hb, hy0, hy1⟩ := twoOutput_affordable_positive hp0 hp1 hw
  exact (twoOutputUtility_positive_iff ha ha1 hx).mp
    ((twoOutputUtility_pos a hy0 hy1).trans_le (ho y hy hb))

/-- The expenditure-share demand consumes no utility-irrelevant input commodity. -/
noncomputable def twoOutputDemand (a : ℝ) (p : Fin 3 → ℝ) (w : ℝ) : Fin 3 → ℝ :=
  ![a * w / p 0, (1 - a) * w / p 1, 0]

/-- The demand formula is nonnegative, with both outputs strictly positive. -/
theorem twoOutputDemand_feasible {a w : ℝ} {p : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : ∀ i, 0 < p i) (hw : 0 < w) :
    0 ≤ twoOutputDemand a p w ∧ 0 < twoOutputDemand a p w 0 ∧
      0 < twoOutputDemand a p w 1 := by
  have h0 : 0 < a * w / p 0 := div_pos (mul_pos ha hw) (hp 0)
  have h1 : 0 < (1 - a) * w / p 1 := div_pos (mul_pos (by linarith) hw) (hp 1)
  refine ⟨?_, h0, h1⟩
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact le_rfl

/-- The demand formula exhausts the consumer's wealth. -/
theorem twoOutputDemand_budget {a w : ℝ} {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) :
    p ⬝ᵥ twoOutputDemand a p w = w := by
  simp only [twoOutputDemand, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, add_zero]
  change p 0 * (a * w / p 0) + (p 1 * ((1 - a) * w / p 1) + p 2 * 0) = w
  rw [mul_zero, add_zero]
  rw [mul_div_cancel₀ _ (hp 0).ne', mul_div_cancel₀ _ (hp 1).ne']
  ring

/-- Discarding nonnegative spending on good three leaves an affordable two-output bundle. -/
theorem twoOutput_budget_project {p x : Fin 3 → ℝ} {w : ℝ}
    (hp2 : 0 ≤ p 2) (hx2 : 0 ≤ x 2) (hb : p ⬝ᵥ x ≤ w) :
    (![p 0, p 1] : Fin 2 → ℝ) ⬝ᵥ ![x 0, x 1] ≤ w := by
  have hh := mul_nonneg hp2 hx2
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hb ⊢
  linarith

/-- Positive-price share demands globally maximize the continuous product utility,
including comparisons against zero-boundary bundles. -/
theorem twoOutputDemand_optimal {a w : ℝ} {p y : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hy : 0 ≤ y) (hb : p ⬝ᵥ y ≤ w) :
    twoOutputUtility a y ≤ twoOutputUtility a (twoOutputDemand a p w) := by
  have hc := twoOutputDemand_feasible ha ha1 hp hw
  by_cases h0 : y 0 = 0
  · rw [twoOutputUtility_zero_first ha h0]
    exact (twoOutputUtility_pos a hc.2.1 hc.2.2).le
  by_cases h1 : y 1 = 0
  · rw [twoOutputUtility_zero_second ha1 h1]
    exact (twoOutputUtility_pos a hc.2.1 hc.2.2).le
  have hy0 : 0 < y 0 := lt_of_le_of_ne (hy 0) (Ne.symm h0)
  have hy1 : 0 < y 1 := lt_of_le_of_ne (hy 1) (Ne.symm h1)
  apply (twoOutputUtility_log_order a hy0 hy1 hc.2.1 hc.2.2).mpr
  have hh := logShareBundle_optimal (a := ![a, 1 - a]) (p := ![p 0, p 1]) (w := w)
    (y := ![y 0, y 1]) (by
      intro i
      fin_cases i
      · exact ha
      · exact sub_pos.mpr ha1)
    (by
      intro i
      fin_cases i
      · exact hp 0
      · exact hp 1) hw
    (by simp [Fin.sum_univ_two])
    (by
      intro i
      fin_cases i
      · exact hy0
      · exact hy1)
    (twoOutput_budget_project (hp 2).le (hy 2) hb)
  simpa [logExchangeUtility, Fin.sum_univ_two, logShareBundle, twoOutputDemand] using hh

/-- Global utility maximization uniquely determines the two-output expenditure shares
and zero input consumption. -/
theorem twoOutputDemand_unique {a w : ℝ} {p x : Fin 3 → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : ∀ i, 0 < p i) (hw : 0 < w)
    (hx : 0 ≤ x) (hb : p ⬝ᵥ x ≤ w)
    (ho : ∀ y, 0 ≤ y → p ⬝ᵥ y ≤ w → twoOutputUtility a y ≤ twoOutputUtility a x) :
    x = twoOutputDemand a p w := by
  have hxpos := twoOutput_optimizer_positive ha ha1 (hp 0).le (hp 1).le hw hx ho
  have heq : (![x 0, x 1] : Fin 2 → ℝ) = logShareBundle ![a, 1 - a] ![p 0, p 1] w := by
    apply logShareBundle_unique
      (by
        intro i
        fin_cases i
        · exact ha
        · exact sub_pos.mpr ha1)
      (by
        intro i
        fin_cases i
        · exact hp 0
        · exact hp 1) hw
      (by simp [Fin.sum_univ_two])
      (by
        intro i
        fin_cases i
        · exact hxpos.1
        · exact hxpos.2)
      (twoOutput_budget_project (hp 2).le (hx 2) hb)
    intro y hy hb'
    have hy' : 0 ≤ (![y 0, y 1, 0] : Fin 3 → ℝ) := by
      intro i
      fin_cases i
      · exact (hy 0).le
      · exact (hy 1).le
      · exact le_rfl
    have hb'' : p ⬝ᵥ ![y 0, y 1, 0] ≤ w := by
      simpa [dotProduct, Fin.sum_univ_succ] using hb'
    have hh := (twoOutputUtility_log_order a (x := ![y 0, y 1, 0]) (hy 0) (hy 1)
      hxpos.1 hxpos.2).mp (ho _ hy' hb'')
    simpa [logExchangeUtility, Fin.sum_univ_two] using hh
  have h0 : x 0 = a * w / p 0 := by
    simpa [logShareBundle] using congrFun heq 0
  have h1 : x 1 = (1 - a) * w / p 1 := by
    simpa [logShareBundle] using congrFun heq 1
  have h2 : x 2 = 0 := by
    have hproj : p 0 * x 0 + p 1 * x 1 = w := by
      rw [h0, h1, mul_div_cancel₀ _ (hp 0).ne', mul_div_cancel₀ _ (hp 1).ne']
      ring
    have hn : 0 ≤ x 2 := hx 2
    have hm : p 2 * x 2 ≤ 0 := by
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.isValue, add_zero] at hb
      linarith
    apply le_antisymm _ hn
    by_contra hh
    exact not_lt_of_ge hm (mul_pos (hp 2) (lt_of_not_ge hh))
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Kreps.GeneralEquilibrium
