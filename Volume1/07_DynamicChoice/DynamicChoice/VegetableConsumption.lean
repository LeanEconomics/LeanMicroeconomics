/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.LogAllocation

/-!
# Stable and changing tastes for vegetables

Kreps I, Problem 7.1, pp. 162–163. Coordinates of a full plan are asparagus today,
asparagus tomorrow, broccoli today, broccoli tomorrow. Zero consumption receives
negative-infinite logarithmic utility, preserving the book's nonnegative domain.
-/

namespace Kreps.DynamicChoice

/-- The stable-taste commitment plan spends 25 on each of the four goods. -/
def stableVegetables : Fin 4 → ℝ := fun _ => 25

/-- Stable tastes give each of the four log consumptions unit weight. -/
def stableVegetableWeights : Fin 4 → ℝ := fun _ => 1

/-- The stable commitment plan exhausts the literal 100-dollar budget. -/
theorem stableVegetables_budget : (∑ i, stableVegetables i) = 100 := by
  norm_num [stableVegetables, Fin.sum_univ_succ]

/-- Problem 7.1(a): the equal allocation is globally optimal, including the boundary. -/
theorem problem_7_1a (x : Fin 4 → ℝ) (hbudget : (∑ i, x i) ≤ 100) :
    extendedLogUtility stableVegetableWeights x ≤
      extendedLogUtility stableVegetableWeights stableVegetables := by
  apply extendedLogUtility_optimal _ _ (by intro i; norm_num [stableVegetableWeights])
    (by intro i; norm_num [stableVegetables]) (k := 1 / 25) (by norm_num)
    (by intro i; norm_num [stableVegetableWeights, stableVegetables])
  simpa [stableVegetables_budget] using hbudget

/-- A two-good future allocation with acquired-taste coefficient determined by today's asparagus. -/
noncomputable def futureVegetables (a s : ℝ) : Fin 2 → ℝ :=
  ![s * (25 + a) / (50 + a), s * 25 / (50 + a)]

/-- The later self weights asparagus by 1 plus one twenty-fifth of earlier consumption. -/
noncomputable def futureVegetableWeights (a : ℝ) : Fin 2 → ℝ := ![1 + a / 25, 1]

/-- The acquired-taste future allocation exhausts savings. -/
theorem futureVegetables_budget {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    (∑ i, futureVegetables a s i) = s := by
  have hn : 50 + a ≠ 0 := by linarith
  simp [futureVegetables, Fin.sum_univ_succ]
  field_simp
  ring

/-- Every future consumption is positive when savings are positive. -/
theorem futureVegetables_pos {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    ∀ i, 0 < futureVegetables a s i := by
  intro i
  fin_cases i
  · change 0 < s * (25 + a) / (50 + a)
    positivity
  · change 0 < s * 25 / (50 + a)
    positivity

/-- The optimal future allocation follows from a global logarithmic supporting inequality. -/
theorem futureVegetables_optimal {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (x : Fin 2 → ℝ) (hbudget : (∑ i, x i) ≤ s) :
    extendedLogUtility (futureVegetableWeights a) x ≤
      extendedLogUtility (futureVegetableWeights a) (futureVegetables a s) := by
  have hd : 50 + a ≠ 0 := by linarith
  refine extendedLogUtility_optimal _ _ ?_ (futureVegetables_pos ha hs)
    (k := (50 + a) / (25 * s)) (by positivity) ?_ x ?_
  · intro i
    fin_cases i
    · change 0 ≤ 1 + a / 25
      positivity
    · norm_num [futureVegetableWeights]
  · intro i
    fin_cases i <;> simp [futureVegetableWeights, futureVegetables] <;>
      field_simp [hd, hs.ne']
  · simpa [futureVegetables_budget ha] using hbudget

/-- At zero savings, the only nonnegative feasible future plan is zero consumption. -/
theorem zero_savings_plan (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hb : (∑ i, x i) ≤ 0) : x = futureVegetables 0 0 := by
  simp [Fin.sum_univ_succ] at hb
  funext i
  fin_cases i <;> simp [futureVegetables] <;> linarith [hx 0, hx 1]

/-- Stable future tastes split savings equally. -/
theorem stable_future_optimal {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℝ)
    (hbudget : (∑ i, x i) ≤ s) :
    extendedLogUtility (fun _ : Fin 2 => 1) x ≤
      extendedLogUtility (fun _ : Fin 2 => 1) (fun _ => s / 2) := by
  convert futureVegetables_optimal (a := 0) (by norm_num) hs x hbudget using 1 <;>
    congr 1 <;> funext i <;> fin_cases i <;>
      norm_num [futureVegetableWeights, futureVegetables] <;> ring

/-- A feasible sequential plan determines a feasible full consumption vector. -/
theorem sequentialVegetables_budget {a b s a' b' : ℝ}
    (hfirst : a + b + s ≤ 100) (hlater : a' + b' ≤ s) :
    (∑ i, (![a, a', b, b'] : Fin 4 → ℝ) i) ≤ 100 := by
  simp [Fin.sum_univ_succ]
  linarith

/-- Problem 7.1(b): saving 50, consuming 25 of each good in each period is optimal. -/
theorem problem_7_1b {a b s a' b' : ℝ}
    (hfirst : a + b + s ≤ 100) (hlater : a' + b' ≤ s) :
    extendedLogUtility stableVegetableWeights ![a, a', b, b'] ≤
      extendedLogUtility stableVegetableWeights stableVegetables ∧
    (25 : ℝ) + 25 + 50 = 100 ∧ (25 : ℝ) + 25 = 50 := by
  exact ⟨problem_7_1a _ (sequentialVegetables_budget hfirst hlater), by norm_num⟩

/-- The naive consumer saves 50 as planned, but the later self reallocates it. -/
noncomputable def naiveVegetables : Fin 4 → ℝ := ![25, 100 / 3, 25, 50 / 3]

/-- Problem 7.1(d): naive behavior and its actual later optimum, with exact budget accounting. -/
theorem problem_7_1d :
    naiveVegetables 0 = stableVegetables 0 ∧
    naiveVegetables 2 = stableVegetables 2 ∧
    (![naiveVegetables 1, naiveVegetables 3] : Fin 2 → ℝ) = futureVegetables 25 50 ∧
    (∑ i, naiveVegetables i) = 100 ∧
    (∀ x : Fin 2 → ℝ, (∑ i, x i) ≤ 50 →
      extendedLogUtility (futureVegetableWeights 25) x ≤
      extendedLogUtility (futureVegetableWeights 25)
        ![naiveVegetables 1, naiveVegetables 3]) := by
  have he : (![naiveVegetables 1, naiveVegetables 3] : Fin 2 → ℝ) =
      futureVegetables 25 50 := by
    funext i
    fin_cases i <;> norm_num [naiveVegetables, futureVegetables]
  refine ⟨rfl, rfl, he, by norm_num [naiveVegetables, Fin.sum_univ_succ], ?_⟩
  intro x hx
  rw [he]
  exact futureVegetables_optimal (by norm_num) (by norm_num) x hx

end Kreps.DynamicChoice
