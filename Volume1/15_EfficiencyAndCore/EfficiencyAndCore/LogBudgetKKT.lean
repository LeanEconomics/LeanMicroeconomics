/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityOrdinary

/-!
# Primitive logarithmic budget optimality conditions

Analytic prerequisites for the uniqueness assertion in Kreps I, Problem 15.11(c).
The multipliers are derived from global utility maximization, including boundary choices.
-/

namespace Kreps.EfficiencyAndCore

open scoped BigOperators

variable {n : ℕ}

/-- A separable weighted logarithmic objective with unit shifts in each coordinate. -/
noncomputable def weightedLog (w x : Fin n → ℝ) : ℝ := ∑ i, w i * Real.log (x i + 1)

/-- Its derivative along any straight line, evaluated at a nonnegative bundle. -/
theorem weightedLog_line_derivative {w x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => weightedLog w (x + t • v))
      (∑ i, (w i / (x i + 1)) * v i) 0 := by
  have hi : ∀ i : Fin n, HasDerivAt
      (fun t : ℝ => w i * Real.log (x i + t * v i + 1))
      ((w i / (x i + 1)) * v i) 0 := by
    intro i
    have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)).add_const 1
    convert! (hd.log (by simp only [id_eq, zero_mul, add_zero]; linarith [hx i])).const_mul
      (w i) using 1
    simp
    ring
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i) using 1

/-- Increasing one coordinate strictly raises a positive-weight logarithmic objective. -/
theorem weightedLog_increase {w x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (j : Fin n) (hw : 0 < w j) {t : ℝ} (ht : 0 < t) :
    weightedLog w x < weightedLog w (x + Pi.single j t) := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hij : i = j
    · subst i
      apply mul_le_mul_of_nonneg_left _ hw.le
      simp only [Pi.add_apply, Pi.single_eq_same]
      apply Real.log_le_log (by linarith [hx j])
      linarith
    · simp [hij]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ hw
    simp only [Pi.add_apply, Pi.single_eq_same]
    exact Real.log_lt_log (by linarith [hx j]) (by linarith)

/-- An optimizer at strictly positive prices exhausts its logarithmic budget. -/
theorem weightedLog_budget_eq {w q x : Fin n → ℝ} {W : ℝ} (j : Fin n)
    (hw : 0 < w j) (hq : 0 < q j) (hx : ∀ i, 0 ≤ x i)
    (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    q ⬝ᵥ x = W := by
  by_contra hn
  have hslack : 0 < W - q ⬝ᵥ x := sub_pos.mpr (lt_of_le_of_ne hb hn)
  let t := (W - q ⬝ᵥ x) / (2 * q j)
  have ht : 0 < t := div_pos hslack (mul_pos (by norm_num) hq)
  have hy : ∀ i, 0 ≤ (x + Pi.single j t : Fin n → ℝ) i := by
    intro i
    by_cases hij : i = j
    · subst i; simp; linarith [hx j]
    · simpa [Pi.single_apply, hij] using hx i
  have hcost : q ⬝ᵥ (x + Pi.single j t) ≤ W := by
    rw [dotProduct_add, dotProduct_single]
    have he : t * (2 * q j) = W - q ⬝ᵥ x := div_mul_cancel₀ _ (mul_pos (by norm_num) hq).ne'
    nlinarith only [he, hb]
  exact (not_lt_of_ge (ho _ hy hcost)) (weightedLog_increase hx j hw ht)

/-- A small expenditure-neutral transfer away from a positive coordinate gives the
one-sided marginal-value inequality, without assuming the other coordinate is interior. -/
theorem weightedLog_exchange_inequality {w q x : Fin n → ℝ} {W : ℝ}
    (i j : Fin n) (hqi : 0 < q i) (hqj : 0 < q j) (hx : ∀ i, 0 ≤ x i) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x)
    (hj : 0 < x j) :
    (w i / (x i + 1)) * q j ≤ (w j / (x j + 1)) * q i := by
  by_cases hij : i = j
  · subst i; rfl
  by_contra hn
  let v : Fin n → ℝ := Pi.single i (q j) - Pi.single j (q i)
  have hder := weightedLog_line_derivative (w := w) hx v
  have hdir : 0 < ∑ k, (w k / (x k + 1)) * v k := by
    simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    linarith
  obtain ⟨a, ha, hgain⟩ := ExternalityExample.positive_derivative_gain hder hdir
  let t := min a (x j / q i) / 2
  have ht : 0 < t := half_pos (lt_min ha (div_pos hj hqi))
  have hta : t < a := (half_lt_self (lt_min ha (div_pos hj hqi))).trans_le
    (min_le_left _ _)
  have htj : t < x j / q i := (half_lt_self (lt_min ha (div_pos hj hqi))).trans_le
    (min_le_right _ _)
  have hxt : ∀ k, 0 ≤ (x + t • v) k := by
    intro k
    have htt := (lt_div_iff₀ hqi).mp htj
    by_cases hki : k = i
    · subst k
      simp [v, hij]
      nlinarith only [hx i, mul_pos ht hqj]
    by_cases hkj : k = j
    · subst k
      simp [v, Ne.symm hij]
      nlinarith only [htt]
    · simpa [v, Pi.single_apply, hki, hkj] using hx k
  have hcost : q ⬝ᵥ (x + t • v) ≤ W := by
    have hz : q ⬝ᵥ v = 0 := by simp [v, dotProduct_sub, dotProduct_single, mul_comm]
    simpa [dotProduct_add, dotProduct_smul, hz] using hb
  have hh := ho _ hxt hcost
  have hg := hgain t ht hta
  simp only [zero_smul, add_zero] at hg
  exact (not_lt_of_ge hh) hg

/-- Global logarithmic maximization yields an exhausted budget and a strictly positive
multiplier, with marginal inequalities at zeros and equalities at positive coordinates. -/
theorem weightedLog_budget_kkt {w q x : Fin n → ℝ} {W : ℝ} (j₀ : Fin n)
    (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i) (hx : ∀ i, 0 ≤ x i)
    (hW : 0 < W) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    q ⬝ᵥ x = W ∧ ∃ L : ℝ, 0 < L ∧ ∀ i,
      w i ≤ L * q i * (x i + 1) ∧ (0 < x i → L * q i * (x i + 1) = w i) := by
  have hbe := weightedLog_budget_eq j₀ (hw j₀) (hq j₀) hx hb ho
  have hex : ∃ j, 0 < x j := by
    by_contra hn
    push Not at hn
    have hz : x = 0 := by funext i; exact le_antisymm (hn i) (hx i)
    simp only [hz, dotProduct_zero] at hbe
    linarith
  obtain ⟨j, hj⟩ := hex
  let g : Fin n → ℝ := fun i => w i / (x i + 1)
  let L := g j / q j
  have hL : 0 < L := div_pos (div_pos (hw j) (by linarith)) (hq j)
  have hLg : L * q j = g j := div_mul_cancel₀ _ (hq j).ne'
  have hineq : ∀ i, g i ≤ L * q i := by
    intro i
    apply (mul_le_mul_iff_left₀ (hq j)).mp
    calc
      g i * q j ≤ g j * q i := weightedLog_exchange_inequality i j (hq i) (hq j) hx hb ho hj
      _ = (L * q i) * q j := by rw [← hLg]; ring
  refine ⟨hbe, L, hL, fun i => ⟨?_, ?_⟩⟩
  · exact (div_le_iff₀ (show 0 < x i + 1 by linarith [hx i])).mp (hineq i)
  · intro hi
    have he : g i = L * q i := by
      apply le_antisymm (hineq i)
      apply (mul_le_mul_iff_left₀ (hq j)).mp
      calc
        (L * q i) * q j = g j * q i := by rw [← hLg]; ring
        _ ≤ g i * q j := weightedLog_exchange_inequality j i (hq j) (hq i) hx hb ho hi
    exact ((div_eq_iff (show x i + 1 ≠ 0 by linarith [hx i])).mp he).symm

/-- Nonnegative logarithmic weights make the objective nondecreasing on the orthant. -/
theorem weightedLog_monotone {w x y : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hxy : x ≤ y) : weightedLog w x ≤ weightedLog w y := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact Real.log_le_log (by linarith [hx i]) (by linarith [hxy i])

/-- Existence of an optimum rules out negative prices even for ignored coordinates,
and rules out zero prices for every positively weighted coordinate. -/
theorem weightedLog_price_signs {w q x : Fin n → ℝ} {W : ℝ} (j : Fin n)
    (hw : ∀ i, 0 ≤ w i) (hwj : 0 < w j) (hx : ∀ i, 0 ≤ x i) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    (∀ i, 0 ≤ q i) ∧ ∀ i, 0 < w i → 0 < q i := by
  have hnonneg : ∀ i, 0 ≤ q i := by
    intro i
    by_contra hn
    have hqi : q i < 0 := lt_of_not_ge hn
    let t := (max (q j) 0 + 1) / (-q i)
    have ht : 0 < t := div_pos (by linarith [le_max_right (q j) 0]) (by linarith)
    let y := x + Pi.single i t
    have hxy : x ≤ y := by
      intro k
      by_cases hki : k = i
      · subst k; simp [y]; linarith
      · simp [y, hki]
    have hy : ∀ k, 0 ≤ y k := fun k => (hx k).trans (hxy k)
    have hz : ∀ k, 0 ≤ (y + Pi.single j 1 : Fin n → ℝ) k := by
      intro k
      by_cases hkj : k = j
      · subst k; simp; linarith [hy j]
      · simpa [Pi.single_apply, hkj] using hy k
    have hcost : q ⬝ᵥ (y + Pi.single j 1) ≤ W := by
      simp only [y, dotProduct_add, dotProduct_single, mul_one]
      have he : t * (-q i) = max (q j) 0 + 1 := div_mul_cancel₀ _ (by linarith)
      nlinarith only [he, hb, le_max_left (q j) 0]
    have hgain := (weightedLog_monotone hw hx hxy).trans_lt
      (weightedLog_increase hy j hwj zero_lt_one)
    exact (not_lt_of_ge (ho _ hz hcost)) hgain
  refine ⟨hnonneg, fun i hwi => ?_⟩
  by_contra hn
  have hqi : q i = 0 := le_antisymm (le_of_not_gt hn) (hnonneg i)
  have hy : ∀ k, 0 ≤ (x + Pi.single i 1 : Fin n → ℝ) k := by
    intro k
    by_cases hki : k = i
    · subst k; simp; linarith [hx i]
    · simpa [Pi.single_apply, hki] using hx k
  have hcost : q ⬝ᵥ (x + Pi.single i 1) ≤ W := by
    simpa [dotProduct_add, dotProduct_single, hqi] using hb
  exact (not_lt_of_ge (ho _ hy hcost)) (weightedLog_increase hx i hwi zero_lt_one)

/-- An ignored coordinate has zero expenditure at any optimum. -/
theorem weightedLog_ignored_expenditure {w q x : Fin n → ℝ} {W : ℝ} (j : Fin n)
    (hw : ∀ i, 0 ≤ w i) (hwj : 0 < w j) (hx : ∀ i, 0 ≤ x i) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x)
    (i : Fin n) (hwi : w i = 0) : q i * x i = 0 := by
  have hq := weightedLog_price_signs j hw hwj hx hb ho
  have he := weightedLog_budget_eq j hwj (hq.2 j hwj) hx hb ho
  let y := Function.update x i 0
  have hy : ∀ k, 0 ≤ y k := by
    intro k
    by_cases hki : k = i <;> simp [y, hki, hx k]
  have hsub : y = x - Pi.single i (x i) := by
    funext k
    by_cases hki : k = i <;> simp [y, hki]
  have hvalue : q ⬝ᵥ y = q ⬝ᵥ x - q i * x i := by
    rw [hsub, dotProduct_sub, dotProduct_single]
  have hyb : q ⬝ᵥ y ≤ W := by
    rw [hvalue]
    linarith [mul_nonneg (hq.1 i) (hx i)]
  have hu : weightedLog w y = weightedLog w x := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · subst k; simp [hwi]
    · simp [y, hki]
  have hyo : ∀ z, (∀ k, 0 ≤ z k) → q ⬝ᵥ z ≤ W → weightedLog w z ≤ weightedLog w y := by
    intro z hz hzb
    rw [hu]
    exact ho z hz hzb
  have hey := weightedLog_budget_eq j hwj (hq.2 j hwj) hy hyb hyo
  linarith only [hey, hvalue, he]

/-- Boundary-inclusive KKT conditions with arbitrary initially signed prices and ignored
coordinates. Price signs, zero expenditure on ignored coordinates and budget exhaustion
follow from global optimization, rather than being additional economic assumptions. -/
theorem weightedLog_mixed_budget_kkt {w q x : Fin n → ℝ} {W : ℝ} (j₀ : Fin n)
    (hw : ∀ i, 0 ≤ w i) (hw₀ : 0 < w j₀) (hx : ∀ i, 0 ≤ x i)
    (hW : 0 < W) (hb : q ⬝ᵥ x ≤ W)
    (ho : ∀ y, (∀ i, 0 ≤ y i) → q ⬝ᵥ y ≤ W → weightedLog w y ≤ weightedLog w x) :
    q ⬝ᵥ x = W ∧ ∃ L : ℝ, 0 < L ∧ ∀ i,
      w i ≤ L * q i * (x i + 1) ∧ (0 < x i → L * q i * (x i + 1) = w i) := by
  have hq := weightedLog_price_signs j₀ hw hw₀ hx hb ho
  have hbe := weightedLog_budget_eq j₀ hw₀ (hq.2 j₀ hw₀) hx hb ho
  have hex : ∃ j, 0 < w j ∧ 0 < x j := by
    by_contra hn
    have hz : ∀ i, q i * x i = 0 := by
      intro i
      rcases (hw i).eq_or_lt with hwz | hwp
      · exact weightedLog_ignored_expenditure j₀ hw hw₀ hx hb ho i hwz.symm
      · have hxi : x i = 0 := by
          apply le_antisymm _ (hx i)
          by_contra hnn
          exact hn ⟨i, hwp, lt_of_not_ge hnn⟩
        rw [hxi, mul_zero]
    have hzero : q ⬝ᵥ x = 0 := Finset.sum_eq_zero (fun i _ => hz i)
    linarith only [hbe, hzero, hW]
  obtain ⟨j, hwj, hj⟩ := hex
  let g : Fin n → ℝ := fun i => w i / (x i + 1)
  let L := g j / q j
  have hL : 0 < L := div_pos (div_pos hwj (by linarith)) (hq.2 j hwj)
  have hLg : L * q j = g j := div_mul_cancel₀ _ (hq.2 j hwj).ne'
  refine ⟨hbe, L, hL, fun i => ?_⟩
  rcases (hw i).eq_or_lt with hwz | hwi
  · have hzero := weightedLog_ignored_expenditure j₀ hw hw₀ hx hb ho i hwz.symm
    refine ⟨?_, fun hi => ?_⟩
    · rw [← hwz]
      exact mul_nonneg (mul_nonneg hL.le (hq.1 i)) (by linarith [hx i])
    · have hqi : q i = 0 := (mul_eq_zero.mp hzero).resolve_right hi.ne'
      simp [hqi, ← hwz]
  · have hineq : g i ≤ L * q i := by
      apply (mul_le_mul_iff_left₀ (hq.2 j hwj)).mp
      calc
        g i * q j ≤ g j * q i :=
          weightedLog_exchange_inequality i j (hq.2 i hwi) (hq.2 j hwj) hx hb ho hj
        _ = (L * q i) * q j := by rw [← hLg]; ring
    refine ⟨(div_le_iff₀ (show 0 < x i + 1 by linarith [hx i])).mp hineq, ?_⟩
    intro hi
    have he : g i = L * q i := by
      apply le_antisymm hineq
      apply (mul_le_mul_iff_left₀ (hq.2 j hwj)).mp
      calc
        (L * q i) * q j = g j * q i := by rw [← hLg]; ring
        _ ≤ g i * q j :=
          weightedLog_exchange_inequality j i (hq.2 j hwj) (hq.2 i hwi) hx hb ho hi
    exact ((div_eq_iff (show x i + 1 ≠ 0 by linarith [hx i])).mp he).symm

end Kreps.EfficiencyAndCore
