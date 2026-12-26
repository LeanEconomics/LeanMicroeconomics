/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenStrategies
import Mathlib.Tactic.FinCases

/-!
# Example 9.1: single crossing is not sufficient with three bidders

Krishna, *Auction Theory*, pp. 133-134. Bidders are numbered from `0`. The values are
`v_1 = x_1 + 2 x_2 x_3 + α (x_2 + x_3)`, `v_2 = x_1 / 2 + x_2` and `v_3 = x_3`, with signals in
`[0, 1]`.

* `example_9_1_singleCrossing`: the single crossing condition holds for `0 < α < 1/18`.
* `example_9_1`: then no profile of strategies whatever, monotone or not, equilibrium or not, is
  efficient. The proof uses only the plans while all bidders are active.
* `example_9_1_printed_false`: the book asks only for `α < 1/18`; for `α = 0` the single crossing
  condition fails. (For `α < 0` the values are not nondecreasing in the signals.)
* `example_9_1_average`: the average crossing condition fails.
-/

namespace Krishna.EnglishEfficiency

/-- The valuations of Example 9.1 (Krishna, p. 133). -/
noncomputable def productValuations (α : ℝ) (hα : 0 ≤ α) : Valuations (Fin 3) where
  ω _ := 1
  ω_pos _ := one_pos
  v := ![fun x => x 0 + 2 * (x 1 * x 2) + α * (x 1 + x 2), fun x => 1/2 * x 0 + x 1, fun x => x 2]
  dv := ![![fun _ => 1, fun x => 2 * x 2 + α, fun x => 2 * x 1 + α],
    ![fun _ => 1/2, fun _ => 1, fun _ => 0], ![fun _ => 0, fun _ => 0, fun _ => 1]]
  hasFDeriv i x _ := by
    have h : ∀ j : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ => x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
      fun j => hasFDerivAt_apply j x
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases i
    · refine (((h 0).add (((h 1).mul (h 2)).const_mul 2)).add
        (((h 1).add (h 2)).const_mul α)).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
      ring
    · refine (((h 0).const_mul (1/2)).add (h 1)).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
    · refine (h 2).congr_fderiv ?_
      ext y
      simp [Fin.sum_univ_three]
  dv_cont i j := by
    refine Continuous.continuousOn ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · change Continuous fun x : Fin 3 → ℝ => 2 * x 2 + α
      fun_prop
    · change Continuous fun x : Fin 3 → ℝ => 2 * x 1 + α
      fun_prop
    all_goals exact continuous_const
  v_zero i := by fin_cases i <;> simp
  dv_nonneg i j x hx := by
    have h1 := hx.1 1
    have h2 := hx.1 2
    simp only [Pi.zero_apply] at h1 h2
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  dv_own_pos i x _ := by fin_cases i <;> simp

/-- The formulas of Example 9.1. -/
theorem productValuations_v {α : ℝ} (hα : 0 ≤ α) (x : Fin 3 → ℝ) :
    (productValuations α hα).v 0 x = x 0 + 2 * (x 1 * x 2) + α * (x 1 + x 2) ∧
      (productValuations α hα).v 1 x = 1/2 * x 0 + x 1 ∧ (productValuations α hα).v 2 x = x 2 :=
  ⟨rfl, rfl, rfl⟩

/-- **Example 9.1: the single crossing condition holds** if `0 < α < 1` (Krishna, p. 133, where
`α < 1/18`). -/
theorem example_9_1_singleCrossing {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (productValuations α h0.le).SingleCrossing := by
  intro i j hij x hx hi hj
  have p0 := hx.1 0
  have p1 := hx.1 1
  have p2 := hx.1 2
  simp only [Pi.zero_apply] at p0 p1 p2
  obtain ⟨e0, e1, e2⟩ := productValuations_v h0.le x
  -- the comparisons of `v_1` with `v_2` and with `v_3`
  have c1 : (productValuations α h0.le).v 0 x = (productValuations α h0.le).v 1 x →
      2 * x 2 + α < 1 := by
    intro h
    rw [e0, e1] at h
    by_contra hge
    rw [not_lt] at hge
    have h3 : 0 ≤ (2 * x 2 + α - 1) * x 1 := mul_nonneg (by linarith) p1
    have h4 : 0 ≤ α * x 2 := mul_nonneg h0.le p2
    have h5 : α * x 2 = 0 := by nlinarith
    have h6 : x 2 = 0 := (mul_eq_zero.1 h5).resolve_left h0.ne'
    linarith
  have c2 : (productValuations α h0.le).v 0 x = (productValuations α h0.le).v 2 x →
      2 * x 1 + α < 1 := by
    intro h
    rw [e0, e2] at h
    by_contra hge
    rw [not_lt] at hge
    have h3 : 0 ≤ (2 * x 1 + α - 1) * x 2 := mul_nonneg (by linarith) p2
    have h4 : 0 ≤ α * x 1 := mul_nonneg h0.le p1
    have h5 : α * x 1 = 0 := by nlinarith
    have h6 : x 1 = 0 := (mul_eq_zero.1 h5).resolve_left h0.ne'
    linarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact c1 (le_antisymm (hj 0) (hi 1))
  · exact c2 (le_antisymm (hj 0) (hi 2))
  · change (1/2 : ℝ) < 1; norm_num
  · exact absurd rfl hij
  · exact zero_lt_one
  · exact zero_lt_one
  · exact zero_lt_one
  · exact absurd rfl hij

/-- **Example 9.1 is false as printed for `α = 0`** (Krishna, p. 133): at the signals
`(0, 1/2, 1/2)` all values are `1/2`, while `∂v_1/∂x_2 = 1 = ∂v_2/∂x_2`. -/
theorem example_9_1_printed_false : ¬ (productValuations 0 le_rfl).SingleCrossing := by
  intro h
  obtain ⟨e0, e1, e2⟩ := productValuations_v le_rfl ![0, 1/2, 1/2]
  have e0' : (productValuations 0 le_rfl).v 0 ![0, 1/2, 1/2] = 1/2 := by
    rw [e0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have e1' : (productValuations 0 le_rfl).v 1 ![0, 1/2, 1/2] = 1/2 := by
    rw [e1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have e2' : (productValuations 0 le_rfl).v 2 ![0, 1/2, 1/2] = 1/2 := by
    rw [e2]; simp
  have hall : ∀ k, (productValuations 0 le_rfl).v k ![0, 1/2, 1/2] = 1/2 := by
    intro k
    fin_cases k
    · exact e0'
    · exact e1'
    · exact e2'
  have hx : ![0, 1/2, 1/2] ∈ (productValuations 0 le_rfl).box := by
    constructor <;> intro i <;> fin_cases i
    · exact le_rfl
    · change (0 : ℝ) ≤ 1/2; norm_num
    · change (0 : ℝ) ≤ 1/2; norm_num
    · exact zero_le_one
    · change (1/2 : ℝ) ≤ 1; norm_num
    · change (1/2 : ℝ) ≤ 1; norm_num
  have := h 0 1 (by decide) _ hx (fun k => by rw [hall, hall]) fun k => by rw [hall, hall]
  change (2 * (1/2) + 0 : ℝ) < 1 at this
  norm_num at this

/-- If a bidder has the strictly highest value, an efficient profile lets some other bidder leave
before him when all are active. -/
theorem IsEfficient.exists_earlier {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Valuations ι}
    {β : ι → ℝ → ExitPlan ι} (hβ : IsEfficient V β) (hn : 2 ≤ Fintype.card ι) {x : ι → ℝ}
    (hx : x ∈ V.box) {w : ι} (hw : ∀ i, i ≠ w → V.v i x < V.v w x) :
    ∃ i, i ≠ w ∧ max (β i (x i) Finset.univ 0) 0 < max (β w (x w) Finset.univ 0) 0 := by
  have : Nonempty ι := ⟨w⟩
  have hwin : winners (plansAt β x) = {w} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨winners_nonempty _, fun i hi => ?_⟩
    by_contra hiw
    exact absurd (hβ x hx i hi w) (not_le.2 (hw i hiw))
  have hnot := (claim_9_6_efficient_iff _ _).1 hwin 0 (by
    rw [clockStage_zero, clockInit, Finset.card_univ]; exact hn)
  rw [clockStage_zero] at hnot
  obtain ⟨i, hi⟩ := leavers_nonempty (plansAt β x) (σ := clockInit ι) Finset.univ_nonempty
  refine ⟨i, fun h => hnot (h ▸ hi), ?_⟩
  have h1 : plannedExit (plansAt β x) (clockInit ι) i ≤ plannedExit (plansAt β x) (clockInit ι) w :=
    (Finset.mem_filter.1 hi).2.trans_le (nextExit_le _ (Finset.mem_univ w))
  refine lt_of_le_of_ne h1 fun h => hnot ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ w, h.symm.trans (Finset.mem_filter.1 hi).2⟩

/-- **Example 9.1** (Krishna, pp. 133-134). For `0 ≤ α < 1/18` no strategies whatever in the English
auction are efficient at all signals. In particular there is no efficient equilibrium, although the
single crossing condition holds for `0 < α < 1/18`. -/
theorem example_9_1 {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1 / 18) (β : Fin 3 → ℝ → ExitPlan (Fin 3)) :
    ¬ IsEfficient (productValuations α h0) β := by
  intro hβ
  set b : Fin 3 → ℝ → ℝ := fun i t => max (β i t Finset.univ 0) 0 with hb
  have hbox : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ![r, s, t] ∈ (productValuations α h0).box := by
    intro r s t hr hs ht
    constructor <;> intro i <;> fin_cases i
    · exact hr.1
    · exact hs.1
    · exact ht.1
    · exact hr.2
    · exact hs.2
    · exact ht.2
  have hv : ∀ r s t : ℝ, (productValuations α h0).v 0 ![r, s, t] = r + 2 * (s * t) + α * (s + t) ∧
      (productValuations α h0).v 1 ![r, s, t] = 1/2 * r + s ∧
      (productValuations α h0).v 2 ![r, s, t] = t := fun r s t => productValuations_v h0 _
  -- who must leave later than somebody else, according to who has the highest value
  have k0 : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      1/2 * r + s < r + 2 * (s * t) + α * (s + t) → t < r + 2 * (s * t) + α * (s + t) →
      b 1 s < b 0 r ∨ b 2 t < b 0 r := by
    intro r s t hr hs ht g1 g2
    obtain ⟨e0, e1, e2⟩ := hv r s t
    obtain ⟨i, hi, hlt⟩ := hβ.exists_earlier (by simp) (hbox r s t hr hs ht) (w := 0) (by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · exact (e1.trans_lt g1).trans_eq e0.symm
      · exact (e2.trans_lt g2).trans_eq e0.symm)
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl hlt
    · exact Or.inr hlt
  have k1 : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      r + 2 * (s * t) + α * (s + t) < 1/2 * r + s → t < 1/2 * r + s →
      b 0 r < b 1 s ∨ b 2 t < b 1 s := by
    intro r s t hr hs ht g1 g2
    obtain ⟨e0, e1, e2⟩ := hv r s t
    obtain ⟨i, hi, hlt⟩ := hβ.exists_earlier (by simp) (hbox r s t hr hs ht) (w := 1) (by
      intro i hi
      fin_cases i
      · exact (e0.trans_lt g1).trans_eq e1.symm
      · exact absurd rfl hi
      · exact (e2.trans_lt g2).trans_eq e1.symm)
    fin_cases i
    · exact Or.inl hlt
    · exact absurd rfl hi
    · exact Or.inr hlt
  have k2 : ∀ r s t : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      r + 2 * (s * t) + α * (s + t) < t → 1/2 * r + s < t → b 0 r < b 2 t ∨ b 1 s < b 2 t := by
    intro r s t hr hs ht g1 g2
    obtain ⟨e0, e1, e2⟩ := hv r s t
    obtain ⟨i, hi, hlt⟩ := hβ.exists_earlier (by simp) (hbox r s t hr hs ht) (w := 2) (by
      intro i hi
      fin_cases i
      · exact (e0.trans_lt g1).trans_eq e2.symm
      · exact (e1.trans_lt g2).trans_eq e2.symm
      · exact absurd rfl hi)
    fin_cases i
    · exact Or.inl hlt
    · exact Or.inr hlt
    · exact absurd rfl hi
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : (1/4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have m3 : (5/16 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  -- a signal of bidder 1 with which he leaves before both `1/4` and `5/16`
  have hr : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 5/32 ∧ b 0 r < b 1 (1/4) ∧ b 0 r < b 2 (5/16) := by
    set ε := (1 - 18 * α) / 32 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hε1 : ε ≤ 1/32 := by rw [hε]; linarith
    rcases le_or_gt (b 1 (1/4)) (b 2 (5/16)) with h | h
    · have := (k1 (1/8 + ε) (1/4) (5/16) ⟨by linarith, by linarith⟩ m2 m3
        (by rw [hε]; linarith) (by linarith)).resolve_right (not_lt.2 h)
      exact ⟨_, by linarith, by linarith, this, this.trans_le h⟩
    · have := (k2 (1/8 - ε) (1/4) (5/16) ⟨by linarith, by linarith⟩ m2 m3
        (by rw [hε]; linarith) (by linarith)).resolve_right (not_lt.2 h.le)
      exact ⟨_, by linarith, by linarith, this.trans h, this⟩
  obtain ⟨r, r0, r1, l1, l2⟩ := hr
  have mr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨r0, by linarith⟩
  rcases k0 r 1 1 mr m1 m1 (by linarith) (by linarith) with h | h
  · rcases k1 r 1 (5/16) mr m1 m3 (by linarith) (by linarith) with h' | h' <;> linarith
  · rcases k2 r (1/4) 1 mr m2 m1 (by linarith) (by linarith) with h' | h' <;> linarith

/-- The parameter range of Example 9.1 is not empty, and there the single crossing condition holds
while the average crossing condition does not. -/
theorem example_9_1_average {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 18) :
    (productValuations α h0.le).SingleCrossing ∧ ¬ (productValuations α h0.le).AverageCrossing :=
  ⟨example_9_1_singleCrossing h0 (by linarith), fun h => by
    obtain ⟨β, -, hβ⟩ := proposition_9_2 h
    exact example_9_1 h0.le h1 β hβ⟩

end Krishna.EnglishEfficiency
