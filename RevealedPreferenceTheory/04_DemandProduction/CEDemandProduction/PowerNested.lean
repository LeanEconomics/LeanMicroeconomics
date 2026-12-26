/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.GrossComplements

/-!
# Nested budgets and the power of the test of GARP

Chambers and Echenique, *Revealed Preference Theory*, pp. 71 and 74-75 (Figure 5.3(a)): with nested
budgets no choices violate GARP.

Taken literally the claim is false: two nested budgets can have a point of an axis in common, and
then there are choices that violate WARP (`claim_5_2_nested_printed_false`). It is true if the
smaller budget does not reach the larger budget line (`claim_5_2_nested`, the case of
Figure 5.3(a)), and also if all chosen bundles are strictly positive (`claim_5_2_nested_interior`).
The extreme case of the text, incomes that vary with constant relative prices, is
`claim_5_2_common_prices`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι]

/-- The budget set of nonnegative bundles at prices `p` and income `m`. -/
def powerBudget (p : ι → ℝ) (m : ℝ) : Set (ι → ℝ) := {y | 0 ≤ y ∧ p ⬝ᵥ y ≤ m}

/-- The budget set of observation `k`; the income is the expenditure. -/
abbrev observedBudget (D : Dataset κ (Orthant ι)) (k : κ) : Set (ι → ℝ) :=
  powerBudget (D.p k) (D.p k ⬝ᵥ D.x k)

/-- The budget `(p, m)` is inside the budget `(q, n)` and does not reach its budget line. -/
def StrictlyInside (p : ι → ℝ) (m : ℝ) (q : ι → ℝ) (n : ℝ) : Prop :=
  ∀ y ∈ powerBudget p m, q ⬝ᵥ y < n

/-- If the bundle of `k` costs less than the income of `l`, the budget of `l` is not inside the
budget of `k`. -/
theorem power_not_subset (D : Dataset κ (Orthant ι)) {k l : κ}
    (h : D.p l ⬝ᵥ D.x k < D.p l ⬝ᵥ D.x l) : ¬ observedBudget D l ⊆ observedBudget D k := by
  intro hsub
  have hne : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp [dotProduct] at h
  have hs : 0 < ∑ i, D.p l i := Finset.sum_pos (fun i _ => D.price_pos l i) Finset.univ_nonempty
  have hs' : 0 < ∑ i, D.p k i := Finset.sum_pos (fun i _ => D.price_pos k i) Finset.univ_nonempty
  let δ := (D.p l ⬝ᵥ D.x l - D.p l ⬝ᵥ D.x k) / ∑ i, D.p l i
  have hδ : 0 < δ := div_pos (sub_pos.2 h) hs
  have hval : ∀ q : ι → ℝ, q ⬝ᵥ (D.x k + fun _ => δ) = q ⬝ᵥ D.x k + (∑ i, q i) * δ := by
    intro q
    rw [dotProduct_add]
    simp only [dotProduct, Finset.sum_mul]
  have h1 : (D.x k + fun _ => δ) ∈ observedBudget D l := by
    refine ⟨add_nonneg (D.mem k) fun _ => hδ.le, ?_⟩
    rw [hval, mul_div_cancel₀ _ hs.ne']
    linarith
  have h2 := (hsub h1).2
  rw [hval] at h2
  have := mul_pos hs' hδ
  linarith

/-- If a bundle is revealed preferred only to bundles from smaller budgets, GARP holds. -/
theorem power_garp_of_subset (D : Dataset κ (Orthant ι))
    (h : ∀ k l, D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k → observedBudget D l ⊆ observedBudget D k) :
    D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  intro k l hkl hlk
  refine power_not_subset D (Dataset.excess_neg_iff.1 hlk) ?_
  clear hlk
  induction hkl with
  | refl => exact subset_rfl
  | tail _ hbc ih => exact (h _ _ (Dataset.excess_nonpos_iff.1 hbc)).trans ih

/-- **Nested budgets have no power** (Chambers-Echenique, pp. 71, 74, Figure 5.3(a)): if of any two
budgets that differ one is inside the other and does not reach its budget line, then no choices on
the budget lines violate GARP. -/
theorem claim_5_2_nested (D : Dataset κ (Orthant ι))
    (h : ∀ k l, observedBudget D k = observedBudget D l ∨
      StrictlyInside (D.p k) (D.p k ⬝ᵥ D.x k) (D.p l) (D.p l ⬝ᵥ D.x l) ∨
      StrictlyInside (D.p l) (D.p l ⬝ᵥ D.x l) (D.p k) (D.p k ⬝ᵥ D.x k)) : D.GARP := by
  refine power_garp_of_subset D fun k l hkl => ?_
  rcases h k l with h | h | h
  · exact h.ge
  · exact absurd (h _ ⟨D.mem l, hkl⟩) (lt_irrefl _)
  · exact fun y hy => ⟨hy.1, (h y hy).le⟩

/-- **Nested budgets and strictly positive bundles**: if of any two budgets one is inside the other,
possibly with common points on the axes, then no strictly positive choices violate GARP. -/
theorem claim_5_2_nested_interior (D : Dataset κ (Orthant ι)) (hx : ∀ k i, 0 < D.x k i)
    (h : ∀ k l, observedBudget D k ⊆ observedBudget D l ∨
      observedBudget D l ⊆ observedBudget D k) : D.GARP := by
  classical
  refine power_garp_of_subset D fun k l hkl => ?_
  rcases h k l with h | h
  swap
  · exact h
  by_cases hne : Nonempty ι
  swap
  · rw [not_nonempty_iff] at hne
    exact fun y hy => ⟨hy.1, by simp [dotProduct]⟩
  have hm : ∀ k, 0 < D.p k ⬝ᵥ D.x k := fun k =>
    Finset.sum_pos (fun i _ => mul_pos (D.price_pos k i) (hx k i)) Finset.univ_nonempty
  have hk := hm k
  have hl := hm l
  set mk := D.p k ⬝ᵥ D.x k with hmk
  set ml := D.p l ⬝ᵥ D.x l with hml
  -- the corners of the smaller budget are in the larger one
  have hcorner : ∀ i, 0 ≤ ml * D.p k i - mk * D.p l i := by
    intro i
    have h1 : Pi.single i (mk / D.p k i) ∈ observedBudget D k := by
      refine ⟨Pi.single_nonneg.2 (div_nonneg hk.le (D.price_pos k i).le), ?_⟩
      rw [dotProduct_single, mul_div_cancel₀ _ (D.price_pos k i).ne']
    have h2 := (h h1).2
    rw [dotProduct_single, mul_div_assoc', div_le_iff₀ (D.price_pos k i)] at h2
    linarith
  have hsum : ∑ i, (ml * D.p k i - mk * D.p l i) * D.x l i ≤ 0 := by
    have h1 : ∑ i, (ml * D.p k i - mk * D.p l i) * D.x l i = ml * D.p k ⬝ᵥ D.x l - mk * ml := by
      rw [hml]
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    linarith [mul_le_mul_of_nonneg_left hkl hl.le]
  have hzero : ∀ i, ml * D.p k i = mk * D.p l i := by
    intro i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hcorner i) (hx l i).le).1 (le_antisymm hsum (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hcorner i) (hx l i).le)) i (Finset.mem_univ i)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hx l i).ne')
  rintro y ⟨hy0, hy⟩
  refine ⟨hy0, le_of_mul_le_mul_left ?_ hl⟩
  have h1 : ml * D.p k ⬝ᵥ y = mk * D.p l ⬝ᵥ y := by
    simp only [dotProduct, Finset.mul_sum, ← mul_assoc, hzero]
  rw [h1, mul_comm ml]
  exact mul_le_mul_of_nonneg_left hy hk.le

/-- **Incomes vary and relative prices do not** (Chambers-Echenique, pp. 72, 74): if all price
vectors are multiples of one of them, no choices violate GARP. -/
theorem claim_5_2_common_prices (D : Dataset κ (Orthant ι)) {q : ι → ℝ} {c : κ → ℝ}
    (hc : ∀ k, 0 < c k) (h : ∀ k, D.p k = c k • q) : D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  have key : ∀ k y, D.p k ⬝ᵥ y = c k * q ⬝ᵥ y := fun k y => by
    rw [h, smul_dotProduct, smul_eq_mul]
  intro k l hkl hlk
  have h1 : q ⬝ᵥ D.x l ≤ q ⬝ᵥ D.x k := by
    clear hlk
    induction hkl with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      have := Dataset.excess_nonpos_iff.1 hbc
      rw [key, key] at this
      exact (le_of_mul_le_mul_left this (hc _)).trans ih
  have h2 := Dataset.excess_neg_iff.1 hlk
  rw [key, key] at h2
  exact (lt_of_mul_lt_mul_left h2 (hc l).le).not_ge h1

/-- Two nested budgets with the common point `(1, 0)`: prices `(1, 1)` and `(1, 1/2)`, incomes one,
bundles `(0, 1)` and `(1, 0)`. -/
noncomputable def touchingData : Dataset Bool (Orthant (Fin 2)) :=
  grossPair ![1, 1] ![1, 1 / 2] ![0, 1] ![1, 0]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- **The claim on nested budgets as printed is false** (Chambers-Echenique, p. 71): the first
budget of `touchingData` is inside the second one, and the choices violate WARP. -/
theorem claim_5_2_nested_printed_false :
    observedBudget touchingData false ⊆ observedBudget touchingData true ∧
      ¬ touchingData.WARP ∧ ¬ touchingData.GARP := by
  have hW : ¬ touchingData.WARP := by
    intro h
    refine h false true ?_ ?_ <;>
      norm_num [touchingData, grossPair, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, hW, fun h => hW h.warp⟩
  rintro y ⟨hy0, hy⟩
  refine ⟨hy0, ?_⟩
  have h1 : 0 ≤ y 1 := hy0 1
  simp only [touchingData, grossPair, dotProduct, Fin.sum_univ_two] at hy ⊢
  norm_num at hy ⊢
  linarith

/-- An instance of `claim_5_2_nested`: prices `(1, 2)` and `(2, 1)`, incomes 12 and 36, so that the
budget lines do not meet. -/
theorem claim_5_2_nested_instance :
    StrictlyInside (![1, 2] : Fin 2 → ℝ) 12 ![2, 1] 36 := by
  rintro y ⟨hy0, hy⟩
  have h0 : 0 ≤ y 0 := hy0 0
  have h1 : 0 ≤ y 1 := hy0 1
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hy ⊢
  linarith

end CE.DemandProduction
