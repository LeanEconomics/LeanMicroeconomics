/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.EfficiencyIndex
import Mathlib.Data.Fin.VecNotation

/-!
# The money pump index

Chambers and Echenique, *Revealed Preference Theory*, Section 5.1.3 (pp. 73-74): the index (5.1) of
a violation of GARP, its interpretation, and the comparison with AEI in Figure 5.2.

A violation is a cyclic sequence `k : Fin (n + 1) → κ` of observations, each revealed preferred to
the next one and at least one strictly; `l + 1` is the cyclic successor. The index lies strictly
between 0 and 1. It is an average of the numbers one minus the cost ratio of the links, weighted by
expenditures. A positive value of (5.1) for an arbitrary sequence is not a violation of GARP
(`claim_5_1_3_positive_not_violation`).
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

variable {κ ι : Type*} [Fintype ι] {n : ℕ}

/-- The cyclic sequence `k` is a violation of GARP (p. 73). -/
structure IsViolation (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) : Prop where
  weak : ∀ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) ≤ D.p (k l) ⬝ᵥ D.x (k l)
  strict : ∃ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) < D.p (k l) ⬝ᵥ D.x (k l)

/-- The money obtained by trading along the sequence, the numerator of (5.1). -/
def pumpedMoney (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) : ℝ :=
  ∑ l, D.p (k l) ⬝ᵥ (D.x (k l) - D.x (k (l + 1)))

/-- The **money pump index** (5.1), p. 74. -/
noncomputable def moneyPumpIndex (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) : ℝ :=
  pumpedMoney D k / ∑ l, D.p (k l) ⬝ᵥ D.x (k l)

/-! ### Cycles -/

/-- Going round the cycle leads from every position to every other one. -/
theorem pump_reach {R : Fin (n + 1) → Fin (n + 1) → Prop} (h : ∀ l, R l (l + 1))
    (a b : Fin (n + 1)) : ReflTransGen R a b := by
  have h1 : ReflTransGen R a (Fin.last n) := by
    induction a using Fin.reverseInduction with
    | last => exact ReflTransGen.refl
    | cast i ih => exact ReflTransGen.head (Fin.coeSucc_eq_succ (a := i) ▸ h i.castSucc) ih
  have h2 : ReflTransGen R 0 b := by
    induction b using Fin.induction with
    | zero => exact ReflTransGen.refl
    | succ i ih => exact ih.tail (Fin.coeSucc_eq_succ (a := i) ▸ h i.castSucc)
  exact (h1.tail (Fin.last_add_one n ▸ h (Fin.last n))).trans h2

/-- A cycle with a strict comparison violates GARP for a matrix. -/
theorem pump_not_matrixGARP {a : κ → κ → ℝ} {k : Fin (n + 1) → κ}
    (hw : ∀ l, a (k l) (k (l + 1)) ≤ 0) (hs : ∃ l, a (k l) (k (l + 1)) < 0) :
    ¬ MatrixGARP a := by
  obtain ⟨l, hl⟩ := hs
  intro h
  refine h (k (l + 1)) (k l) (ReflTransGen.lift k (fun a b hab => ?_) _ _
    (pump_reach (R := fun a b => b = a + 1) (fun _ => rfl) (l + 1) l)) hl
  subst hab
  exact hw a

/-- **GARP fails iff there is a cyclic sequence that violates it** (p. 73). -/
theorem claim_5_1_3_violation_iff (D : Dataset κ (Orthant ι)) :
    ¬ D.GARP ↔ ∃ (n : ℕ) (k : Fin (n + 1) → κ), IsViolation D k := by
  constructor
  · intro h
    rw [Dataset.claim_3_1_garp_iff_seq] at h
    push Not at h
    obtain ⟨L, k, hL, hw, i, hi, hne⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by lia⟩
    have hnext : ∀ l : Fin (n + 1), k ((l + 1 : Fin (n + 1)) : ℕ) = k ((l : ℕ) + 1) := by
      intro l
      rcases eq_or_ne l (Fin.last n) with rfl | hl
      · rw [Fin.last_add_one, Fin.val_zero, Fin.val_last, hL]
      · rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last l) hl)]
    refine ⟨n, fun l => k l, fun l => ?_, ⟨i, hi⟩, ?_⟩
    · rw [hnext]
      exact hw l l.2
    · rw [hnext]
      exact lt_of_le_of_ne (hw i hi) hne
  · rintro ⟨n, k, hw, hs⟩ h
    rw [Dataset.garp_iff_matrixGARP] at h
    exact pump_not_matrixGARP (fun l => Dataset.excess_nonpos_iff.2 (hw l))
      (hs.imp fun l => Dataset.excess_neg_iff.2) h

/-! ### Bounds -/

/-- The money is the total expenditure minus the total cost of the next bundles. -/
theorem pumpedMoney_eq (D : Dataset κ (Orthant ι)) (k : Fin (n + 1) → κ) :
    pumpedMoney D k = ∑ l, D.p (k l) ⬝ᵥ D.x (k l) - ∑ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) := by
  simp only [pumpedMoney, dotProduct_sub, Finset.sum_sub_distrib]

/-- The total expenditure in a violation is positive. -/
theorem IsViolation.expenditure_pos {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) : 0 < ∑ l, D.p (k l) ⬝ᵥ D.x (k l) := by
  obtain ⟨l, hl⟩ := h.strict
  exact Finset.sum_pos' (fun l _ => efficiency_cost_nonneg D _ _)
    ⟨l, Finset.mem_univ l, (efficiency_cost_nonneg D _ _).trans_lt hl⟩

/-- **The money pump** (Chambers-Echenique, p. 74): trading along a violation yields a positive
amount of money. -/
theorem claim_5_1_3_money_pump {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) : 0 < pumpedMoney D k := by
  obtain ⟨l, hl⟩ := h.strict
  refine Finset.sum_pos' (fun l _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
  · rw [dotProduct_sub]
    exact sub_nonneg.2 (h.weak l)
  · rw [dotProduct_sub]
    exact sub_pos.2 hl

/-- **The index of a violation is strictly between 0 and 1** (Chambers-Echenique, p. 74: the money
as a fraction of total expenditure). -/
theorem claim_5_1_3_bounds {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) : 0 < moneyPumpIndex D k ∧ moneyPumpIndex D k < 1 := by
  have hE := h.expenditure_pos
  refine ⟨div_pos (claim_5_1_3_money_pump h) hE, (div_lt_one hE).2 ?_⟩
  rw [pumpedMoney_eq, sub_lt_self_iff]
  obtain ⟨l, hl⟩ := h.strict
  refine Finset.sum_pos' (fun l _ => efficiency_cost_nonneg D _ _) ⟨l - 1, Finset.mem_univ _, ?_⟩
  rw [sub_add_cancel]
  have hne : D.x (k l) ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hl
    exact hl.not_ge (efficiency_cost_nonneg D _ _)
  have := strong_dot_lt (D.price_pos (k (l - 1))) (lt_of_le_of_ne (D.mem (k l)) hne.symm)
  rwa [dotProduct_zero] at this

/-- **The index treats all links equally** (p. 73): it lies between one minus the largest and one
minus the smallest cost ratio of the links. -/
theorem claim_5_1_3_average {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) {r s : ℝ}
    (hr : ∀ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) ≤ r * D.p (k l) ⬝ᵥ D.x (k l))
    (hs : ∀ l, s * D.p (k l) ⬝ᵥ D.x (k l) ≤ D.p (k l) ⬝ᵥ D.x (k (l + 1))) :
    1 - r ≤ moneyPumpIndex D k ∧ moneyPumpIndex D k ≤ 1 - s := by
  have hE := h.expenditure_pos
  have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hr l
  have h2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hs l
  rw [← Finset.mul_sum] at h1 h2
  rw [moneyPumpIndex, le_div_iff₀ hE, div_le_iff₀ hE, pumpedMoney_eq]
  constructor <;> linarith

/-- **AEI breaks a cycle at its weakest link** (Chambers-Echenique, p. 73): the index is at most the
largest cost ratio of the links of any violation. -/
theorem claim_5_1_3_weakest_link {D : Dataset κ (Orthant ι)} {k : Fin (n + 1) → κ}
    (h : IsViolation D k) {r : ℝ}
    (hr : ∀ l, D.p (k l) ⬝ᵥ D.x (k (l + 1)) ≤ r * D.p (k l) ⬝ᵥ D.x (k l)) :
    afriatIndex D ≤ r := by
  refine csSup_le ⟨0, efficientFactors_zero D⟩ fun e he => ?_
  by_contra hlt
  rw [not_le] at hlt
  refine pump_not_matrixGARP (k := k) (fun l => ?_) ?_ ((deflatedGARP_iff_matrix D _).1 he.2.2)
  · have := mul_le_mul_of_nonneg_right hlt.le (efficiency_cost_nonneg D (k l) (k l))
    linarith [hr l]
  · obtain ⟨l, hl⟩ := h.strict
    refine ⟨l, ?_⟩
    have := mul_lt_mul_of_pos_right hlt ((efficiency_cost_nonneg D _ _).trans_lt hl)
    linarith [hr l]

/-! ### Two observations -/

/-- The sequence of the two observations. -/
theorem pump_two (D : Dataset Bool (Orthant ι)) :
    pumpedMoney D ![false, true] = D.p false ⬝ᵥ (D.x false - D.x true) +
        D.p true ⬝ᵥ (D.x true - D.x false) ∧
      moneyPumpIndex D ![false, true] = (D.p false ⬝ᵥ (D.x false - D.x true) +
        D.p true ⬝ᵥ (D.x true - D.x false)) /
          (D.p false ⬝ᵥ D.x false + D.p true ⬝ᵥ D.x true) := by
  constructor <;> simp [moneyPumpIndex, pumpedMoney, Fin.sum_univ_two] <;> ring

/-- **The money pump for two observations** (Chambers-Echenique, p. 74). If the data violate WARP,
the outsider obtains `p · (x - x') + p' · (x' - x) > 0`, and the index is this amount as a fraction
of total expenditure. If each bundle is strictly inside the other budget, as in Figures 5.1 and 5.2,
both trades give a positive amount. -/
theorem claim_5_1_3_two (D : Dataset Bool (Orthant ι)) (h : ¬ D.WARP) :
    0 < D.p false ⬝ᵥ (D.x false - D.x true) + D.p true ⬝ᵥ (D.x true - D.x false) ∧
      0 < moneyPumpIndex D ![false, true] ∧
      ((∀ k, D.p k ⬝ᵥ D.x (!k) < D.p k ⬝ᵥ D.x k) →
        0 < D.p false ⬝ᵥ (D.x false - D.x true) ∧ 0 < D.p true ⬝ᵥ (D.x true - D.x false)) := by
  have hV : IsViolation D ![false, true] := by
    simp only [Dataset.WARP] at h
    push Not at h
    obtain ⟨k, l, h1, h2⟩ := h
    have hkl : l = !k := by
      rcases eq_or_ne k l with rfl | hne
      · exact absurd h2 (lt_irrefl _)
      · revert hne
        cases k <;> cases l <;> simp
    subst hkl
    cases k
    · refine ⟨fun l => ?_, 1, by simpa using h2⟩
      fin_cases l
      exacts [by simpa using h1, by simpa using h2.le]
    · refine ⟨fun l => ?_, 0, by simpa using h2⟩
      fin_cases l
      exacts [by simpa using h2.le, by simpa using h1]
  refine ⟨(pump_two D).1 ▸ claim_5_1_3_money_pump hV, (claim_5_1_3_bounds hV).1, fun hs => ?_⟩
  rw [dotProduct_sub, dotProduct_sub, sub_pos, sub_pos]
  exact ⟨hs false, hs true⟩

/-- **As printed, both amounts of the money pump are positive for all data that violate WARP**
(Chambers-Echenique, p. 74). That is false: one of them can be zero; only the sum is positive in
general. -/
theorem claim_5_1_3_two_printed_false : ¬ boundaryViolation.WARP ∧
    boundaryViolation.p false ⬝ᵥ (boundaryViolation.x false - boundaryViolation.x true) = 0 := by
  refine ⟨claim_5_1_1_one_not_garp.1, ?_⟩
  simp only [boundaryViolation, crossingData, grossPair, dotProduct, Fin.sum_univ_two,
    Pi.sub_apply]
  norm_num

/-- **Figure 5.2** (Chambers-Echenique, p. 74), with the numbers of
`claim_5_1_3_figure_5_2_indices`: the index is `3/16` for `{(x, p), (x', p')}` and `1/4` for
`{(z, p), (x', p')}`, so the violation with `z` is worse, although AEI is the same. -/
theorem claim_5_1_3_figure_5_2 :
    IsViolation figure_5_2_x ![false, true] ∧ IsViolation figure_5_2_z ![false, true] ∧
    moneyPumpIndex figure_5_2_x ![false, true] = 3 / 16 ∧
    moneyPumpIndex figure_5_2_z ![false, true] = 1 / 4 ∧
    moneyPumpIndex figure_5_2_x ![false, true] < moneyPumpIndex figure_5_2_z ![false, true] ∧
    afriatIndex figure_5_2_x = afriatIndex figure_5_2_z := by
  have h1 : moneyPumpIndex figure_5_2_x ![false, true] = 3 / 16 := by
    rw [(pump_two _).2]
    simp only [figure_5_2_x, crossingData, grossPair, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    norm_num
  have h2 : moneyPumpIndex figure_5_2_z ![false, true] = 1 / 4 := by
    rw [(pump_two _).2]
    simp only [figure_5_2_z, crossingData, grossPair, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    norm_num
  refine ⟨⟨fun l => ?_, 0, ?_⟩, ⟨fun l => ?_, 0, ?_⟩, h1, h2, ?_, ?_⟩
  · fin_cases l <;>
      norm_num [figure_5_2_x, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · norm_num [figure_5_2_x, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · fin_cases l <;>
      norm_num [figure_5_2_z, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · norm_num [figure_5_2_z, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · rw [h1, h2]
    norm_num
  · rw [claim_5_1_3_figure_5_2_indices.1.1, claim_5_1_3_figure_5_2_indices.1.2]

/-- **A positive value of (5.1) alone does not show a violation.** For `(0, 6)` at prices `(1, 2)`
and `(1, 1)` at prices `(2, 1)` the expression is `2/5`, and the data satisfy GARP: the sequence is
not a cycle of revealed preference. -/
theorem claim_5_1_3_positive_not_violation :
    let D := crossingData ![0, 6] ![1, 1] (efficiency_nonneg le_rfl (by norm_num))
      (efficiency_nonneg zero_le_one zero_le_one)
    D.GARP ∧ moneyPumpIndex D ![false, true] = 2 / 5 := by
  intro D
  refine ⟨(theorem_3_4 D).2 fun k l => ?_, ?_⟩
  · cases k <;> cases l <;>
      norm_num [D, crossingData, grossPair, dotProduct, Fin.sum_univ_two]
  · rw [(pump_two _).2]
    simp only [D, crossingData, grossPair, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    norm_num

end CE.DemandProduction
