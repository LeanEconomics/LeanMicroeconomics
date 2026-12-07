/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.LiteralLogDemand

/-!
# The literal three-good income experiment

Kreps I, Problem 11.1, p. 287: `log(x₁)+3 log(x₂)+log(x₃+10)` and prices
`(1,2,3)`. Ordinary logarithms require positive first and second quantities;
the third may be zero. At zero income that menu is empty. The demand, positive
budget multiplier and attained indirect value are computed for every positive
income. The third good enters at income 120. Direct differentiation verifies
Corollary 11.2, including the switching point, using matching one-sided derivatives.
The utility derivative and all consumed-good/complementarity conditions are proved.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The exact utility in Problem 11.1, with ordinary logarithms on its stated domain. -/
noncomputable def problem111Utility (x : Fin 3 → ℝ) : ℝ :=
  Real.log (x 0) + 3 * Real.log (x 1) + Real.log (x 2 + 10)

/-- The first two consumptions are positive; the third is nonnegative. -/
def problem111Domain : Set (Fin 3 → ℝ) :=
  {x | x ∈ nonnegOrthant 3 ∧ 0 < x 0 ∧ 0 < x 1}

/-- Actual consumer maximizers at the printed prices `(1,2,3)`. -/
def problem111Demand (y : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ problem111Domain ∧ ![1, 2, 3] ⬝ᵥ x ≤ y ∧
    ∀ z ∈ problem111Domain, ![1, 2, 3] ⬝ᵥ z ≤ y → problem111Utility z ≤ problem111Utility x}

/-- The exact income-dependent optimum, with third-good entry at income 120. -/
noncomputable def problem111Bundle (y : ℝ) : Fin 3 → ℝ :=
  if y ≤ 120 then ![y / 4, 3 * y / 8, 0]
  else ![(y + 30) / 5, 3 * (y + 30) / 10, (y - 120) / 15]

/-- The positive budget multiplier, equal to marginal indirect utility of income. -/
noncomputable def problem111Multiplier (y : ℝ) : ℝ :=
  if y ≤ 120 then 4 / y else 5 / (y + 30)

/-- The attained indirect utility in the two income regimes. -/
noncomputable def problem111Indirect (y : ℝ) : ℝ :=
  if y ≤ 120 then Real.log (y / 4) + 3 * Real.log (3 * y / 8) + Real.log 10
  else Real.log ((y + 30) / 5) + 3 * Real.log (3 * (y + 30) / 10) +
    Real.log ((y + 30) / 15)

/-- The printed utility is the weighted shifted-log specialization. -/
theorem problem111Utility_eq : problem111Utility = literalLogUtility ![1, 3, 1] ![0, 0, 10] := by
  funext x
  simp [problem111Utility, literalLogUtility, Fin.sum_univ_succ, add_assoc]

/-- The ordinary-log domain equals the generic positive-argument domain. -/
theorem problem111Domain_eq : problem111Domain = literalLogDomain ![0, 0, 10] := by
  ext x
  constructor
  · rintro ⟨hx, hx0, hx1⟩
    refine ⟨hx, ?_⟩
    intro i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
    · change 0 < x 2 + 10
      have := hx 2
      linarith
  · rintro ⟨hx, hp⟩
    exact ⟨hx, by simpa using hp 0, by simpa using hp 1⟩

/-- The literal optimum uses the complete generic logarithmic demand correspondence. -/
theorem problem111Demand_eq (y : ℝ) :
    problem111Demand y = literalLogDemand ![1, 3, 1] ![0, 0, 10] ![1, 2, 3] y := by
  simp only [problem111Demand, literalLogDemand, problem111Domain_eq, problem111Utility_eq]

/-- Through income 120, only the first two goods are consumed in the exact stated proportions. -/
theorem problem111_low {y : ℝ} (hy : 0 < y) (hy120 : y ≤ 120) :
    problem111Demand y = {![y / 4, 3 * y / 8, 0]} := by
  rw [problem111Demand_eq]
  apply literalLogDemand_singleton (lam := 4 / y)
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num <;> positivity
    · intro i; fin_cases i <;> norm_num <;> positivity
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
    ring
  · intro i
    fin_cases i
    · change 1 / (y / 4 + 0) ≤ 4 / y * 1
      field_simp
      ring_nf
      exact le_rfl
    · change 3 / (3 * y / 8 + 0) ≤ 4 / y * 2
      field_simp
      ring_nf
      exact le_rfl
    · change 1 / (0 + 10) ≤ 4 / y * 3
      field_simp
      ring_nf
      linarith
  · intro i hi
    fin_cases i
    · change 1 / (y / 4 + 0) = 4 / y * 1
      field_simp
      ring_nf
    · change 3 / (3 * y / 8 + 0) = 4 / y * 2
      field_simp
      ring_nf
    · norm_num at hi

/-- From income 120 upward, all shifted marginal utilities match the budget multiplier. -/
theorem problem111_high {y : ℝ} (hy : 120 ≤ y) :
    problem111Demand y = { ![(y + 30) / 5, 3 * (y + 30) / 10, (y - 120) / 15]} := by
  rw [problem111Demand_eq]
  have hden : 0 < y + 30 := by linarith
  have hshift : (y - 120) / 15 + 10 = (y + 30) / 15 := by ring
  have hg (i : Fin 3) : ![1, 3, 1] i /
      (![(y + 30) / 5, 3 * (y + 30) / 10, (y - 120) / 15] i + ![0, 0, 10] i) =
      5 / (y + 30) * ![1, 2, 3] i := by
    fin_cases i
    · change 1 / ((y + 30) / 5 + 0) = 5 / (y + 30) * 1
      field_simp
      ring_nf
    · change 3 / (3 * (y + 30) / 10 + 0) = 5 / (y + 30) * 2
      field_simp
      ring_nf
    · change 1 / ((y - 120) / 15 + 10) = 5 / (y + 30) * 3
      rw [hshift]
      field_simp
      ring_nf
  apply literalLogDemand_singleton (lam := 5 / (y + 30))
  · intro i; fin_cases i <;> norm_num
  · constructor
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro i; fin_cases i <;> norm_num <;> linarith
  · positivity
  · simp [dotProduct, Fin.sum_univ_succ]
    ring
  · exact fun i => (hg i).le
  · exact fun i _ => hg i

/-- Problem 11.1: complete singleton demand for every positive income. -/
theorem problem_11_1_demand {y : ℝ} (hy : 0 < y) :
    problem111Demand y = {problem111Bundle y} := by
  by_cases h : y ≤ 120
  · simpa only [problem111Bundle, ite_eq_left h] using problem111_low hy h
  · simpa only [problem111Bundle, ite_eq_right h] using problem111_high (le_of_not_ge h)

/-- At zero income the ordinary-log menu is empty, with no artificial use of log zero. -/
theorem problem111_zero_income : problem111Demand 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h0 := hx.1.2.1
  have h1 := hx.1.1 1
  have h2 := hx.1.1 2
  have hb := hx.2.1
  norm_num [dotProduct, Fin.sum_univ_succ] at hb
  linarith

/-- Evaluation of utility at the exact demand yields the stated indirect-utility formula. -/
theorem problem111_indirect_formula (y : ℝ) :
    problem111Utility (problem111Bundle y) = problem111Indirect y := by
  by_cases h : y ≤ 120
  · simp [problem111Bundle, problem111Indirect, problem111Utility, h]
  · have he : (y - 120) / 15 + 10 = (y + 30) / 15 := by ring
    simp [problem111Bundle, problem111Indirect, problem111Utility, h, he]

/-- The indirect-utility formula is the attained maximum over all admissible affordable bundles. -/
theorem problem111_indirect_max {y : ℝ} (hy : 0 < y) :
    IsGreatest (problem111Utility ''
      {x | x ∈ problem111Domain ∧ ![1, 2, 3] ⬝ᵥ x ≤ y}) (problem111Indirect y) := by
  have hx : problem111Bundle y ∈ problem111Demand y := by rw [problem_11_1_demand hy]; rfl
  refine ⟨⟨problem111Bundle y, ⟨hx.1, hx.2.1⟩, problem111_indirect_formula y⟩, ?_⟩
  rintro v ⟨z, hz, rfl⟩
  rw [← problem111_indirect_formula]
  exact hx.2.2 z hz.1 hz.2

/-- Direct differentiation of the lower-income utility formula gives `4/y`. -/
theorem problem111_low_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Real.log (t / 4) + 3 * Real.log (3 * t / 8) + Real.log 10)
      (4 / y) y := by
  have h0 := ((hasDerivAt_id y).div_const 4).log (ne_of_gt (by positivity : 0 < y / 4))
  have h1 := (((hasDerivAt_id y).const_mul 3).div_const 8).log
    (ne_of_gt (by positivity : 0 < 3 * y / 8))
  convert (h0.add (h1.const_mul 3)).add_const (Real.log 10) using 1
  · funext t
    rfl
  · dsimp
    field_simp
    ring

/-- Direct differentiation of the higher-income utility formula gives `5/(y+30)`. -/
theorem problem111_high_derivative {y : ℝ} (hy : 0 < y + 30) :
    HasDerivAt (fun t : ℝ => Real.log ((t + 30) / 5) +
      3 * Real.log (3 * (t + 30) / 10) + Real.log ((t + 30) / 15))
      (5 / (y + 30)) y := by
  have h0 := (((hasDerivAt_id y).add_const 30).div_const 5).log
    (ne_of_gt (by positivity : 0 < (y + 30) / 5))
  have h1 := ((((hasDerivAt_id y).add_const 30).const_mul 3).div_const 10).log
    (ne_of_gt (by positivity : 0 < 3 * (y + 30) / 10))
  have h2 := (((hasDerivAt_id y).add_const 30).div_const 15).log
    (ne_of_gt (by positivity : 0 < (y + 30) / 15))
  convert (h0.add (h1.const_mul 3)).add h2 using 1
  · funext t
    rfl
  · dsimp
    field_simp
    ring

/-- The two utility branches have the same derivative `1/30` at the income threshold. -/
theorem problem111_indirect_threshold :
    HasDerivAt problem111Indirect (1 / 30) 120 := by
  have hl : HasDerivWithinAt problem111Indirect (1 / 30) (Set.Iic 120) 120 := by
    have h := (problem111_low_derivative (y := 120) (by norm_num)).hasDerivWithinAt
      (s := Set.Iic 120)
    have h' : (4 : ℝ) / 120 = 1 / 30 := by norm_num
    rw [h'] at h
    apply h.congr_of_mem ?_ (Set.self_mem_Iic)
    intro y hy
    exact ite_eq_left hy
  have hr : HasDerivWithinAt problem111Indirect (1 / 30) (Set.Ici 120) 120 := by
    have h := (problem111_high_derivative (y := 120) (by norm_num)).hasDerivWithinAt
      (s := Set.Ici 120)
    have h' : (5 : ℝ) / (120 + 30) = 1 / 30 := by norm_num
    rw [h'] at h
    apply h.congr_of_mem ?_ (Set.self_mem_Ici)
    intro y hy
    change 120 ≤ y at hy
    rcases hy.eq_or_lt with he | he
    · subst y
      norm_num [problem111Indirect]
    · exact ite_eq_right (not_le_of_gt he)
  have h := hl.union hr
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h
  exact h

/-- Problem 11.1: mechanical verification of Corollary 11.2 at every positive income, including
120. -/
theorem problem_11_1_envelope {y : ℝ} (hy : 0 < y) :
    HasDerivAt problem111Indirect (problem111Multiplier y) y := by
  rcases lt_trichotomy y 120 with h | rfl | h
  · have hn : ∀ᶠ t in 𝓝 y, t ≤ 120 :=
      (eventually_lt_nhds h).mono fun _ ht => ht.le
    rw [problem111Multiplier, ite_eq_left h.le]
    apply (problem111_low_derivative hy).congr_of_eventuallyEq
    exact hn.mono fun t ht => ite_eq_left ht
  · convert problem111_indirect_threshold using 1
    norm_num [problem111Multiplier]
  · have hn : ∀ᶠ t in 𝓝 y, ¬t ≤ 120 :=
      (eventually_gt_nhds h).mono fun _ ht => not_le_of_gt ht
    rw [problem111Multiplier, ite_eq_right (not_le_of_gt h)]
    apply (problem111_high_derivative (by linarith)).congr_of_eventuallyEq
    exact hn.mono fun t ht => ite_eq_right ht

/-- The actual Fréchet derivative has exactly the three printed marginal-utility coefficients. -/
theorem problem111_utility_derivative {x : Fin 3 → ℝ} (hx : x ∈ problem111Domain) :
    HasFDerivAt problem111Utility
      (dualityDotCLM ![1 / x 0, 3 / x 1, 1 / (x 2 + 10)]) x := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).log hx.2.1.ne'
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).log hx.2.2.ne'
  have h2 := ((hasFDerivAt_apply (𝕜 := ℝ) 2 x).add_const 10).log
    (ne_of_gt (by have := hx.1 2; linarith : 0 < x 2 + 10))
  convert (h0.add (h1.const_mul 3)).add h2 using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [dualityDotCLM_apply, dotProduct, Fin.sum_univ_succ]
    ring

/-- The proposed multiplier is positive and satisfies all marginal inequalities and consumed-
good equalities. -/
theorem problem111_multiplier_conditions {y : ℝ} (hy : 0 < y) :
    let x := problem111Bundle y
    let l := problem111Multiplier y
    0 < l ∧ 1 / x 0 = l ∧ 3 / x 1 = 2 * l ∧
      1 / (x 2 + 10) ≤ 3 * l ∧ (0 < x 2 → 1 / (x 2 + 10) = 3 * l) := by
  by_cases h : y ≤ 120
  · simp only [problem111Bundle, problem111Multiplier, ite_eq_left h]
    dsimp
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      ring
    · field_simp
      linarith
    · norm_num
  · have hy' : 0 < y + 30 := by linarith
    have hshift : (y - 120) / 15 + 10 = (y + 30) / 15 := by ring
    simp only [problem111Bundle, problem111Multiplier, ite_eq_right h]
    dsimp
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      ring
    · rw [hshift]
      apply le_of_eq
      field_simp
      ring
    · intro _
      rw [hshift]
      field_simp
      ring

end Kreps.ClassicDemandTheory
