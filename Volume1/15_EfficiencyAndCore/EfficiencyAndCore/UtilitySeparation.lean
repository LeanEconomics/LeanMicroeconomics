/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.LogSupport
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Supporting welfare weights

Selected proofs adapted from Chapter 8 ParetoSeparation, itself attributed to MWG
Chapter 16 at commit 1d3b13b. Chapter 8 source revision:
`5fcb2da8a5aa77fa9ddbe703e49a407ff5e3c55d`. Used for Problem 15.11, p. 385.
-/

namespace Kreps.EfficiencyAndCore.UtilitySeparation

variable {ι : Type*} [Fintype ι]

/-- **Section 16.E** (MWG, p. 559). The Pareto frontier `UP`: the points of `U` not weakly
dominated, with a strict improvement, by another point of `U`. -/
def paretoFrontier (U : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {v | v ∈ U ∧ ¬ ∃ v' ∈ U, (∀ i, v i ≤ v' i) ∧ ∃ i, v i < v' i}

/-- **Proposition 16.E.2** (MWG, p. 560), first part. If `u*` maximizes `λ·u` on `U` for some
`λ ≫ 0`, then `u* ∈ UP`. -/
theorem proposition_16_E_2_i {U : Set (ι → ℝ)} {lam us : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hus : us ∈ U) (hmax : ∀ v ∈ U, ∑ i, lam i * v i ≤ ∑ i, lam i * us i) :
    us ∈ paretoFrontier U := by
  refine ⟨hus, ?_⟩
  rintro ⟨v, hv, hle, i, hlt⟩
  have := Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (hlam k).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hlam i)⟩
  linarith [hmax v hv]

/-- A continuous linear functional on `ℝ^I` is a weighted sum of the coordinates. -/
theorem strongDual_apply_eq_sum [DecidableEq ι] (f : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  conv_lhs => rw [show v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) by
    funext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A feasible utility vector with no strict improvement for every household admits
nonnegative nonzero supporting weights. Adapted from MWG Proposition 16.E.2's proof. -/
theorem weak_frontier_support {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    (hdown : ∀ v ∈ U, ∀ w, w ≤ v → w ∈ U) {ub : ι → ℝ} (hub : ub ∈ U)
    (hweak : ¬∃ v ∈ U, ∀ i, ub i < v i) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      ∀ v ∈ U, ∑ i, lam i * v i ≤ ∑ i, lam i * ub i := by
  classical
  set O : Set (ι → ℝ) := {v | ∀ i, ub i < v i} with hO
  have hOopen : IsOpen O := by
    have : O = ⋂ i, {v : ι → ℝ | ub i < v i} := by ext v; simp [hO]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hOconv : Convex ℝ O := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx i; have h2 := hy i
    have : ub i = a * ub i + b * ub i := by rw [← add_mul, hab, one_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using h2
  have hdisj : Disjoint O U := by
    rw [Set.disjoint_left]
    intro v hvO hvU
    exact hweak ⟨v, hvU, hvO⟩
  obtain ⟨f, s, hfO, hfU⟩ := geometric_hahn_banach_open hOconv hOopen hU hdisj
  set lam : ι → ℝ := fun i => -f (Pi.single i 1) with hlam
  have hf : ∀ v, f v = -∑ i, lam i * v i := fun v => by
    rw [strongDual_apply_eq_sum]
    simp [hlam, Finset.sum_neg_distrib]
  -- `λ·v ≤ -s` on `U` and `λ·ū ≥ -s`
  have hU' : ∀ v ∈ U, ∑ i, lam i * v i ≤ -s := fun v hv => by
    have := hfU v hv
    rw [hf] at this
    linarith
  have hub' : -s ≤ ∑ i, lam i * ub i := by
    by_contra hlt
    push Not at hlt
    set S := ∑ i, |lam i| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    set ε := (-s - ∑ i, lam i * ub i) / (S + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hmem : (fun i => ub i + ε) ∈ O := fun i => by simp; linarith
    have h1 := hfO _ hmem
    rw [hf] at h1
    have h2 : ∑ i, lam i * (ub i + ε) ≤ ∑ i, lam i * ub i + ε * S := by
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := le_abs_self (lam i)
      nlinarith
    have h3 : ε * S < -s - ∑ i, lam i * ub i := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨lam, fun i => ?_, ?_, fun v hv => (hU' v hv).trans hub'⟩
  · by_contra hneg
    push Not at hneg
    have hmem := hdown ub hub (ub - (Pi.single i 1 : ι → ℝ)) (fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk])
    have := hU' _ hmem
    have hcalc : ∑ k, lam k * (ub - (Pi.single i 1 : ι → ℝ)) k = ∑ k, lam k * ub k - lam i := by
      simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hcalc] at this
    linarith
  · intro h0
    have := hfU ub hub
    have h2 := hfO (fun i => ub i + 1) (fun i => by simp)
    rw [hf] at this h2
    simp [h0] at this h2
    linarith

/-- **Proposition 16.E.2** (MWG, p. 560), supporting weights for every Pareto frontier point. -/
theorem proposition_16_E_2_ii [Nonempty ι] {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    (hdown : ∀ v ∈ U, ∀ w, w ≤ v → w ∈ U) {ub : ι → ℝ} (hub : ub ∈ paretoFrontier U) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      ∀ v ∈ U, ∑ i, lam i * v i ≤ ∑ i, lam i * ub i := by
  apply weak_frontier_support hU hdown hub.1
  rintro ⟨v, hv, hstrict⟩
  exact hub.2 ⟨v, hv, fun i => (hstrict i).le, Classical.arbitrary ι, hstrict _⟩

end Kreps.EfficiencyAndCore.UtilitySeparation
