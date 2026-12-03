/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.NonsmoothUtility

/-!
# Opposite uncompensated cross-price signs

Kreps I, §11.6, p. 283 notes that Marshallian cross effects may have opposite
signs. The constructed witness is `u(x) = -exp(-x₁) + x₂`, a smooth locally
nonsatiated utility on the entire nonnegative orthant. The exact unique demand
formula is proved by a global exponential supporting inequality. Its quantities
stay positive near prices `(1,exp 2)` and income `2+exp 2`, so this formula is
actual demand on a full parameter neighborhood. The two uncompensated cross
derivatives there are `exp(-2)` and `-exp(-2)`. This utility is a constructed
witness of the discussion, not a literal utility printed in Kreps.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- A smooth quasilinear utility giving opposite uncompensated cross-price effects. -/
noncomputable def asymmetricUtility (x : Fin 2 → ℝ) : ℝ := -Real.exp (-x 0) + x 1

/-- The negative exponential lies below its tangent. -/
theorem negativeExp_support (a b : ℝ) :
    -Real.exp (-b) + Real.exp (-a) ≤ Real.exp (-a) * (b - a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b))
    (Real.exp_pos (-a)).le
  rw [← Real.exp_add] at h
  have he : -a + (a - b) = -b := by ring
  rw [he] at h
  nlinarith

/-- The negative exponential lies strictly below its tangent away from contact. -/
theorem negativeExp_support_strict {a b : ℝ} (hab : b ≠ a) :
    -Real.exp (-b) + Real.exp (-a) < Real.exp (-a) * (b - a) := by
  have h := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (show a - b ≠ 0 by exact sub_ne_zero.mpr (Ne.symm hab)))
    (Real.exp_pos (-a))
  rw [← Real.exp_add] at h
  have he : -a + (a - b) = -b := by ring
  rw [he] at h
  nlinarith

/-- Budget exhaustion and the exponential marginal ratio characterize the unique global optimum. -/
theorem asymmetricUtility_demand {p x : Fin 2 → ℝ} {y : ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant 2) (hb : p ⬝ᵥ x = y)
    (hf : Real.exp (-x 0) = p 0 / p 1) :
    walrasianDemand asymmetricUtility p y = {x} := by
  have hbudget (z : Fin 2 → ℝ) (hz : z ∈ budgetSet p y) :
      (p 0 / p 1) * (z 0 - x 0) + z 1 - x 1 ≤ 0 := by
    have h := hz.2
    rw [← hb] at h
    simp only [dotProduct, Fin.sum_univ_two] at h
    have hdiv := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hp 1).le
    convert hdiv using 1
    field_simp [(hp 1).ne']
    ring
  have hbest (z : Fin 2 → ℝ) (hz : z ∈ budgetSet p y) :
      asymmetricUtility z ≤ asymmetricUtility x := by
    have hs := negativeExp_support (x 0) (z 0)
    rw [hf] at hs
    have hb' := hbudget z hz
    unfold asymmetricUtility
    linarith
  ext z
  constructor
  · intro hm
    have he : z 0 = x 0 := by
      by_contra hn
      have hs := negativeExp_support_strict hn
      rw [hf] at hs
      have hb' := hbudget z hm.1
      have hh := hm.2 x ⟨hx, hb.le⟩
      unfold asymmetricUtility at hh
      linarith
    have he1 : z 1 = x 1 := by
      have hh := hm.2 x ⟨hx, hb.le⟩
      have hb' := hbudget z hm.1
      rw [he] at hb'
      unfold asymmetricUtility at hh
      rw [he] at hh
      linarith
    apply Set.mem_singleton_iff.mpr
    funext i
    fin_cases i
    · exact he
    · exact he1
  · rintro rfl
    exact ⟨⟨hx, hb.le⟩, hbest⟩

/-- The interior demand formula of the exponential quasilinear utility. -/
noncomputable def asymmetricDemand (p : Fin 2 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  ![Real.log (p 1 / p 0), (y - p 0 * Real.log (p 1 / p 0)) / p 1]

/-- Where its coordinates are nonnegative, the formula is the complete actual demand
correspondence. -/
theorem asymmetricDemand_optimal {p : Fin 2 → ℝ} {y : ℝ} (hp : StrictlyPositive p)
    (hx : asymmetricDemand p y ∈ nonnegOrthant 2) :
    walrasianDemand asymmetricUtility p y = {asymmetricDemand p y} := by
  apply asymmetricUtility_demand hp hx
  · simp only [asymmetricDemand, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(hp 1).ne']
    ring
  · simp only [asymmetricDemand, Matrix.cons_val_zero, Real.exp_neg]
    rw [Real.exp_log (div_pos (hp 1) (hp 0)), inv_div]

/-- At the selected price-income point, both demanded quantities are strictly positive. -/
theorem asymmetricDemand_base :
    asymmetricDemand ![1, Real.exp 2] (2 + Real.exp 2) = ![2, 1] := by
  ext i
  fin_cases i <;> simp [asymmetricDemand, Real.exp_ne_zero]

/-- The counterexample utility is smooth on the entire commodity space. -/
theorem asymmetricUtility_smooth : ContDiff ℝ ⊤ asymmetricUtility := by
  unfold asymmetricUtility
  fun_prop

/-- Increasing the second good slightly establishes local nonsatiation everywhere in the
orthant. -/
theorem asymmetricUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref asymmetricUtility) := by
  intro x hx ε hε
  refine ⟨![x 0, x 1 + ε], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx 0
    · exact add_nonneg (hx 1) hε.le
  · unfold euclidDist
    rw [Real.sqrt_le_iff]
    refine ⟨hε.le, ?_⟩
    simp [Fin.sum_univ_two]
  · change asymmetricUtility x ≤ asymmetricUtility ![x 0, x 1 + ε] ∧
      ¬ asymmetricUtility ![x 0, x 1 + ε] ≤ asymmetricUtility x
    dsimp [asymmetricUtility]
    constructor <;> linarith

/-- The interior demand formula is continuous at the selected positive price-income point. -/
theorem asymmetricDemand_continuous :
    ContinuousAt (fun q : (Fin 2 → ℝ) × ℝ => asymmetricDemand q.1 q.2)
      (![1, Real.exp 2], 2 + Real.exp 2) := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun q : (Fin 2 → ℝ) × ℝ => Real.log (q.1 1 / q.1 0)) _
    fun_prop (disch := norm_num [Real.exp_ne_zero])
  · change ContinuousAt (fun q : (Fin 2 → ℝ) × ℝ =>
      (q.2 - q.1 0 * Real.log (q.1 1 / q.1 0)) / q.1 1) _
    fun_prop (disch := norm_num [Real.exp_ne_zero])

/-- The formula is actual unique demand throughout a full price-income neighborhood. -/
theorem asymmetricDemand_local_optimal :
    ∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      walrasianDemand asymmetricUtility q.1 q.2 = {asymmetricDemand q.1 q.2} := by
  have hp : StrictlyPositive (![1, Real.exp 2] : Fin 2 → ℝ) := by
    intro i; fin_cases i <;> simp [Real.exp_pos]
  have hpn : ∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      StrictlyPositive q.1 := positive_near continuousAt_fst hp
  have hx : ∀ i, ∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      0 < asymmetricDemand q.1 q.2 i := by
    intro i
    apply ((continuous_apply i).continuousAt.comp asymmetricDemand_continuous).eventually
    apply eventually_gt_nhds
    change 0 < asymmetricDemand ![1, Real.exp 2] (2 + Real.exp 2) i
    rw [asymmetricDemand_base]
    fin_cases i <;> norm_num
  filter_upwards [hpn, eventually_all.mpr hx] with q hq hqx
  exact asymmetricDemand_optimal hq (fun i => (hqx i).le)

/-- The first good has a positive response to the second price. -/
theorem asymmetric_price_one :
    HasDerivAt (fun t => asymmetricDemand ![1, t] (2 + Real.exp 2) 0)
      (Real.exp 2)⁻¹ (Real.exp 2) := by
  simpa [asymmetricDemand] using Real.hasDerivAt_log (Real.exp_ne_zero 2)

/-- The second good has a negative response to the first price. -/
theorem asymmetric_price_zero :
    HasDerivAt (fun t => asymmetricDemand ![t, Real.exp 2] (2 + Real.exp 2) 1)
      (-(Real.exp 2)⁻¹) 1 := by
  have hl : HasDerivAt (fun t : ℝ => Real.log (Real.exp 2 / t)) (-1) 1 := by
    have hd := (hasDerivAt_const (1 : ℝ) (Real.exp 2)).div
      (hasDerivAt_id (1 : ℝ)) (by norm_num)
    have hh := hd.log (by simp)
    simpa [Pi.div_apply, id_eq, Real.exp_ne_zero] using hh
  have hm := (hasDerivAt_id (1 : ℝ)).mul hl
  have hd := ((hasDerivAt_const (1 : ℝ) (2 + Real.exp 2)).sub hm).div_const (Real.exp 2)
  convert hd using 1
  · ext t; simp [asymmetricDemand]
  · norm_num [Real.log_exp, div_eq_mul_inv]

/-- Section 11.6: actual locally unique demand has opposite uncompensated cross-price signs. -/
theorem asymmetric_cross_effects :
    (∀ᶠ q : (Fin 2 → ℝ) × ℝ in 𝓝 (![1, Real.exp 2], 2 + Real.exp 2),
      walrasianDemand asymmetricUtility q.1 q.2 = {asymmetricDemand q.1 q.2}) ∧
    0 < deriv (fun t => asymmetricDemand ![1, t] (2 + Real.exp 2) 0) (Real.exp 2) ∧
      deriv (fun t => asymmetricDemand ![t, Real.exp 2] (2 + Real.exp 2) 1) 1 < 0 := by
  refine ⟨asymmetricDemand_local_optimal, ?_, ?_⟩
  · rw [asymmetric_price_one.deriv]
    positivity
  · rw [asymmetric_price_zero.deriv]
    exact neg_neg_of_pos (inv_pos.mpr (Real.exp_pos 2))

end Kreps.ClassicDemandTheory
