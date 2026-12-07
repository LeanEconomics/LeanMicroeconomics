/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProfitExistence

/-!
# The upper identified technology and recession

Kreps, p. 210. The finite-data upper identified set has closed convex disposal
geometry but fails recession for at least two goods. The one-good exception is explicit.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand

/-- The recession property forces every feasible unbounded ray to point weakly downward. -/
theorem recession_nonpositive_ray {k : ℕ} {Z : Set (Fin k → ℝ)}
    (hrec : RecessionProperty Z) (z v : Fin k → ℝ)
    (hv : ∀ t : ℝ, 0 ≤ t → z + t • v ∈ Z) : v ≤ 0 := by
  apply nonpos_of_positive_tests
  intro p hp
  by_contra hn
  have hpos : 0 < p ⬝ᵥ v := lt_of_not_ge hn
  obtain ⟨M, hM⟩ := finitePositiveProfit_of_recession hrec p hp
  let t := (|M - p ⬝ᵥ z| + 1) / (p ⬝ᵥ v)
  have ht : 0 ≤ t := le_of_lt (div_pos (by positivity) hpos)
  have hbound := hM ⟨z + t • v, hv t ht, rfl⟩
  change p ⬝ᵥ (z + t • v) ≤ M at hbound
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hbound
  have he : t * (p ⬝ᵥ v) = |M - p ⬝ᵥ z| + 1 := div_mul_cancel₀ _ hpos.ne'
  rw [he] at hbound
  linarith [le_abs_self (M - p ⬝ᵥ z)]

/-- The upper identified technology is closed, convex and free-disposal at nonnegative prices. -/
theorem productionUpperSet_geometry {I : Type*} {k : ℕ}
    (p z : I → Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IsClosed (ProductionUpperSet p z) ∧ Convex ℝ (ProductionUpperSet p z) ∧
      FreeDisposal (ProductionUpperSet p z) := by
  refine ⟨?_, ?_, ?_⟩
  · have he : ProductionUpperSet p z = ⋂ i, {w | p i ⬝ᵥ w ≤ p i ⬝ᵥ z i} := by
      ext w; simp [ProductionUpperSet]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · intro x hx y hy a b ha hb hab i
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc a * (p i ⬝ᵥ x) + b * (p i ⬝ᵥ y) ≤
        a * (p i ⬝ᵥ z i) + b * (p i ⬝ᵥ z i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
            (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = p i ⬝ᵥ z i := by rw [← add_mul, hab, one_mul]
  · intro x hx y hy i
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (hp i j)).trans
      (hx i)

/-- Page 210: finite strictly positive-price data leave an escaping ray when there are at least
two goods. -/
theorem productionUpperSet_not_recession {I : Type*} [Finite I] {k : ℕ}
    (p z : I → Fin (k + 2) → ℝ) (hp : ∀ i, StrictlyPositive (p i))
    (hne : (ProductionUpperSet p z).Nonempty) : ¬RecessionProperty (ProductionUpperSet p z) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let M := ∑ i, |p i 0 / p i 1|
  let v : Fin (k + 2) → ℝ := Pi.single 0 1 - M • Pi.single 1 1
  have hdir : ∀ i, p i ⬝ᵥ v ≤ 0 := by
    intro i
    have hb : |p i 0 / p i 1| ≤ M :=
      Finset.single_le_sum (fun j _ => abs_nonneg (p j 0 / p j 1)) (Finset.mem_univ i)
    have hr : p i 0 / p i 1 ≤ M := (le_abs_self _).trans hb
    have hm := (div_le_iff₀ (hp i 1)).mp hr
    simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    linarith
  obtain ⟨x, hx⟩ := hne
  intro hrec
  have hv := recession_nonpositive_ray hrec x v (by
    intro t ht i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hdir i))).trans
      (hx i))
  have hzero := hv 0
  norm_num [v, Pi.single_apply] at hzero

/-- The page 210 failure requires dimension at least two: this one-good identified set has
recession. -/
theorem one_good_upperSet_recession :
    RecessionProperty (ProductionUpperSet (fun _ : Unit => (fun _ : Fin 1 => (1 : ℝ)))
      (fun _ => 0)) := by
  apply recession_of_finitePositiveProfit
  intro p hp
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hz ()
  simp only [dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply] at h ⊢
  exact mul_nonpos_of_nonneg_of_nonpos (hp 0).le h

end Kreps.CompetitiveFirms
