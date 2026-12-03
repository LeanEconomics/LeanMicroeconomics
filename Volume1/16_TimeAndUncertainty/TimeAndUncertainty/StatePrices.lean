/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FinancialMarkets

/-!
# No arbitrage and strictly positive state prices

Kreps I, Proposition 16.8(b), pp. 406–407. The proof separates the entire transfer
subspace from the compact simplex, so the resulting vector is strictly positive.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*} [Fintype N]

/-- The nonnegative unit simplex used in the no-arbitrage separation argument. -/
def unitSimplex : Set (N → ℝ) := {x | (∀ n, 0 ≤ x n) ∧ ∑ n, x n = 1}

/-- The simplex is convex. -/
theorem unitSimplex_convex : Convex ℝ (unitSimplex (N := N)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun n => add_nonneg (mul_nonneg ha (hx.1 n)) (mul_nonneg hb (hy.1 n)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- The simplex is compact in the ordinary finite-dimensional topology. -/
theorem unitSimplex_compact : IsCompact (unitSimplex (N := N)) := by
  have hc : IsClosed (unitSimplex (N := N)) := by
    have h1 : IsClosed {x : N → ℝ | ∀ n, 0 ≤ x n} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun n => isClosed_le continuous_const (continuous_apply n)
    exact h1.inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun n _ => continuous_apply n)
        continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : N → ℝ) 1)) hc
  intro x hx
  refine ⟨hx.1, fun n => ?_⟩
  have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hx.1 i) (Finset.mem_univ n)
  simpa [hx.2] using this

/-- The coordinate unit vectors belong to the simplex. -/
theorem single_mem_unitSimplex [DecidableEq N] (n : N) : Pi.single n (1 : ℝ) ∈ unitSimplex := by
  classical
  refine ⟨fun m => ?_, by simp⟩
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- A real linear functional on a finite coordinate space is a dot product. -/
theorem linear_eq_dot [DecidableEq N] (f : (N → ℝ) →ₗ[ℝ] ℝ) (x : N → ℝ) :
    f x = (fun n => f (Pi.single n 1)) ⬝ᵥ x := by
  classical
  have he : x = ∑ n, x n • Pi.single n (1 : ℝ) := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

/-- **Proposition 16.8(b), separation direction:** absence of arbitrage produces
strictly positive state prices, for every finite transfer subspace. -/
theorem pricing_exists_of_noArbitrage (M : Submodule ℝ (N → ℝ)) (h : NoArbitrage M) :
    (PricingVectors M).Nonempty := by
  classical
  have hd : Disjoint (M : Set (N → ℝ)) unitSimplex := by
    rw [Set.disjoint_left]
    intro x hx hs
    have he := h x hx hs.1
    have := hs.2
    simp [he] at this
  obtain ⟨f, a, b, hM, hab, hs⟩ := geometric_hahn_banach_closed_compact M.convex
    M.closed_of_finiteDimensional unitSimplex_convex unitSimplex_compact hd
  have ha : 0 < a := by simpa using hM 0 M.zero_mem
  have hf : ∀ x ∈ M, f x = 0 := by
    intro x hx
    by_contra hn
    have he : f (((a + 1) / f x) • x) = a + 1 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
    have hb := hM (((a + 1) / f x) • x) (M.smul_mem _ hx)
    linarith
  refine ⟨fun n => f (Pi.single n 1), fun n => ?_, fun x hx => ?_⟩
  · exact ha.trans (hab.trans (hs _ (single_mem_unitSimplex n)))
  · exact (linear_eq_dot f.toLinearMap x).symm.trans (hf x hx)

/-- **Proposition 16.8(b), financial equivalence:** no arbitrage if and only if
there is a strictly positive functional that annihilates all attainable transfers. -/
theorem proposition_16_8b_noArbitrage (M : Submodule ℝ (N → ℝ)) :
    NoArbitrage M ↔ (PricingVectors M).Nonempty :=
  ⟨pricing_exists_of_noArbitrage M, fun ⟨_, hπ⟩ => noArbitrage_of_pricing hπ⟩

end Kreps.TimeAndUncertainty
