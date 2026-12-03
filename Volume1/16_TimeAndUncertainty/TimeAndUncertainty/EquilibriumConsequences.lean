/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.Viability

/-!
# Equilibrium under complete markets

Kreps I, Proposition 16.9(b) and Lemma 16.10, pp. 408–411.
The state-price vector is obtained from equilibrium; the single budget is then derived
from the dimension of attainable transfers.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N S K H : Type*} [Fintype N] [Fintype S] [Fintype K] [Fintype H]

/-- The value of a full contingent commodity bundle. -/
def contingentValue (p x : N → K → ℝ) : ℝ := ∑ n, p n ⬝ᵥ x n

variable (u : H → (N → K → ℝ) → ℝ) (e : H → N → K → ℝ)
    (p : N → K → ℝ) (x : H → N → K → ℝ)

/-- Pure-exchange Walrasian equilibrium for the all-markets-at-once commodity space. -/
structure WalrasianExchange : Prop where
  price_nonnegative : ∀ n k, 0 ≤ p n k
  consumption_nonnegative : ∀ h, NonnegativeBundle (x h)
  budget : ∀ h, contingentValue p (x h) ≤ contingentValue p (e h)
  optimal : ∀ h z, NonnegativeBundle z →
    contingentValue p z ≤ contingentValue p (e h) → u h z ≤ u h (x h)
  clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

open Module

variable {N S K H : Type*} [Fintype N] [Fintype S] [Fintype K] [Fintype H]

/-- Combining state prices and spot prices gives the value of all net trades. -/
theorem contingentValue_sub (π : N → ℝ) (r x e : N → K → ℝ) :
    contingentValue (fun n k => π n * r n k) x -
      contingentValue (fun n k => π n * r n k) e =
      π ⬝ᵥ (fun n => r n ⬝ᵥ (x n - e n)) := by
  simp only [contingentValue, dotProduct, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- **Proposition 16.9(b):** every complete-markets EPPPE is a Walrasian allocation
at prices `p(n,k)=π(n)r(n,k)`. No state-price vector is assumed as extra economic data. -/
theorem proposition_16_9b [Nonempty N] {A : Securities N S}
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ}
    {r : N → K → ℝ} {y : H → N → S → ℝ}
    (he : EPPPE A u e r x y) (hi : ∀ n, ∃ h, ContingencyInsatiable (u h) n)
    (hd : finrank ℝ (transferSpace A) = Fintype.card N - 1) :
    ∃ π ∈ PricingVectors (transferSpace A),
      WalrasianExchange u e (fun n k => π n * r n k) x := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (epppe_noArbitrage he hi)
  refine ⟨π, hπ, fun n k => mul_nonneg (hπ.1 n).le (he.spot_nonnegative n k),
    fun h => (he.feasible h).2.1, fun h => ?_, fun h z hz hb => ?_, he.goods_clearing⟩
  · have hb := ((feasiblePlan_iff_consolidated hπ hd r (e h) (x h)).mp
      ⟨y h, he.feasible h⟩).2
    rw [← contingentValue_sub] at hb
    linarith
  · have hv : π ⬝ᵥ (fun n => r n ⬝ᵥ (z n - e h n)) ≤ 0 := by
      rw [← contingentValue_sub]
      linarith
    obtain ⟨v, hfeas⟩ := (feasiblePlan_iff_consolidated hπ hd r (e h) z).mpr ⟨hz, hv⟩
    exact he.optimal h z v hfeas

/-- **Lemma 16.10**, exactly in the source's form with an unspecified negative root
payment: viability and attainability of each unit claim characterize dimension `N−1`. -/
theorem lemma_16_10 [DecidableEq N] {A : Securities N S} (hv : Viable A) (root : N) :
    finrank ℝ (transferSpace A) = Fintype.card N - 1 ↔
      ∀ n, n ≠ root → ∃ a : ℝ, a < 0 ∧
        Pi.single root a + Pi.single n 1 ∈ transferSpace A := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  constructor
  · intro hd n hn
    refine ⟨-(π n / π root), neg_neg_of_pos (div_pos (hπ.1 n) (hπ.1 root)), ?_⟩
    have he : Pi.single root (-(π n / π root)) + Pi.single n (1 : ℝ) =
        arrowTransfer π root n := by
      funext j
      simp only [arrowTransfer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs <;> ring
    rw [he]
    exact lemma_16_10_necessary hπ hd root n
  · intro hclaims
    apply lemma_16_10_sufficient hπ root
    intro n hn
    obtain ⟨a, _, ha⟩ := hclaims n hn
    have he := hπ.2 _ ha
    simp only [dotProduct_add, dotProduct_single] at he
    have heq : a = -(π n / π root) := by
      apply (eq_neg_iff_add_eq_zero).mpr
      apply (mul_left_cancel₀ (hπ.1 root).ne')
      rw [mul_add, mul_zero, mul_div_cancel₀ _ (hπ.1 root).ne']
      simpa only [mul_one] using he
    have he : Pi.single root a + Pi.single n (1 : ℝ) = arrowTransfer π root n := by
      rw [heq]
      funext j
      simp only [arrowTransfer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs <;> ring
    rwa [he] at ha

omit [Fintype N] [Fintype K] in
/-- §16.5: normalizing wheat spot prices recovers the original contingent prices. -/
theorem wheat_price_normalization (p : N → K → ℝ) (wheat : K)
    (hp : ∀ n, 0 < p n wheat) :
    (∀ n, p n wheat / p n wheat = 1) ∧
      ∀ n k, p n wheat * (p n k / p n wheat) = p n k :=
  ⟨fun n => div_self (hp n).ne', fun n _ => mul_div_cancel₀ _ (hp n).ne'⟩

end Kreps.TimeAndUncertainty
