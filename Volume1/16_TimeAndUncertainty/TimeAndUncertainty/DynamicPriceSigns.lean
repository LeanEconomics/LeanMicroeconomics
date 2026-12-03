/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FuturesEquilibria

/-!
# Spot-price signs from primitive consumer optimality

Kreps I, Problem 16.1(b,c), p. 432. The local argument allows any fixed vector
of available wealth: negative prices finance an improvement in the same contingency,
and zero wheat prices make a wheat improvement free. It therefore applies with
financial transfers and firm income held fixed. The general-security EPPPE wrappers
derive nonnegative prices and strict wheat prices explicitly.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K : Type*} [Fintype K]

/-- A negative spot price can finance any same-contingency improvement by accepting
enough of that good, contradicting nondecreasing preferences and optimality. -/
theorem spot_price_nonnegative {u : (N → K → ℝ) → ℝ} {x r : N → K → ℝ}
    {W : N → ℝ} (hx : NonnegativeBundle x) (hb : ∀ n, r n ⬝ᵥ x n ≤ W n)
    (hm : MonotoneOn u {z | NonnegativeBundle z}) {n : N}
    (hi : ContingencyInsatiable u n)
    (ho : ∀ z, NonnegativeBundle z → (∀ m, r m ⬝ᵥ z m ≤ W m) → u z ≤ u x)
    (k : K) : 0 ≤ r n k := by
  classical
  by_contra hn
  have hp : r n k < 0 := lt_of_not_ge hn
  obtain ⟨z, hz, hs, hu⟩ := hi x hx
  let a := max 0 ((W n - r n ⬝ᵥ z n) / r n k)
  have ha : 0 ≤ a := le_max_left _ _
  let v : N → K → ℝ := fun m j => z m j + if m = n ∧ j = k then a else 0
  have hzv : z ≤ v := by
    intro m j
    dsimp [v]
    split_ifs <;> linarith
  have hv : NonnegativeBundle v := fun m j => (hz m j).trans (hzv m j)
  have hcost : r n k * a ≤ W n - r n ⬝ᵥ z n := by
    have hmul := mul_le_mul_of_nonpos_left
      (le_max_right 0 ((W n - r n ⬝ᵥ z n) / r n k)) hp.le
    simpa [a, mul_div_cancel₀ _ hp.ne] using hmul
  have hbudget : ∀ m, r m ⬝ᵥ v m ≤ W m := by
    intro m
    by_cases hmn : m = n
    · subst m
      have he : r n ⬝ᵥ v n = r n ⬝ᵥ z n + r n k * a := by
        simp [dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite]
      rw [he]
      linarith
    · have he : v m = x m := by
        funext j
        simp [v, hmn, hs m hmn]
      rw [he]
      exact hb m
  exact (not_lt_of_ge (ho v hv hbudget)) (hu.trans_le (hm hz hv hzv))

/-- At nonnegative prices, same-contingency wheat insatiability rules out a zero wheat price. -/
theorem spot_wheat_positive {u : (Option N → K → ℝ) → ℝ}
    {x r : Option N → K → ℝ} {W : Option N → ℝ} {w : K} {n : Option N}
    (hx : NonnegativeBundle x) (hb : ∀ m, r m ⬝ᵥ x m ≤ W m)
    (hp : 0 ≤ r n w) (hi : WheatInsatiable u w n)
    (ho : ∀ z, NonnegativeBundle z → (∀ m, r m ⬝ᵥ z m ≤ W m) → u z ≤ u x) :
    0 < r n w := by
  by_contra hn
  have hr : r n w = 0 := le_antisymm (le_of_not_gt hn) hp
  obtain ⟨z, hz, hs, hw, hu⟩ := hi x hx
  have hbudget : ∀ m, r m ⬝ᵥ z m ≤ W m := by
    intro m
    by_cases hm : m = n
    · subst m
      rw [dot_eq_of_zero_price hr hw]
      exact hb n
    · rw [hs m hm]
      exact hb m
  exact (not_lt_of_ge (ho z hz hbudget)) hu

variable {S H : Type*} [Fintype S] [Fintype H]
variable (A : Securities N S) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ) (x : H → N → K → ℝ)
    (y : H → N → S → ℝ)

/-- Definition 16.6 before imposing the spot-price sign restriction in Problem 16.1(b). -/
structure UnrestrictedEPPPE : Prop where
  feasible : ∀ h, FeasiblePlan A r (e h) (x h) (y h)
  optimal : ∀ h z v, FeasiblePlan A r (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  securities_clearing : ∀ n s, ∑ h, y h n s = 0

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

variable {N S K H : Type*} [Fintype N] [Fintype S] [Fintype K] [Fintype H]

/-- **Problem 16.1(b):** the omitted spot-price restriction follows from Assumption 16.1'. -/
theorem problem_16_1b {A : Securities N S} {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {r : N → K → ℝ} {y : H → N → S → ℝ}
    (he : UnrestrictedEPPPE A u e r x y) (hu : RegularConsumers u) : EPPPE A u e r x y := by
  refine ⟨?_, he.feasible, he.optimal, he.goods_clearing, he.securities_clearing⟩
  intro n k
  obtain ⟨h, hi⟩ := hu.2 n
  exact spot_price_nonnegative (he.feasible h).2.1 (he.feasible h).2.2 (hu.1 h).2.1 hi
    (fun z hz hb => he.optimal h z (y h) ⟨(he.feasible h).1, hz, hb⟩) k

/-- **Problem 16.1(c), arbitrary securities:** wheat is strictly positively priced at every
contingency under Assumption 16.1; the futures-price conclusion is in `FuturesEquilibria`. -/
theorem problem_16_1c {A : Securities (Option N) S} {w : K}
    {u : H → (Option N → K → ℝ) → ℝ} {e x : H → Option N → K → ℝ}
    {r : Option N → K → ℝ} {y : H → Option N → S → ℝ}
    (he : EPPPE A u e r x y) (hu : WheatRegularConsumers w u) (n : Option N) : 0 < r n w := by
  obtain ⟨h, hi⟩ := hu.2 n
  exact spot_wheat_positive (he.feasible h).2.1 (he.feasible h).2.2
    (he.spot_nonnegative n w) hi
    (fun z hz hb => he.optimal h z (y h) ⟨(he.feasible h).1, hz, hb⟩)

end Kreps.TimeAndUncertainty
