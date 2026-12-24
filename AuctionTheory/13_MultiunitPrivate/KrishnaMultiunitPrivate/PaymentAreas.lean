/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.SealedBidAuctions
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Payments as areas

Krishna, *Auction Theory*, pp. 176, 179 and 181, and Figure 12.3.

* `claim_12_discriminatory_area`: the payment in a discriminatory auction for `n` units is the area
  under the own demand function up to `n` units, `∫_0^∞ min(n, d^i(p)) dp`.
* `claim_12_vickrey_area`: the payment in a Vickrey auction for `n` units is the area under the
  (inverse) residual supply function up to `n` units, `∫_0^∞ max(n - s^{-i}(p), 0) dp`.
* `claim_12_uniform_area`: the payment in a uniform-price auction is the area of the rectangle with
  the sides `n` and `p`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} {K : ℕ}

theorem integral_unit_step {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun p : ℝ => (Set.Iic y).indicator (fun _ => (1 : ℝ)) p) (Set.Ioi 0) ∧
      ∫ p in Set.Ioi (0 : ℝ), (Set.Iic y).indicator (fun _ => (1 : ℝ)) p = y := by
  have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic y) = ENNReal.ofReal y := by
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
      Real.volume_Ioc, sub_zero]
  constructor
  · refine (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_const ?_)
    rw [h1]; exact ENNReal.ofReal_ne_top
  · rw [integral_indicator_const _ measurableSet_Iic, measureReal_def, h1,
      ENNReal.toReal_ofReal hy, smul_eq_mul, mul_one]

/-- The area under the step function with the steps `y`, up to `n` units. -/
theorem integral_steps {y : Fin K → ℝ} (hy : ∀ k, 0 ≤ y k) {n : ℕ} {g : ℝ → ℝ}
    (hg : ∀ p, g p = ((Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ p ≤ y k).card : ℝ)) :
    ∫ p in Set.Ioi (0 : ℝ), g p = totalValue y n := by
  have h1 : ∀ p, g p = ∑ k ∈ Finset.univ.filter fun k : Fin K => (k : ℕ) < n,
      (Set.Iic (y k)).indicator (fun _ => (1 : ℝ)) p := fun p => by
    rw [hg, ← Finset.filter_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : p ≤ y k
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h)]; simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Iic.1 h'))]; simp only [h, ↓reduceIte]
  simp only [h1]
  rw [integral_finsetSum _ fun k _ => (integral_unit_step (hy k)).1, totalValue_eq_sum_filter]
  exact Finset.sum_congr rfl fun k _ => (integral_unit_step (hy k)).2

/-- The number of the first `n` units below a threshold `m`. -/
theorem card_initial {n m : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ (k : ℕ) < m).card = min n m := by
  have h : (Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ (k : ℕ) < m) =
      Finset.univ.filter fun k : Fin K => (k : ℕ) < min n m := by
    ext k; simp
  rw [h, Fin.card_filter_val_lt]
  omega

/-- **p. 176** (Krishna): in the discriminatory auction a bidder pays the area under his own demand
function up to the number `n` of units that he wins. -/
theorem claim_12_discriminatory_area {b : ι → Fin K → ℝ} {i : ι} (hb : Antitone (b i))
    (h0 : ∀ k, 0 ≤ b i k) {n : ℕ} (hn : n ≤ K) :
    (discriminatory ι K).pay b i n =
      ∫ p in Set.Ioi (0 : ℝ), ((min n (demand (b i) p) : ℕ) : ℝ) := by
  refine (integral_steps h0 fun p => ?_).symm
  rw [← card_initial hn]
  simp only [lt_demand_iff hb]

variable [Fintype ι]

/-- **p. 177**, Figure 12.3 (Krishna): in the uniform-price auction a bidder pays the area of the
rectangle with the sides `n` and the highest losing bid. -/
theorem claim_12_uniform_area {b : ι → Fin K → ℝ} (h0 : 0 ≤ clearingPrice b) (i : ι) (n : ℕ) :
    (uniformPrice ι K).pay b i n = ∫ _p in Set.Ioc 0 (clearingPrice b), (n : ℝ) := by
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h0,
    smul_eq_mul, mul_comm]
  rfl

variable [DecidableEq ι] [Nontrivial ι]

/-- **pp. 179 and 181** (Krishna): in the Vickrey auction, and so in the Ausubel auction, a bidder
pays the area under the residual supply function facing him, up to the number `n` of units that he
wins. -/
theorem claim_12_vickrey_area {b : ι → Fin K → ℝ} (h0 : ∀ j k, 0 ≤ b j k) (i : ι) {n : ℕ}
    (hn : n ≤ K) : (vickrey ι K).pay b i n =
      ∫ p in Set.Ioi (0 : ℝ), ((n - residualSupply b i p : ℕ) : ℝ) := by
  refine (integral_steps (fun k => competing_nonneg h0 i _) fun p => ?_).symm
  have h1 : (Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ p ≤ competing b i (Fin.rev k)) =
      (Finset.univ.filter fun k : Fin K => (k : ℕ) < n) \
        Finset.univ.filter fun k : Fin K => (k : ℕ) < n ∧ (k : ℕ) < residualSupply b i p := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_and, not_lt,
      ← not_lt (a := competing b i (Fin.rev k)), ← lt_residualSupply_iff b i k p]
    tauto
  rw [h1, Finset.card_sdiff_of_subset fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k,
    (Finset.mem_filter.1 hk).2.1⟩, card_initial hn, Fin.card_filter_val_lt]
  congr 1
  omega

end Krishna.MultiunitPrivate
