/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.DemandIncome
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Demand with a small twist in the expenditure shares: no short cycles

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 55, on Gale (1960) and Shafer (1977).
The functions of these papers are not given in the book; the family here is a different one.

With `N` goods, three of them called `a`, `b`, `c`, and `0 < ε < 1`, all goods have the expenditure
share `1 / N`, except that the share of `a` is raised, and that of `b` lowered, by
`ε / N * (p c / (m + p c))` (`shaferDemand`). For `ε = 0` this is Cobb-Douglas demand.

* `shaferDemand_isIncomeDemand`, `shaferDemand_contDiffOn`: the standing properties, smoothness.
* `shafer_cycle_constant`: if `32 ε N L < 1`, the prices in a cycle of `L` weak comparisons are all
  equal. Along a cycle the logarithms of the prices add up to zero, so that only the twist, of
  order `ε T min (1, T)` with `T` the total variation of the logarithms, works against the strict
  convexity of the exponential function, which gives at least `T min (1, T) / (32 N L)`.
-/

namespace CE.CitedResults

open CE.Foundations CE.RationalDemand CE.DemandProduction Relation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The direction of the twist: `1` at `a`, `-1` at `b`, `0` elsewhere. -/
def shaferSign (a b i : ι) : ℝ := (if i = a then 1 else 0) - if i = b then 1 else 0

/-- The demand function with twisted expenditure shares. -/
noncomputable def shaferDemand (ε : ℝ) (a b c : ι) (p : ι → ℝ) (m : ℝ) (i : ι) : ℝ :=
  m * (1 + ε * (p c / (m + p c)) * shaferSign a b i) / (Fintype.card ι * p i)

theorem shaferSign_sum (a b : ι) : ∑ i, shaferSign a b i = 0 := by
  simp [shaferSign, Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem shaferSign_abs (a b i : ι) : |shaferSign a b i| ≤ 1 := by
  unfold shaferSign
  split_ifs <;> norm_num

/-- The relative price `t / (1 + t)` lies between zero and one. -/
theorem shaferRatio_mem {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < t / (s + t) ∧ t / (s + t) < 1 :=
  ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

omit [Fintype ι] in
theorem shaferShare_bound {ε r : ℝ} (h0 : 0 ≤ ε) (hr0 : 0 < r) (hr1 : r < 1) (a b i : ι) :
    1 - ε ≤ 1 + ε * r * shaferSign a b i := by
  have h1 := abs_le.1 (shaferSign_abs a b i)
  have h2 : 0 ≤ ε * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hr1.le h0]

/-- The expenditure at prices `q` on the demand at prices `p`. -/
theorem shaferDemand_dot (ε : ℝ) (a b c : ι) (q p : ι → ℝ) (m : ℝ) :
    q ⬝ᵥ shaferDemand ε a b c p m =
      m / Fintype.card ι * ∑ i, (1 + ε * (p c / (m + p c)) * shaferSign a b i) * (q i / p i) := by
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shaferDemand]
  ring

/-- The shares add up to one. -/
theorem shaferShare_sum (t : ℝ) (a b : ι) :
    ∑ i, (1 + t * shaferSign a b i) = Fintype.card ι := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, shaferSign_sum]
  simp

/-- Demand is an infinitely often differentiable function of prices and income. -/
theorem shaferDemand_contDiffOn (ε : ℝ) (a b c : ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : (ι → ℝ) × ℝ => shaferDemand ε a b c y.1 y.2)
      (positivePriceIncome ι) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [contDiffOn_pi]
  intro i
  have hp : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun y : (ι → ℝ) × ℝ => y.1 j) (positivePriceIncome ι) :=
    fun j => ((contDiff_apply ℝ ℝ j).comp contDiff_fst).contDiffOn
  have hm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : (ι → ℝ) × ℝ => y.2) (positivePriceIncome ι) :=
    contDiff_snd.contDiffOn
  exact (hm.mul (contDiffOn_const.add ((contDiffOn_const.mul
    ((hp c).div (hm.add (hp c)) fun y hy => (add_pos hy.2 (hy.1 c)).ne')).mul
      contDiffOn_const))).div (contDiffOn_const.mul (hp i))
        fun y hy => mul_ne_zero hN (hy.1 i).ne'

/-- The standing properties of a demand function hold for `0 ≤ ε ≤ 1`. -/
theorem shaferDemand_isIncomeDemand {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a b c : ι) :
    IsIncomeDemand (shaferDemand ε a b c) where
  nonneg p m hp hm i := by
    obtain ⟨h2, h3⟩ := shaferRatio_mem (hp c) hm
    have h4 := shaferShare_bound h0 h2 h3 a b i
    have h5 := hp i
    exact div_nonneg (mul_nonneg hm.le (by linarith)) (by positivity)
  budget p m hp hm := by
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by
      have : Nonempty ι := ⟨a⟩
      exact_mod_cast Fintype.card_ne_zero
    rw [shaferDemand_dot]
    have h2 : ∀ i, p i / p i = 1 := fun i => div_self (hp i).ne'
    simp only [h2, mul_one, shaferShare_sum]
    exact div_mul_cancel₀ m hN
  homogeneous p m t hp hm ht := by
    funext i
    simp only [shaferDemand, Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, mul_div_mul_left _ _ ht.ne', mul_assoc t m, mul_left_comm _ t (p i),
      mul_div_mul_left _ _ ht.ne']
  continuousOn := (shaferDemand_contDiffOn ε a b c).continuousOn

/-! ### The estimates -/

/-- Strict convexity of the exponential function, uniformly on the line. -/
theorem shafer_exp_bound (t : ℝ) : 1 + t + t ^ 2 / (4 * (1 + |t|)) ≤ Real.exp t := by
  have ha := abs_nonneg t
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rcases le_or_gt (-2) t with h | h
  · have h1 : t ^ 2 / (4 * (1 + |t|)) ≤ t ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) (by linarith)
    have h2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 := Real.add_one_le_exp (t / 2)
    have h4 : (t / 2 + 1) ^ 2 ≤ Real.exp (t / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h3 2
    rw [h2]
    linarith [show (t / 2 + 1) ^ 2 = 1 + t + t ^ 2 / 4 by ring]
  · have h1 : t ^ 2 / (4 * (1 + |t|)) ≤ |t| / 4 := by
      rw [hsq, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : |t| = -t := abs_of_neg (by linarith)
    have h3 := Real.exp_pos t
    linarith

/-- The relative price `t / (1 + t)` is a Lipschitz function of the logarithm of `t`. -/
theorem shaferRatio_lipschitz {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |s / (1 + s) - t / (1 + t)| ≤ |Real.log s - Real.log t| := by
  have key : ∀ u v : ℝ, 0 < u → u ≤ v →
      0 ≤ v / (1 + v) - u / (1 + u) ∧
        v / (1 + v) - u / (1 + u) ≤ Real.log v - Real.log u := by
    intro u v hu huv
    have hv : 0 < v := hu.trans_le huv
    have h1 : v / (1 + v) - u / (1 + u) = (v - u) / ((1 + v) * (1 + u)) := by
      field_simp
      ring
    have h2 := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h2
    have h3 : (v - u) / ((1 + v) * (1 + u)) ≤ (v - u) / v :=
      div_le_div_of_nonneg_left (by linarith) hv (by nlinarith)
    have h4 : (v - u) / v = 1 - u / v := by rw [sub_div, div_self hv.ne']
    rw [h1]
    exact ⟨div_nonneg (by linarith) (by positivity), by linarith⟩
  rcases le_total s t with h | h
  · obtain ⟨h1, h2⟩ := key s t hs h
    rw [abs_sub_comm, abs_sub_comm (Real.log s), abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · obtain ⟨h1, h2⟩ := key t s ht h
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2

/-- A lower bound for a sum of `K` convex terms by the sum `T` of the arguments:
`∑ t² / (1 + t) ≥ T min (1, T) / (4 K)`. -/
theorem shafer_sum_bound {A : Type*} (s : Finset A) (g : A → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) {K : ℝ}
    (hK : (s.card : ℝ) ≤ K) (hK1 : 1 ≤ K) :
    (∑ i ∈ s, g i) * min 1 (∑ i ∈ s, g i) / (4 * K) ≤ ∑ i ∈ s, g i ^ 2 / (1 + g i) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i ∈ s, g i := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg hg
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 T := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ le_min zero_le_one hT0
  have hr1 : r ≤ 1 := hr ▸ min_le_left _ _
  have hrT : r ≤ T := hr ▸ min_le_right _ _
  have hK0 : 0 < K := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = r / (2 * K) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ by positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    linarith
  have h1 : ∀ i ∈ s, l * g i - l ^ 2 ≤ g i ^ 2 / (1 + g i) := by
    intro i hi
    have h2 := hg i hi
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (g i - l * (1 + g i)), mul_nonneg hl0 h2, mul_nonneg h2 h2,
      mul_nonneg (mul_nonneg hl0 h2) (sub_nonneg.2 hl1),
      mul_nonneg (mul_nonneg hl0 (mul_nonneg h2 h2)) (sub_nonneg.2 hl1)]
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hT] at h2
  rw [← hT, ← hr]
  refine le_trans ?_ h2
  have h3 : (s.card : ℝ) * l ^ 2 ≤ K * l ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg l)
  have h4 : l * T - K * l ^ 2 = (2 * T * r - r * r) / (4 * K) := by
    rw [hl]
    field_simp
    ring
  have h5 : T * r / (4 * K) ≤ (2 * T * r - r * r) / (4 * K) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- One comparison `q ⬝ᵥ x p ≤ 1`, in logarithms of the prices. -/
theorem shafer_step {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) (a b c : ι) {q p : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i) (h : q ⬝ᵥ shaferDemand ε a b c p 1 ≤ 1) :
    ∑ i, (Real.log (q i) - Real.log (p i)) +
      ε * (p c / (1 + p c)) * ∑ i, shaferSign a b i * (Real.log (q i) - Real.log (p i)) +
      1 / 8 * ∑ i, |Real.log (q i) - Real.log (p i)| ^ 2 /
        (1 + |Real.log (q i) - Real.log (p i)|) ≤ 0 := by
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  rw [shaferDemand_dot, div_mul_eq_mul_div, one_mul, div_le_one hN,
    ← shaferShare_sum (ε * (p c / (1 + p c))) a b] at h
  obtain ⟨h2, h3⟩ := shaferRatio_mem (hp c) one_pos
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    ((Finset.sum_sub_distrib (s := Finset.univ) _ _).trans_le (sub_nonpos.2 h))
  have h4 := shaferShare_bound h0 h2 h3 a b i
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log (q i) - Real.log (p i) := ⟨_, rfl⟩
  have h5 : q i / p i = Real.exp u := by
    rw [hu, Real.exp_sub, Real.exp_log (hq i), Real.exp_log (hp i)]
  have h6 := shafer_exp_bound u
  rw [h5, ← hu, sq_abs]
  have h7 : u ^ 2 / (4 * (1 + |u|)) = 1 / 4 * (u ^ 2 / (1 + |u|)) := by
    rw [mul_comm (4 : ℝ), ← div_div]
    ring
  rw [h7] at h6
  have h8 : 0 ≤ u ^ 2 / (1 + |u|) := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + ε * (p c / (1 + p c)) * shaferSign a b i := ⟨_, rfl⟩
  have h9 : ε * (p c / (1 + p c)) * (shaferSign a b i * u) = (w - 1) * u := by rw [hw]; ring
  rw [← hw] at h4 ⊢
  rw [h9]
  have h10 : (1 : ℝ) / 2 ≤ w := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ w), mul_le_mul_of_nonneg_right h10 h8]

/-- **No short cycles.** If `32 ε N L < 1` and each of the `L` demands of a closed sequence of
prices is affordable at the preceding prices, then all the prices are equal. -/
theorem shafer_cycle_constant {ε : ℝ} (h0 : 0 ≤ ε) {L : ℕ} (hL : 1 ≤ L) {a b c : ι}
    (hε : 32 * ε * (Fintype.card ι * L) < 1) {q : ℕ → ι → ℝ} (hq : ∀ n i, 0 < q n i)
    (hc : q L = q 0) (h : ∀ n < L, q n ⬝ᵥ shaferDemand ε a b c (q (n + 1)) 1 ≤ 1) :
    ∀ n ≤ L, q n = q 0 := by
  have hN : (1 : ℝ) ≤ Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hNL : (1 : ℝ) ≤ Fintype.card ι * L := one_le_mul_of_one_le_of_one_le hN hL'
  have hε2 : ε ≤ 1 / 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ι → ℝ, D = fun n i => Real.log (q n i) - Real.log (q (n + 1) i) :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun n => q n c / (1 + q n c) := ⟨_, rfl⟩
  have hstep : ∀ n ∈ Finset.range L, ∑ i, D n i + ε * F (n + 1) * ∑ i, shaferSign a b i * D n i +
      1 / 8 * ∑ i, |D n i| ^ 2 / (1 + |D n i|) ≤ 0 := by
    intro n hn
    rw [hD, hF]
    exact shafer_step h0 hε2 a b c (hq n) (hq (n + 1)) (h n (Finset.mem_range.1 hn))
  -- the logarithms add up to zero along the cycle
  have htel : ∀ i, ∑ n ∈ Finset.range L, D n i = 0 := by
    intro i
    rw [hD, Finset.sum_range_sub' (fun n => Real.log (q n i)) L, hc, sub_self]
  have hz1 : ∑ n ∈ Finset.range L, ∑ i, D n i = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => htel i
  have hz2 : ∑ n ∈ Finset.range L, ∑ i, shaferSign a b i * D n i = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, htel, mul_zero]
  -- the total variation
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ n ∈ Finset.range L, ∑ i, |D n i| := ⟨_, rfl⟩
  have hTi : ∀ n ≤ L, ∀ i, |Real.log (q n i) - Real.log (q 0 i)| ≤ T := by
    intro n hn i
    have h1 : Real.log (q n i) - Real.log (q 0 i) = -∑ k ∈ Finset.range n, D k i := by
      rw [hD, Finset.sum_range_sub' (fun n => Real.log (q n i)) n]
      ring
    rw [h1, abs_neg, hT]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      fun _ _ _ => abs_nonneg _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact Finset.single_le_sum (f := fun i => |D k i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hTi 0 (Nat.zero_le _) c)
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 T := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ le_min zero_le_one hT0
  have hFr : ∀ n ≤ L, |F n - F 0| ≤ r := by
    intro n hn
    rw [hr, hF]
    refine le_min ?_ ((shaferRatio_lipschitz (hq n c) (hq 0 c)).trans (hTi n hn c))
    obtain ⟨h2, h3⟩ := shaferRatio_mem (hq n c) one_pos
    obtain ⟨h4, h5⟩ := shaferRatio_mem (hq 0 c) one_pos
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the sum of the comparisons
  have hsum := Finset.sum_nonpos hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hz1, zero_add, ← Finset.mul_sum] at hsum
  have htw : ∑ n ∈ Finset.range L, ε * F (n + 1) * ∑ i, shaferSign a b i * D n i =
      ∑ n ∈ Finset.range L, ε * (F (n + 1) - F 0) * ∑ i, shaferSign a b i * D n i := by
    have h1 : ∑ n ∈ Finset.range L, ε * F 0 * ∑ i, shaferSign a b i * D n i = 0 := by
      rw [← Finset.mul_sum, hz2, mul_zero]
    rw [← sub_zero (∑ n ∈ Finset.range L, ε * F (n + 1) * ∑ i, shaferSign a b i * D n i), ← h1,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have htw2 : -(ε * r * T) ≤
      ∑ n ∈ Finset.range L, ε * F (n + 1) * ∑ i, shaferSign a b i * D n i := by
    rw [htw]
    refine (abs_le.1 ?_).1
    rw [hT, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    have h1 : |∑ i, shaferSign a b i * D n i| ≤ ∑ i, |D n i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (shaferSign_abs a b i)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (hFr (n + 1) (Finset.mem_range.1 hn)) h0) h1 (abs_nonneg _) (mul_nonneg h0 hr0)
  have hconv := shafer_sum_bound (Finset.range L ×ˢ (Finset.univ : Finset ι))
    (fun k => |D k.1 k.2|) (fun _ _ => abs_nonneg _) (K := Fintype.card ι * L)
    (by rw [Finset.card_product, Finset.card_range, Finset.card_univ]; push_cast; linarith) hNL
  rw [Finset.sum_product, Finset.sum_product, ← hT, ← hr,
    div_le_iff₀ (by positivity)] at hconv
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ n ∈ Finset.range L, ∑ i, |D n i| ^ 2 / (1 + |D n i|) := ⟨_, rfl⟩
  rw [← hV] at hsum
  change T * r ≤ (∑ n ∈ Finset.range L, ∑ i, |D n i| ^ 2 / (1 + |D n i|)) * _ at hconv
  rw [← hV] at hconv
  have hV2 : V ≤ 8 * (ε * r * T) := by linarith
  have hTr0 : 0 ≤ T * r := mul_nonneg hT0 hr0
  have hTr : T * r = 0 := by
    have h1 : V * (4 * (Fintype.card ι * L)) ≤ 8 * (ε * r * T) * (4 * (Fintype.card ι * L)) :=
      mul_le_mul_of_nonneg_right hV2 (by positivity)
    have h2 : 8 * (ε * r * T) * (4 * (Fintype.card ι * L)) =
        32 * ε * (Fintype.card ι * L) * (T * r) := by ring
    nlinarith
  have hTz : T = 0 := by
    rcases mul_eq_zero.1 hTr with h1 | h1
    · exact h1
    · rw [hr] at h1
      rcases min_choice 1 T with h2 | h2
      · rw [h2] at h1; norm_num at h1
      · rwa [h2] at h1
  intro n hn
  funext i
  have h1 := hTi n hn i
  rw [hTz] at h1
  exact Real.log_injOn_pos (hq n i) (hq 0 i) (sub_eq_zero.1 (abs_nonpos_iff.1 h1))

/-- In the dataset of all demands there is no cycle of length `L` of distinct bundles when
`32 ε N L < 1`. -/
theorem shaferDemand_no_cycle {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {a b c : ι} {L : ℕ}
    (hε : 32 * ε * (Fintype.card ι * L) < 1) (y : ℕ → ι → ℝ) :
    ¬ IsCycle (incomeDemandData _ (shaferDemand_isIncomeDemand h0 h1 a b c)).Revealed
      (incomeDemandData _ (shaferDemand_isIncomeDemand h0 h1 a b c)).StrongStrict L y := by
  have hd := shaferDemand_isIncomeDemand h0 h1 a b c
  rw [incomeDemandData_revealed, incomeDemandData_strongStrict]
  rintro ⟨hL, hR, ⟨kL, hkL, hle⟩, hne⟩
  have hb : ∀ k : {p : ι → ℝ // ∀ i, 0 < p i}, (k : ι → ℝ) ⬝ᵥ shaferDemand ε a b c k 1 = 1 :=
    fun k => hd.budget k 1 k.2 one_pos
  have hex : ∀ n : ℕ, ∃ k : {p : ι → ℝ // ∀ i, 0 < p i}, n < L →
      y n = shaferDemand ε a b c k 1 ∧ (k : ι → ℝ) ⬝ᵥ y ((n + 1) % L) ≤ 1 := by
    intro n
    by_cases h : n + 1 < L
    · obtain ⟨k, hk, h2⟩ := hR n h
      refine ⟨k, fun _ => ⟨hk, ?_⟩⟩
      rw [Nat.mod_eq_of_lt h]
      exact h2.trans (hb k).le
    · refine ⟨kL, fun hn => ?_⟩
      obtain rfl : n = L - 1 := by lia
      refine ⟨hkL, ?_⟩
      rw [Nat.sub_add_cancel hL, Nat.mod_self]
      exact hle.trans (hb kL).le
  choose k hk using hex
  have key := shafer_cycle_constant h0 hL hε (a := a) (b := b) (c := c)
    (q := fun n => (k (n % L) : ι → ℝ)) (fun n => (k (n % L)).2) (by simp) (by
      intro n hn
      have h2 := (hk n hn).2
      rw [(hk _ (Nat.mod_lt (n + 1) hL)).1] at h2
      simpa only [Nat.mod_eq_of_lt hn] using h2)
  refine hne ?_
  have h2 := key (L - 1) (by lia)
  simp only [Nat.mod_eq_of_lt (show L - 1 < L by lia), Nat.zero_mod] at h2
  rw [(hk (L - 1) (by lia)).1, (hk 0 (by lia)).1, h2]

end CE.CitedResults
