/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.Indifference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Smooth beliefs: the roulette wheel and the coin in the air

Gilboa, pp. 28-29. A wheel is split into `2 n` equal holes. This module proves

* that the odd holes have probability tending to one half when the position of the ball has a
  density with a bounded derivative, with the bound `K / (8 n)` on the error;
* that no smoothness is needed for the limit: every integrable density gives one half, so any two
  agents whose beliefs have densities agree in the limit;
* the version for the number of half turns of a coin: the two faces are nearly equally likely when
  the distribution of the number changes little from one number to the next. Mass on large numbers
  alone is not enough.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory

/-- The fair wheel (Gilboa, p. 29): among the numbers `1, ..., 36`, odd ones have probability
one half. -/
theorem claim_4_2_2_fair_wheel :
    (uniformPrior (Fin 36)).prob (fun i ↦ ((i : ℕ) + 1) % 2 = 1) = 1 / 2 := by
  rw [uniformPrior_prob, show (Finset.univ.filter fun i : Fin 36 ↦
    ((i : ℕ) + 1) % 2 = 1).card = 18 by decide, Fintype.card_fin]
  norm_num

/-- The probability of hole number `k + 1` when the wheel `[0, 1]` is split into `N` equal holes and
the position of the ball has density `f`. -/
noncomputable def holeProb (f : ℝ → ℝ) (N k : ℕ) : ℝ :=
  ∫ x in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), f x

/-- The probability of the odd-numbered holes `1, 3, ..., 2 n - 1` among `2 n` holes. -/
noncomputable def oddHoles (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, holeProb f (2 * n) (2 * k)

/-- The probability of the even-numbered holes `2, 4, ..., 2 n`. -/
noncomputable def evenHoles (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, holeProb f (2 * n) (2 * k + 1)

theorem sum_range_two_mul (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), a k =
      ∑ k ∈ Finset.range n, a (2 * k) + ∑ k ∈ Finset.range n, a (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem hole_subset {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    Set.uIcc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Set.uIcc 0 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.uIcc_of_le (by gcongr; exact Nat.le_succ k), Set.uIcc_of_le zero_le_one]
  refine Set.Icc_subset_Icc (by positivity) ?_
  rw [div_le_one hN']
  exact_mod_cast hk

theorem hole_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {N k : ℕ} (hN : 0 < N)
    (hk : k < N) : IntervalIntegrable f volume ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) :=
  hf.mono_set (hole_subset hN hk)

theorem holeProb_sum {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, holeProb f N k = ∫ x in (0 : ℝ)..1, f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / N) (n := N) fun k hk ↦ hole_integrable hf hN hk
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [holeProb, hN'] using h

theorem oddHoles_add_evenHoles {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {n : ℕ}
    (hn : 0 < n) : oddHoles f n + evenHoles f n = ∫ x in (0 : ℝ)..1, f x := by
  rw [← holeProb_sum hf (show 0 < 2 * n by omega), sum_range_two_mul]
  rfl

/-- If the density changes by at most `ε` over the width of a hole, the odd and the even holes have
probabilities that differ by at most `ε / 2`. -/
theorem holes_diff_le_of_oscillation {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hosc : ∀ x ∈ Set.Icc (0 : ℝ) 1, x + 1 / (2 * n) ∈ Set.Icc (0 : ℝ) 1 →
      |f x - f (x + 1 / (2 * n))| ≤ ε) : |oddHoles f n - evenHoles f n| ≤ ε / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ k ∈ Finset.range n,
      |holeProb f (2 * n) (2 * k) - holeProb f (2 * n) (2 * k + 1)| ≤ ε * (1 / (2 * n)) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
    set a : ℝ := ((2 * k : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) with ha
    have hb : ((2 * k + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = a + 1 / (2 * n) := by
      rw [ha]
      push_cast
      field_simp
    have hc : ((2 * k + 1 + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = a + 1 / (2 * n) + 1 / (2 * n) := by
      rw [ha]
      push_cast
      field_simp
    have ha0 : 0 ≤ a := by positivity
    have hc1 : a + 1 / (2 * n) + 1 / (2 * n) ≤ 1 := by
      rw [← hc, div_le_one (by positivity)]
      push_cast
      linarith
    have hw : (0 : ℝ) < 1 / (2 * n) := by positivity
    have hi1 := hole_integrable hf (show 0 < 2 * n by omega) (show 2 * k < 2 * n by omega)
    have hi2 := hole_integrable hf (show 0 < 2 * n by omega) (show 2 * k + 1 < 2 * n by omega)
    rw [holeProb, holeProb]
    rw [hb] at hi1 hi2 ⊢
    rw [hc] at hi2 ⊢
    rw [← intervalIntegral.integral_comp_add_right (fun x ↦ f x) (1 / (2 * (n : ℝ)))] at *
    have hi3 : IntervalIntegrable (fun x ↦ f (x + 1 / (2 * n))) volume a (a + 1 / (2 * n)) := by
      have h := hi2.comp_add_right (1 / (2 * (n : ℝ)))
      simpa using h
    rw [← intervalIntegral.integral_sub hi1 hi3]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1 / (2 * n))
      (f := fun x ↦ f x - f (x + 1 / (2 * n))) (C := ε) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact hosc x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hw] at h
  calc |oddHoles f n - evenHoles f n|
      = |∑ k ∈ Finset.range n, (holeProb f (2 * n) (2 * k) - holeProb f (2 * n) (2 * k + 1))| := by
        rw [Finset.sum_sub_distrib]
        rfl
    _ ≤ ∑ k ∈ Finset.range n, |holeProb f (2 * n) (2 * k) - holeProb f (2 * n) (2 * k + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε * (1 / (2 * n)) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- **A density with a bounded derivative** (Gilboa, p. 29). If the position of the ball has a
density on `[0, 1]` whose derivative is at most `K` in absolute value, the odd-numbered holes have
probability within `K / (8 n)` of one half when there are `2 n` holes. -/
theorem claim_4_2_2_bounded_derivative {f f' : ℝ → ℝ} {K : ℝ}
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ K) (hint : ∫ x in (0 : ℝ)..1, f x = 1) {n : ℕ}
    (hn : 0 < n) : |oddHoles f n - 1 / 2| ≤ K / (8 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : ContinuousOn f (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun x hx ↦ (hd x hx).continuousWithinAt
  have hf : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable
  have h := holes_diff_le_of_oscillation hf hn (ε := K * (1 / (2 * n))) fun x hx hx' ↦ by
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hK hx' hx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, show x - (x + 1 / (2 * (n : ℝ))) = -(1 / (2 * n)) by
      ring, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n))] at h1
  have hsum := oddHoles_add_evenHoles hf hn
  rw [hint] at hsum
  have hK2 : K / (8 * n) = K * (1 / (2 * n)) / 2 / 2 := by
    field_simp
    norm_num
  rw [show oddHoles f n - 1 / 2 = (oddHoles f n - evenHoles f n) / 2 by linarith, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2), hK2]
  linarith

theorem holes_diff_le_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {n : ℕ}
    (hn : 0 < n) : |oddHoles f n - evenHoles f n| ≤ ∫ x in (0 : ℝ)..1, |f x| := by
  have hN : 0 < 2 * n := by omega
  have hhole : ∀ k, |holeProb f (2 * n) k| ≤ holeProb (fun x ↦ |f x|) (2 * n) k := fun k ↦
    intervalIntegral.abs_integral_le_integral_abs (by gcongr; exact Nat.le_succ k)
  calc |oddHoles f n - evenHoles f n| ≤ |oddHoles f n| + |evenHoles f n| := abs_sub _ _
    _ ≤ ∑ k ∈ Finset.range n, |holeProb f (2 * n) (2 * k)| +
          ∑ k ∈ Finset.range n, |holeProb f (2 * n) (2 * k + 1)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k ∈ Finset.range (2 * n), |holeProb f (2 * n) k| :=
        (sum_range_two_mul (fun k ↦ |holeProb f (2 * n) k|) n).symm
    _ ≤ ∑ k ∈ Finset.range (2 * n), holeProb (fun x ↦ |f x|) (2 * n) k :=
        Finset.sum_le_sum fun k _ ↦ hhole k
    _ = _ := holeProb_sum hf.abs hN

theorem holes_diff_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {n : ℕ} (hn : 0 < n) :
    oddHoles f n - evenHoles f n =
      (oddHoles (fun x ↦ f x - g x) n - evenHoles (fun x ↦ f x - g x) n) +
        (oddHoles g n - evenHoles g n) := by
  have h : ∀ k < 2 * n, holeProb (fun x ↦ f x - g x) (2 * n) k =
      holeProb f (2 * n) k - holeProb g (2 * n) k := fun k hk ↦
    intervalIntegral.integral_sub (hole_integrable hf (by omega) hk)
      (hole_integrable hg (by omega) hk)
  have h1 : oddHoles (fun x ↦ f x - g x) n = oddHoles f n - oddHoles g n := by
    rw [oddHoles, oddHoles, oddHoles, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ h _ (by have := Finset.mem_range.1 hk; omega)
  have h2 : evenHoles (fun x ↦ f x - g x) n = evenHoles f n - evenHoles g n := by
    rw [evenHoles, evenHoles, evenHoles, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ h _ (by have := Finset.mem_range.1 hk; omega)
  rw [h1, h2]
  ring

/-- **Smaller and smaller holes** (Gilboa, p. 29). For every integrable density on `[0, 1]`, smooth
or not, the probability of the odd-numbered holes tends to one half as the wheel is split into more
and more holes. -/
theorem claim_4_2_2_odd_holes_tendsto {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hint : ∫ x in (0 : ℝ)..1, f x = 1) :
    Tendsto (fun n : ℕ ↦ oddHoles f n) atTop (𝓝 (1 / 2)) := by
  have hdiff : Tendsto (fun n : ℕ ↦ oddHoles f n - evenHoles f n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hf' : Integrable f (volume.restrict (Set.Ioc 0 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf
    obtain ⟨g, -, hg1, hgc, -⟩ := hf'.exists_hasCompactSupport_integral_sub_le
      (show 0 < ε / 2 by positivity)
    have hg : IntervalIntegrable g volume 0 1 := hgc.intervalIntegrable 0 1
    have hfg : ∫ x in (0 : ℝ)..1, |f x - g x| ≤ ε / 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact hg1
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (0 : ℝ) 1) hgc.continuousOn
    rw [Metric.uniformContinuousOn_iff_le] at huc
    obtain ⟨δ, hδ, hosc⟩ := huc (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hw : 1 / (2 * (n : ℝ)) ≤ δ := by
      have h1 : (M : ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
      have h2 : 1 / δ < 2 * n := by linarith
      rw [div_lt_iff₀ hδ] at h2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 := holes_diff_le_of_oscillation hg hn0 (ε := ε / 2) fun x hx hx' ↦ by
      have := hosc x hx _ hx' (by
        rw [Real.dist_eq, show x - (x + 1 / (2 * (n : ℝ))) = -(1 / (2 * n)) by ring, abs_neg,
          abs_of_pos (by positivity)]
        exact hw)
      rwa [Real.dist_eq] at this
    have h2 := (holes_diff_le_integral (hf.sub hg) hn0).trans hfg
    rw [Real.dist_eq, sub_zero, holes_diff_sub hf hg hn0]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 / 2 := add_le_add h2 h1
      _ < ε := by linarith
  have h := (hdiff.add_const 1).div_const 2
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := oddHoles_add_evenHoles hf hn
  rw [hint] at this
  linarith

/-- **Agreement of different beliefs** (Gilboa, p. 29). Two agents with any two integrable densities
on the wheel assign to the odd-numbered holes probabilities whose difference tends to zero. -/
theorem claim_4_2_2_agents_agree {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hf1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    Tendsto (fun n : ℕ ↦ oddHoles f n - oddHoles g n) atTop (𝓝 0) := by
  simpa using (claim_4_2_2_odd_holes_tendsto hf hf1).sub (claim_4_2_2_odd_holes_tendsto hg hg1)

/-- **The coin in the air** (Gilboa, p. 29). Let `a k` be the probability of `k` half turns. The
probability of an even number is within half the total variation of `a` of one half, so a
distribution that changes little from one number to the next makes both faces nearly equally
likely. -/
theorem claim_4_2_2_rotations {a : ℕ → ℝ} (ha : HasSum a 1) :
    |∑' k, a (2 * k) - 1 / 2| ≤ (∑' k, |a (k + 1) - a k|) / 2 := by
  have hv : Summable fun k ↦ |a (k + 1) - a k| :=
    (((summable_nat_add_iff 1).2 ha.summable).sub ha.summable).abs
  have he : Summable fun k ↦ a (2 * k) :=
    ha.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k ↦ a (2 * k + 1) :=
    ha.summable.comp_injective fun i j h ↦ by
      have h' : 2 * i + 1 = 2 * j + 1 := h
      omega
  have hsum : ∑' k, a (2 * k) + ∑' k, a (2 * k + 1) = 1 := by
    rw [tsum_even_add_odd he ho, ha.tsum_eq]
  have hv2 : Summable fun k ↦ |a (2 * k + 1) - a (2 * k)| :=
    hv.comp_injective (i := fun k ↦ 2 * k) (mul_right_injective₀ two_ne_zero)
  have hle : |∑' k, a (2 * k + 1) - ∑' k, a (2 * k)| ≤ ∑' k, |a (k + 1) - a k| := by
    rw [← ho.tsum_sub he]
    calc |∑' k, (a (2 * k + 1) - a (2 * k))| ≤ ∑' k, |a (2 * k + 1) - a (2 * k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
            (f := fun k ↦ a (2 * k + 1) - a (2 * k)) (by simpa only [Real.norm_eq_abs] using hv2)
      _ ≤ _ := hv2.tsum_le_tsum_of_inj (fun k ↦ 2 * k) (mul_right_injective₀ two_ne_zero)
            (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hv
  rw [show ∑' k, a (2 * k) - 1 / 2 = -(∑' k, a (2 * k + 1) - ∑' k, a (2 * k)) / 2 by linarith,
    abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- **Smoothness is needed** (Gilboa, p. 29). A distribution can put all its mass on numbers of
turns beyond any bound and still make one face certain. -/
theorem claim_4_2_2_large_numbers_not_enough (M : ℕ) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ HasSum a 1 ∧ (∀ k < M, a k = 0) ∧ ∑' k, a (2 * k) = 1 := by
  refine ⟨fun k ↦ if k = 2 * M then 1 else 0, fun k ↦ by positivity, hasSum_ite_eq _ _,
    fun k hk ↦ ?_, ?_⟩
  · simp only [ite_eq_right_iff]
    omega
  · rw [tsum_eq_single M fun k hk ↦ by simp [hk]]
    simp

end Gilboa.StatesEvidence
