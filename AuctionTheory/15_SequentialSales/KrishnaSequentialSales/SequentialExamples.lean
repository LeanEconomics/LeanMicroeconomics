/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.BidFormulas
import KrishnaFoundations.DistributionExamples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Examples of sequential auctions

Krishna, *Auction Theory*, pp. 219-220, 223-224.

* `power_restMean`: if `F(x) = x^m` on `[0, 1]`, all bids are linear in the value.
* `example_15_1`, `example_15_2`: the bids for uniform values, and the slopes in Figures 15.1 and
  15.2 (`K = 3`, `N = 5`).
* `problem_15_1_a`, `problem_15_1_b`: the equilibria for `F(x) = x²`, `N = 3`, `K = 2`.
* `problem_15_1_c`: the distribution functions of the prices; the price in the second first-price
  auction has the same distribution as the price in the first second-price auction, and all four
  prices have the mean `16/35`.
* `second_prices_riskier`: for every distribution and every `K`, in each auction the price of the
  second-price format is a mean-preserving spread of the price of the first-price format.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Power distributions -/

/-- The slope of `restMean D r q` if `F(x) = x^m`: a product of `q` factors. -/
noncomputable def powerSlope (m : ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | r, q + 1 => powerSlope m (r - 1) q * ((m * r : ℕ) / ((m * r : ℕ) + 1))

/-- The distribution of `D` is `F(x) = x^m` on `[0, 1]`, with density `m x^{m-1}`. -/
structure IsPower (D : ValueDist) (m : ℕ) : Prop where
  pos : 1 ≤ m
  support : D.ω = ((1 : ℝ) : EReal)
  cdf : ∀ x ∈ Set.Icc (0 : ℝ) 1, D.F x = x ^ m
  density : ∀ x ∈ Set.Ioo (0 : ℝ) 1, D.f x = m * x ^ (m - 1)

theorem isPower_uniform : IsPower (uniformDist 1 one_pos) 1 where
  pos := le_rfl
  support := rfl
  cdf x hx := by rw [uniformDist_F one_pos hx]; simp
  density x hx := by rw [uniformDist_f one_pos hx]; simp

theorem isPower_square : IsPower (powerDist 2 two_pos) 2 where
  pos := by norm_num
  support := rfl
  cdf x hx := by rw [powerDist_F two_pos hx]; norm_cast
  density x hx := by
    rw [powerDist_f two_pos hx]
    norm_num

theorem power_restMean {D : ValueDist} {m : ℕ} (hD : IsPower D m) (q : ℕ) :
    ∀ r, q ≤ r → ∀ x ∈ Set.Icc (0 : ℝ) 1, restMean D r q x = powerSlope m r q * x := by
  induction q with
  | zero => intro r _ x _; simp [restMean_zero, powerSlope]
  | succ q ih =>
    intro r hr x hx
    have hr1 : 1 ≤ r := by omega
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, (isBidFunction_restMean D (q + 1) r hr).zero, mul_zero]
    have hm := hD.pos
    obtain ⟨n, hn⟩ : ∃ n, m * r = n + 1 := ⟨m * r - 1, by
      have := Nat.mul_pos hm hr1; omega⟩
    have hint : ∫ t in (0 : ℝ)..x, restMean D (r - 1) q t * (highestDist D r hr1).f t =
        ∫ t in (0 : ℝ)..x, powerSlope m (r - 1) q * (m * r : ℕ) * t ^ (n + 1) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hx.1 fun t ht => ?_
      have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
      change restMean D (r - 1) q t * highestPDF D r t = _
      rw [ih (r - 1) (by omega) t ⟨ht1.1.le, ht1.2.le⟩, highestPDF,
        hD.cdf t ⟨ht1.1.le, ht1.2.le⟩, hD.density t ht1]
      have hexp : t * ((t ^ m) ^ (r - 1) * t ^ (m - 1)) = t ^ (n + 1) := by
        rw [← pow_mul, ← pow_add, ← pow_succ']
        congr 1
        obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
      rw [← hexp]
      push_cast
      ring
    rw [restMean_succ_eq D hr1 q, ValueDist.condBelow, highestDist_F, hint,
      intervalIntegral.integral_const_mul, integral_pow, hD.cdf x hx, ← pow_mul, hn]
    have hx0 := (pow_pos h0 (n + 1)).ne'
    have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    simp only [powerSlope, hn]
    push_cast
    rw [pow_succ x (n + 1)]
    field_simp
    ring

theorem uniform_slope (q : ℕ) : ∀ r, q ≤ r → powerSlope 1 r q = ((r : ℝ) + 1 - q) / (r + 1) := by
  induction q with
  | zero =>
    intro r _
    have : ((r : ℝ) + 1) ≠ 0 := by positivity
    simp [powerSlope, this]
  | succ q ih =>
    intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [powerSlope, Nat.add_sub_cancel, ih s (by omega)]
    push_cast
    have : ((s : ℝ) + 1) ≠ 0 := by positivity
    have : ((s : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- **Example 15.1** (Krishna, p. 219). For uniform values, the bid in auction `k + 1` of the
sequential first-price auctions is `(N - K) / (N - k) x`; in the book's numbering
`β_k(x) = (N - K) / (N - k + 1) x`. In the last auction it is `(N - K) / (N - K + 1) x`. -/
theorem example_15_1 {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstBid (uniformDist 1 one_pos) N K k x = ((N : ℝ) - K) / (N - k) * x := by
  rw [firstBid, power_restMean isPower_uniform _ _ (by omega) x hx, uniform_slope _ _ (by omega)]
  have h1 : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have h2 : ((K - k : ℕ) : ℝ) = K - k := Nat.cast_sub hk.le
  rw [h1, h2]
  congr 1
  congr 1 <;> ring

/-- **Example 15.1** (Krishna, p. 219): the bid in the last auction. -/
theorem example_15_1_last {N K : ℕ} (hK : K + 1 < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstBid (uniformDist 1 one_pos) N (K + 1) K x =
      ((N : ℝ) - (K + 1 : ℕ)) / (N - (K + 1 : ℕ) + 1) * x := by
  rw [example_15_1 hK (Nat.lt_succ_self K) hx]
  push_cast
  congr 2
  ring

/-- **Figure 15.1** (Krishna, p. 220): for `K = 3` and `N = 5` the slopes are `2/5`, `1/2`,
`2/3`. -/
theorem example_15_1_figure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstBid (uniformDist 1 one_pos) 5 3 0 x = 2 / 5 * x ∧
    firstBid (uniformDist 1 one_pos) 5 3 1 x = 1 / 2 * x ∧
    firstBid (uniformDist 1 one_pos) 5 3 2 x = 2 / 3 * x := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [example_15_1 (by norm_num) (by norm_num) hx] <;> norm_num

/-- **Example 15.2** (Krishna, p. 223). For uniform values, the bid in auction `k + 1 < K` of the
sequential second-price auctions is `(N - K) / (N - k - 1) x`; in the book's numbering
`β_k(x) = (N - K) / (N - k) x`. In the last auction it is `x`. -/
theorem example_15_2 {N K : ℕ} (hK : K < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ k, k + 1 < K → secondBid (uniformDist 1 one_pos) N K k x =
      ((N : ℝ) - K) / (N - (k + 1 : ℕ)) * x) ∧
    ∀ k, k + 1 = K → secondBid (uniformDist 1 one_pos) N K k x = x :=
  ⟨fun k hk => by rw [secondBid_eq_firstBid, example_15_1 hK hk hx],
    fun _ hk => secondBid_last _ _ hk.ge x⟩

/-- **Figure 15.2** (Krishna, p. 223): for `K = 3` and `N = 5` the slopes are `1/2`, `2/3`, `1`. -/
theorem example_15_2_figure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    secondBid (uniformDist 1 one_pos) 5 3 0 x = 1 / 2 * x ∧
    secondBid (uniformDist 1 one_pos) 5 3 1 x = 2 / 3 * x ∧
    secondBid (uniformDist 1 one_pos) 5 3 2 x = x := by
  obtain ⟨h1, h2⟩ := example_15_2 (N := 5) (K := 3) (by norm_num) hx
  refine ⟨?_, ?_, h2 2 rfl⟩
  · rw [h1 0 (by norm_num)]; norm_num
  · rw [h1 1 (by norm_num)]; norm_num

theorem power_integrable {D : ValueDist} {m : ℕ} (hD : IsPower D m) :
    Integrable (fun x => x) D.law := by
  have := D.isProbabilityMeasure_law
  refine Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  rw [hD.support, openSupport_coe] at hx
  rw [Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

/-- The equilibria of Examples 15.1 and 15.2. -/
theorem example_15_1_2_equilibrium {K : ℕ} (h1 : 1 ≤ K) (hK : K < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) (uniformDist 1 one_pos) K
      (firstStrategy (uniformDist 1 one_pos) (Fintype.card ι) K) ∧
    IsSymmetricEq (secondRule ι) (uniformDist 1 one_pos) K
      (secondStrategy (uniformDist 1 one_pos) (Fintype.card ι) K) :=
  ⟨firstStrategy_isSymmetricEq (power_integrable isPower_uniform) h1 hK,
    secondStrategy_isSymmetricEq (power_integrable isPower_uniform) h1 hK⟩

/-! ### Problem 15.1 -/

/-- The distribution `F(x) = x²` on `[0, 1]` of Problem 15.1. -/
noncomputable abbrev squareDist : ValueDist := powerDist 2 two_pos

/-- **Problem 15.1 (a)** (Krishna, p. 224). For `F(x) = x²` on `[0, 1]`, three bidders and two
objects, the bids `β₁(x) = 8x/15` in the first auction and, as long as no lower value has been
revealed, `β₂(x) = 2x/3` in the second one are a symmetric equilibrium of the sequential first-price
auctions. -/
theorem problem_15_1_a :
    IsSymmetricEq (firstRule (Fin 3)) squareDist 2 (firstStrategy squareDist 3 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, firstStrategy squareDist 3 2 x [] = 8 / 15 * x) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc x 1,
      firstStrategy squareDist 3 2 x [8 / 15 * y₁] = 2 / 3 * x := by
  have h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, firstBid squareDist 3 2 0 x = 8 / 15 * x := fun x hx => by
    rw [firstBid, power_restMean isPower_square _ _ (by norm_num) x hx]
    norm_num [powerSlope]
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, firstBid squareDist 3 2 1 x = 2 / 3 * x := fun x hx => by
    rw [firstBid, power_restMean isPower_square _ _ (by norm_num) x hx]
    norm_num [powerSlope]
  refine ⟨?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h := firstStrategy_isSymmetricEq (ι := Fin 3) (K := 2) (power_integrable isPower_square)
      (by norm_num) (by simp)
    simpa using h
  · rw [firstStrategy_apply (by simp [revealed])]
    exact h0 x hx
  · have hy1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
    have hyc : y ∈ closedSupport squareDist.ω := by
      rw [isPower_square.support, closedSupport_coe]; exact hy1
    rw [← h0 y hy1, claim_15_second_period (by norm_num) hyc, min_eq_left hy.1, h1 x hx]

/-- **Problem 15.1 (b)** (Krishna, p. 224). In the sequential second-price auctions with the same
data, `β₁(x) = 2x/3` in the first auction and `β₂(x) = x` in the second one, after every announced
price, are a symmetric equilibrium. -/
theorem problem_15_1_b :
    IsSymmetricEq (secondRule (Fin 3)) squareDist 2 (secondStrategy squareDist 3 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, secondStrategy squareDist 3 2 x [] = 2 / 3 * x) ∧
    ∀ x p : ℝ, secondStrategy squareDist 3 2 x [p] = x := by
  refine ⟨?_, fun x hx => ?_, fun x p => secondBid_last _ _ (by simp) x⟩
  · have h := secondStrategy_isSymmetricEq (ι := Fin 3) (K := 2) (power_integrable isPower_square)
      (by norm_num) (by simp)
    simpa using h
  · change secondBid squareDist 3 2 0 x = _
    rw [secondBid_eq_firstBid, firstBid, power_restMean isPower_square _ _ (by norm_num) x hx]
    norm_num [powerSlope]

/-- The distribution function of a price that is `c` times the `m`-th highest value. -/
theorem linear_price_cdf {P : (Fin 3 → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hP : ∀ᵐ v ∂(Measure.pi fun _ : Fin 3 => squareDist.law), P v = c * orderStat m v) (p : ℝ) :
    (Measure.pi fun _ : Fin 3 => squareDist.law).real {v | P v ≤ p} =
      orderStatCDF squareDist.law 3 m (p / c) := by
  have := squareDist.isProbabilityMeasure_law
  rw [orderStatCDF_eq squareDist.law (Fintype.card_fin 3)]
  refine measureReal_congr ?_
  filter_upwards [hP] with v hv
  refine propext (show P v ≤ p ↔ orderStat m v ≤ p / c from ?_)
  rw [hv, le_div_iff₀ hc, mul_comm]

/-- The equilibrium prices of Problem 15.1 as multiples of the ordered values. -/
theorem square_prices : ∀ᵐ v ∂(Measure.pi fun _ : Fin 3 => squareDist.law),
    pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 0 v = 8 / 15 * orderStat 1 v ∧
    pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 1 v = 2 / 3 * orderStat 2 v ∧
    pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 0 v =
      2 / 3 * orderStat 2 v ∧
    pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 1 v = 1 * orderStat 3 v := by
  have h1 := first_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 0) (by simp) (by simp)
  have h2 := first_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 1) (by simp) (by simp)
  have h3 := second_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 0) (by simp) (by simp)
  have h4 := second_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 1) (by simp) (by simp)
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4, ae_mem_support (ι := Fin 3) squareDist] with v e1 e2 e3 e4 hv
  have ho : ∀ m, 1 ≤ m → m ≤ 3 → orderStat m v ∈ Set.Icc (0 : ℝ) 1 := fun m hm1 hm3 => by
    obtain ⟨j, hj⟩ := exists_orderStat_eq hm1 (by simpa using hm3) v
    have h := openSupport_subset_closedSupport _ (hv j)
    rw [isPower_square.support, closedSupport_coe] at h
    rwa [hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, firstBid, power_restMean isPower_square _ _ (by norm_num) _ (ho 1 le_rfl (by simp))]
    norm_num [powerSlope]
  · rw [e2, firstBid, power_restMean isPower_square _ _ (by norm_num) _ (ho 2 (by simp) (by simp))]
    norm_num [powerSlope]
  · rw [e3, secondBid, power_restMean isPower_square _ _ (by norm_num) _
      (ho 2 (by simp) (by simp))]
    norm_num [powerSlope]
  · rw [e4, secondBid_last _ _ (by simp), one_mul]

/-- **Problem 15.1 (c)** (Krishna, p. 224): the distribution functions of the equilibrium prices.
First-price format: `P₁` has the distribution function `(15p/8)^6` on `[0, 8/15]`, and `P₂` has
`3u⁴ - 2u⁶` with `u = 3p/2` on `[0, 2/3]`. Second-price format: `P₁` has the same distribution as
the second price of the first-price format, and `P₂` has `1 - (1 - p²)³` on `[0, 1]`. -/
theorem problem_15_1_c :
    (∀ p ∈ Set.Icc (0 : ℝ) (8 / 15), (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 0 v ≤ p} =
        (15 * p / 8) ^ 6) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) (2 / 3), (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 1 v ≤ p} =
        3 * (3 * p / 2) ^ 4 - 2 * (3 * p / 2) ^ 6) ∧
    (∀ p : ℝ, (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 0 v ≤ p} =
        (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 1 v ≤ p}) ∧
    ∀ p ∈ Set.Icc (0 : ℝ) 1, (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 1 v ≤ p} =
        1 - (1 - p ^ 2) ^ 3 := by
  have := squareDist.isProbabilityMeasure_law
  have h1 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.1)
  have h2 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.2.1)
  have h3 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.2.2.1)
  have h4 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.2.2.2)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p => by rw [h2, h3], fun p hp => ?_⟩
  · rw [h1, orderStatCDF_one _ (by norm_num), ← squareDist.F_eq_measureReal,
      isPower_square.cdf _ ⟨div_nonneg hp.1 (by norm_num),
        (div_le_one (by norm_num)).2 hp.2⟩]
    ring
  · rw [h2, orderStatCDF_two _ (by norm_num), ← squareDist.F_eq_measureReal,
      isPower_square.cdf _ ⟨div_nonneg hp.1 (by norm_num),
        (div_le_one (by norm_num)).2 hp.2⟩]
    push_cast
    ring
  · rw [h4, orderStatCDF_eq_sum _ (by norm_num) (by norm_num), ← squareDist.F_eq_measureReal,
      isPower_square.cdf _ ⟨by simpa using hp.1, by simpa using hp.2⟩]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring

/-- **Problem 15.1 (c)**, means: all four prices have the expectation `16/35`. -/
theorem problem_15_1_c_mean : ∀ k < 2,
    ∫ v, pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 k v
      ∂(Measure.pi fun _ : Fin 3 => squareDist.law) = 16 / 35 ∧
    ∫ v, pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 k v
      ∂(Measure.pi fun _ : Fin 3 => squareDist.law) = 16 / 35 := by
  have := squareDist.isProbabilityMeasure_law
  have hE := fun k (hk : k < 2) => expected_price (ι := Fin 3) (D := squareDist)
    (power_integrable isPower_square) (K := 2) (by simp) hk
  simp only [Fintype.card_fin] at hE
  have hmean : ∫ v : Fin 3 → ℝ, orderStat 1 v ∂(Measure.pi fun _ => squareDist.law) = 6 / 7 := by
    have h1 : ∫ v : Fin 3 → ℝ, orderStat 1 v ∂(Measure.pi fun _ => squareDist.law) =
        (highestDist squareDist 3 (by norm_num)).mean := by
      rw [highestDist_mean, orderStatLaw]
      exact (integral_map (f := fun y : ℝ => y) (measurable_orderStat 1).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [h1, mean_eq]
    change ∫ x in openSupport squareDist.ω, x * highestPDF squareDist 3 x = _
    rw [isPower_square.support, openSupport_coe, setIntegral_congr_fun measurableSet_Ioo
      (g := fun x => 6 * x ^ 6) (fun x hx => ?_), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow]
    · norm_num
    · simp only [highestPDF]
      rw [isPower_square.cdf x ⟨hx.1.le, hx.2.le⟩, isPower_square.density x hx]
      norm_num
      ring
  have h3 : ∫ v : Fin 3 → ℝ, orderStat 3 v ∂(Measure.pi fun _ => squareDist.law) = 16 / 35 := by
    rw [← (hE 0 (by norm_num)).1, integral_congr_ae (square_prices.mono fun v h => h.1),
      integral_const_mul, hmean]
    norm_num
  exact fun k hk => ⟨(hE k hk).1.trans h3, (hE k hk).2.trans h3⟩

/-! ### Comparison of the prices in general -/

/-- **Problem 15.1 (c)**, for all distributions and all `K`: in each auction the price of the
first-price format is the conditional expectation of the price of the second-price format given the
higher values, so that for every convex function `φ` the expectation of `φ` is at least as large in
the second-price format. -/
theorem second_prices_riskier {D : ValueDist} (hD : Integrable (fun x => x) D.law) {K k : ℕ}
    (hK : K < Fintype.card ι) (hk : k < K) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hφi : Integrable (fun v => φ (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K)
      K k v)) (Measure.pi fun _ : ι => D.law))
    (hφi' : Integrable (fun v => φ (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K)
      K k v)) (Measure.pi fun _ : ι => D.law)) :
    (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law] (Measure.pi fun _ => D.law)[pricePath (secondRule ι)
        (secondStrategy D (Fintype.card ι) K) K k | topInfo ι (k + 1)]) ∧
    ∫ v, φ (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v)
        ∂(Measure.pi fun _ : ι => D.law) ≤
      ∫ v, φ (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v)
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have h1 := first_price_condExp (ι := ι) hD hK hk
  have h2 := second_price_condExp (ι := ι) hD hK hk
  have hint : Integrable (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k)
      (Measure.pi fun _ : ι => D.law) := integrable_condExp.congr h2.symm
  have hrep : pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law] (Measure.pi fun _ => D.law)[pricePath (secondRule ι)
        (secondStrategy D (Fintype.card ι) K) K k | topInfo ι (k + 1)] :=
    h1.trans ((condExp_condExp_of_le (topInfo_mono (Nat.le_succ (k + 1))) (topInfo_le _)).symm.trans
      (condExp_congr_ae h2.symm))
  refine ⟨hrep, ?_⟩
  have hφc : Continuous φ := by
    have := hφ.continuousOn isOpen_univ
    rwa [continuousOn_univ] at this
  have hJ := hφ.map_condExp_le_univ (topInfo_le (ι := ι) (k + 1)) hφc.lowerSemicontinuous hint hφi
  rw [← integral_condExp (topInfo_le (ι := ι) (k + 1)) (f := fun v => φ (pricePath (secondRule ι)
    (secondStrategy D (Fintype.card ι) K) K k v))]
  refine integral_mono_ae hφi' integrable_condExp ?_
  filter_upwards [hrep, hJ] with v hv hJv
  rw [hv]
  exact hJv

end Krishna.SequentialSales
