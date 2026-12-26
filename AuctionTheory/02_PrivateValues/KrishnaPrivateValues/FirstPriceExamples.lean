/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.HazardRates
import KrishnaPrivateValues.FirstPrice
import TIOGameTheoryManual.AuctionUniqueness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples of first-price auctions

Krishna, *Auction Theory*, pp. 16-17.

* `example_2_1`: uniform values on `[0, 1]`, `β^I(x) = (N-1)/N x`; `example_2_1_power` is the case
  `F(x) = x^a`, `a > 0`, and `example_2_1_tirole` the link to Tirole's Exercise 11.10, where this
  strategy is the only symmetric equilibrium among all measurable strategies.
* `example_2_2`: exponential values and two bidders,
  `β^I(x) = 1/λ - x exp(-λx) / (1 - exp(-λx))` for `x > 0`, with the bounds in the text: with
  `λ = 2` nobody bids `1/2` or more, and a bidder with value `10⁶` loses with probability below
  `10^(-400000)`.

The parameter `λ` is written `r`.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Example 2.1 -/

/-- The strategy (2.4) if `F(x) = x^a` on `[0, 1]`, `a > 0`: the bid is the constant fraction
`(N-1)a / ((N-1)a + 1)` of the value. -/
theorem firstPriceBid_power {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstPriceBid (powerDist a ha) N x = ((N : ℝ) - 1) * a / (((N : ℝ) - 1) * a + 1) * x := by
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, firstPriceBid_of_nonpos _ hN le_rfl, mul_zero]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc : 0 < ((N : ℝ) - 1) * a := by
    refine mul_pos ?_ ha
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, (powerDist a ha).F y ^ (N - 1) = y ^ (((N : ℝ) - 1) * a) :=
    fun y hy => by
      rw [powerDist_F ha hy, ← Real.rpow_natCast, ← Real.rpow_mul hy.1, hN1, mul_comm]
  have hI : ∫ y in (0 : ℝ)..x, (powerDist a ha).F y ^ (N - 1) =
      x ^ (((N : ℝ) - 1) * a + 1) / (((N : ℝ) - 1) * a + 1) := by
    rw [intervalIntegral.integral_congr (g := fun y => y ^ (((N : ℝ) - 1) * a)) fun y hy => by
      rw [Set.uIcc_of_le hx0.le] at hy
      exact hF y ⟨hy.1, hy.2.trans hx.2⟩, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
  have hp : 0 < x ^ (((N : ℝ) - 1) * a) := Real.rpow_pos_of_pos hx0 _
  rw [firstPriceBid_eq_sub _ hN hx0, intervalIntegral.integral_div, hI, hF x hx,
    Real.rpow_add_one hx0.ne']
  field_simp
  ring

/-- **Example 2.1** (Krishna, p. 16), the distribution of `Y₁`: with uniform values on `[0, 1]`,
`F(x) = x` and `G(x) = x^{N-1}`. -/
theorem example_2_1_F {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    (uniformDist 1 one_pos).F x = x ∧ (uniformDist 1 one_pos).F x ^ (N - 1) = x ^ (N - 1) := by
  have h := uniformDist_F one_pos hx
  rw [div_one] at h
  exact ⟨h, by rw [h]⟩

/-- **Example 2.1** (Krishna, p. 16), the strategy (2.4) with uniform values on `[0, 1]`:
`β^I(x) = (N-1)/N x`. -/
theorem example_2_1_bid {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstPriceBid (uniformDist 1 one_pos) N x = ((N : ℝ) - 1) / N * x := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, firstPriceBid_of_nonpos _ hN le_rfl, mul_zero]
  have hI : ∫ y in (0 : ℝ)..x, (uniformDist 1 one_pos).F y ^ (N - 1) = x ^ N / N := by
    rw [intervalIntegral.integral_congr (g := fun y => y ^ (N - 1)) fun y hy => by
      rw [Set.uIcc_of_le hx0.le] at hy
      exact (example_2_1_F ⟨hy.1, hy.2.trans hx.2⟩ N).2, integral_pow]
    have h1 : N - 1 + 1 = N := by omega
    have h2 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast h1
    rw [h1, h2, zero_pow (by omega), sub_zero]
  rw [firstPriceBid_eq_sub _ hN hx0, intervalIntegral.integral_div, hI, (example_2_1_F hx N).2]
  have h3 : x ^ N = x ^ (N - 1) * x := by rw [← pow_succ]; congr 1; omega
  have hp : 0 < x ^ (N - 1) := pow_pos hx0 _
  rw [h3]
  field_simp

/-- **Example 2.1** (Krishna, p. 16). If the values are uniformly distributed on `[0, 1]`, bidding
the constant fraction `(N-1)/N` of one's value is a symmetric equilibrium of the first-price
auction. -/
theorem example_2_1 [Nontrivial ι] :
    (firstPrice ι 0).IsSymmetricEq (uniformDist 1 one_pos)
      fun x => ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine (proposition_2_2 (uniformDist 1 one_pos)).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ hN).measurable.aemeasurable fun x hx => ?_
  rw [uniformDist_ω, closedSupport_coe] at hx
  exact example_2_1_bid hN hx

/-- **Figure 2.2**, left panel (Krishna, p. 17): with two bidders and uniform values `β^I(x) = x/2`,
which rises to `1/2` at `x = 1`. -/
theorem example_2_1_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstPriceBid (uniformDist 1 one_pos) 2 x = x / 2 := by
  rw [example_2_1_bid le_rfl hx]; norm_num; ring

/-- Example 2.1 for `F(x) = x^a`, `a > 0`: a symmetric equilibrium with bids proportional to the
values. -/
theorem example_2_1_power [Nontrivial ι] {a : ℝ} (ha : 0 < a) :
    (firstPrice ι 0).IsSymmetricEq (powerDist a ha) fun x =>
      ((Fintype.card ι : ℝ) - 1) * a / (((Fintype.card ι : ℝ) - 1) * a + 1) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine (proposition_2_2 (powerDist a ha)).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ hN).measurable.aemeasurable fun x hx => ?_
  rw [powerDist_ω, closedSupport_coe] at hx
  exact firstPriceBid_power ha hN hx

/-- Tirole, Exercise 11.10: in his model of the first-price auction with values distributed as
`x^a` on `[0, 1]`, a measurable strategy is a symmetric equilibrium iff it equals Krishna's
`β^I` on `(0, 1]` and bids at most `0` at the value `0`. So there `β^I` is the only symmetric
equilibrium, increasing or not. -/
theorem example_2_1_tirole {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) {β : ℝ → ℝ}
    (hβ : Measurable β) :
    TIO.GameTheoryManual.IsTSymBayesEq (TIO.GameTheoryManual.fbPayNR a N) (Set.Icc 0 1) β ↔
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, β x = firstPriceBid (powerDist a ha) N x) ∧ β 0 ≤ 0 := by
  rw [TIO.GameTheoryManual.exercise_11_10_unique_general_iff ha hN hβ]
  refine and_congr_left' (forall₂_congr fun x hx => ?_)
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [firstPriceBid_power ha hN ⟨hx.1.le, hx.2⟩, TIO.GameTheoryManual.fbBidN, hN1]

/-! ### Example 2.2 -/

/-- **Example 2.2** (Krishna, p. 17), the strategy (2.4) with exponential values and two bidders:
for `x > 0`, `β^I(x) = x - ∫₀ˣ F(y)/F(x) dy = 1/λ - x exp(-λx) / (1 - exp(-λx))`. -/
theorem example_2_2_bid {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    firstPriceBid (expDist r hr) 2 x =
        x - ∫ y in (0 : ℝ)..x, (expDist r hr).F y / (expDist r hr).F x ∧
      firstPriceBid (expDist r hr) 2 x =
        1 / r - x * Real.exp (-(r * x)) / (1 - Real.exp (-(r * x))) := by
  have h1 : firstPriceBid (expDist r hr) 2 x =
      x - ∫ y in (0 : ℝ)..x, (expDist r hr).F y / (expDist r hr).F x := by
    rw [firstPriceBid_eq_sub _ le_rfl hx]; simp only [show 2 - 1 = 1 from rfl, pow_one]
  refine ⟨h1, ?_⟩
  have hI : ∫ y in (0 : ℝ)..x, (expDist r hr).F y = x + (Real.exp (-(r * x)) - 1) / r := by
    have hd : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun y => y + Real.exp (-(r * y)) / r)
        (1 - Real.exp (-(r * y))) y := fun y _ => by
      have h2 := ((hasDerivAt_id y).const_mul r).fun_neg.exp.div_const r
      refine ((hasDerivAt_id y).add h2).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [intervalIntegral.integral_congr (g := fun y => 1 - Real.exp (-(r * y))) fun y hy => by
      rw [Set.uIcc_of_le hx.le] at hy
      exact expDist_F hr hy.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  have he : 0 < 1 - Real.exp (-(r * x)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hr hx)))
  rw [h1, intervalIntegral.integral_div, hI, expDist_F hr hx.le]
  generalize Real.exp (-(r * x)) = e at he
  have he' : 1 - e ≠ 0 := he.ne'
  field_simp
  ring

/-- **Example 2.2** (Krishna, p. 17). If the values are exponentially distributed on `[0, ∞)` and
there are two bidders, bidding `1/λ - x exp(-λx) / (1 - exp(-λx))` at the values `x > 0`, and `0`
at `x = 0`, is a symmetric equilibrium of the first-price auction. -/
theorem example_2_2 (h2 : Fintype.card ι = 2) {r : ℝ} (hr : 0 < r) :
    (firstPrice ι 0).IsSymmetricEq (expDist r hr) fun x =>
      if x ≤ 0 then 0 else 1 / r - x * Real.exp (-(r * x)) / (1 - Real.exp (-(r * x))) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine (proposition_2_2 (expDist r hr)).congr (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone _ (by omega)).measurable.aemeasurable fun x _ => ?_
  rw [h2]
  by_cases hx : x ≤ 0
  · simp only [hx, ↓reduceIte]
    exact firstPriceBid_of_nonpos _ le_rfl hx
  · simp only [hx, ↓reduceIte]
    exact (example_2_2_bid hr (not_le.1 hx)).2

/-- **Example 2.2** (Krishna, p. 17): all bids are below `1/λ = E[X]`, however high the value. With
`λ = 2` nobody bids as much as `1/2`. -/
theorem example_2_2_lt {r : ℝ} (hr : 0 < r) (x : ℝ) :
    firstPriceBid (expDist r hr) 2 x < 1 / r := by
  rcases le_or_gt x 0 with hx | hx
  · rw [firstPriceBid_of_nonpos _ le_rfl hx]; exact one_div_pos.2 hr
  · rw [(example_2_2_bid hr hx).2]
    have he : 0 < 1 - Real.exp (-(r * x)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hr hx)))
    linarith [div_pos (mul_pos hx (Real.exp_pos (-(r * x)))) he]

/-- **Example 2.2** (Krishna, p. 17), `λ = 2`: `E[X] = 1/2`, and a bidder with a value of one
million bids less than 50 cents. -/
theorem example_2_2_million :
    (expDist 2 two_pos).mean = 1 / 2 ∧
      firstPriceBid (expDist 2 two_pos) 2 (10 ^ 6) < 1 / 2 :=
  ⟨expDist_mean two_pos, example_2_2_lt two_pos _⟩

/-- `exp(-5n) < 10^(-n)` for `n ≥ 1`. -/
theorem exp_neg_five_mul_lt {n : ℕ} (hn : n ≠ 0) :
    Real.exp (-(5 * (n : ℝ))) < ((10 : ℝ) ^ n)⁻¹ := by
  have h1 : (10 : ℝ) < Real.exp 5 := by
    have h := Real.exp_one_gt_d9
    have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (10 : ℝ) < 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  rw [Real.exp_neg]
  refine inv_strictAnti₀ (pow_pos (by norm_num) n) ?_
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h1 (by norm_num) hn

/-- **Example 2.2** (Krishna, p. 17), `λ = 2`: in equilibrium a bidder with a value of one million
loses with a probability below `10^(-400000)`. -/
theorem example_2_2_lose (h2 : Fintype.card ι = 2) (i : ι) :
    1 - winChance 0 (fun _ => (expDist 2 two_pos).law)
        (fun _ => firstPriceBid (expDist 2 two_pos) (Fintype.card ι)) i
        (firstPriceBid (expDist 2 two_pos) (Fintype.card ι) (10 ^ 6)) <
      ((10 : ℝ) ^ 400000)⁻¹ := by
  have hx : (0 : ℝ) ≤ 10 ^ 6 := by positivity
  rw [winChance_symmetric (firstPriceBid_strictMonoOn _ (by omega)) i
    (z := 10 ^ 6) ⟨hx, le_top⟩ (firstPriceBid_nonneg _ (by omega) _), h2,
    show 2 - 1 = 1 from rfl, pow_one, expDist_F two_pos hx, sub_sub_cancel]
  have h3 : (2 : ℝ) * 10 ^ 6 = 5 * ((400000 : ℕ) : ℝ) := by norm_num
  rw [h3]
  exact exp_neg_five_mul_lt (by norm_num)

end Krishna.PrivateValues
